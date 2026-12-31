namespace Rbt.Http

open System
open System.Buffers
open System.Collections.Generic
open System.IO
open System.Security.Authentication
open System.Threading
open System.Threading.Tasks
open Fsssl.TlsPipeline

type FetchError =
    | InvalidUrl of string
    | BlockedByPolicy of string
    | DnsFailure of host: string * detail: string
    | ConnectFailure of host: string * port: int * detail: string
    | ProxyFailure of string
    | TlsFailure of string
    | ProtocolError of string
    | ResponseTooLarge of url: string * maxBytes: int64
    | TimedOut
    | Cancelled

    override this.ToString() =
        match this with
        | InvalidUrl msg -> msg
        | BlockedByPolicy msg -> msg
        | DnsFailure(h, d) -> $"DNS lookup failed for {h}: {d}"
        | ConnectFailure(h, p, d) -> $"Connection to {h}:{p} failed: {d}"
        | ProxyFailure msg -> msg
        | TlsFailure msg -> msg
        | ProtocolError msg -> msg
        | ResponseTooLarge(u, m) -> $"Response body of {u} exceeds {m} bytes"
        | TimedOut -> "HTTP request timed out"
        | Cancelled -> "HTTP request cancelled"

/// Typed exception raised by imperative adapters when a FetchError occurs.
type FetchException(error: FetchError) =
    inherit IOException(error.ToString())
    member _.Error = error

/// Typed exception raised by imperative adapters on non-2xx HTTP responses.
type HttpStatusException(status: int, reason: string, url: string) =
    inherit IOException($"HTTP {status} {reason} for {url}")
    member _.Status = status
    member _.Reason = reason
    member _.Url = url

[<Struct>]
type internal PoolKey =
    { IsTls: bool
      Host: string
      Port: int
      Proxy: ProxyTarget }

/// Reusable HTTP/1.1 connection owning its transport and pooled read SlabBuffer.
[<AllowNullLiteral>]
type internal HttpConnection(key: PoolKey, transport: IByteTransport) =
    let readBuf = new SlabBuffer(32768)
    let mutable lastUsedTicks = Environment.TickCount64
    let mutable disposed = 0

    member _.Key = key
    member _.Transport = transport
    member _.ReadBuffer = readBuf
    member _.LastUsedTicks
        with get () = lastUsedTicks
        and set v = lastUsedTicks <- v
    member _.IsAlive = Volatile.Read(&disposed) = 0 && transport.IsConnected

    member _.Abort() =
        if Interlocked.Exchange(&disposed, 1) = 0 then
            transport.Abort()
            (readBuf :> IDisposable).Dispose()

    interface IDisposable with
        member this.Dispose() = this.Abort()

/// Origin-keyed HTTP/1.1 keep-alive pool with strict cleartext/TLS isolation.
type internal ConnectionPool(tlsCtx: TlsClientContext, netCap: INetCapability, maxPerOrigin: int, idleTimeoutMs: int64) =
    let gate = obj()
    let idle = Dictionary<PoolKey, Queue<HttpConnection>>()
    let activeCount = Dictionary<PoolKey, int>()
    let mutable disposed = false

    let pruneIdle (now: int64) (q: Queue<HttpConnection>) =
        let toDrop = ResizeArray<HttpConnection>()
        let kept = q.Count
        for _ in 1 .. kept do
            let c = q.Dequeue()
            if c.IsAlive && (now - c.LastUsedTicks) < idleTimeoutMs && c.ReadBuffer.ReadableLength = 0 then
                q.Enqueue(c)
            else
                toDrop.Add(c)
        toDrop

    member _.TryRent(key: PoolKey) : struct (HttpConnection option * bool) =
        let mutable rented = None
        let mutable reused = false
        let mutable dropped = Unchecked.defaultof<ResizeArray<HttpConnection>>
        lock gate (fun () ->
            if disposed then
                raise (ObjectDisposedException("ConnectionPool"))
            let now = Environment.TickCount64
            let mutable q = Unchecked.defaultof<Queue<HttpConnection>>
            if idle.TryGetValue(key, &q) then
                dropped <- pruneIdle now q
                if q.Count > 0 then
                    rented <- Some (q.Dequeue())
                    reused <- true
            let cur =
                let mutable n = 0
                if activeCount.TryGetValue(key, &n) then n else 0
            activeCount.[key] <- cur + 1)
        if not (isNull dropped) then
            for c in dropped do c.Abort()
        struct (rented, reused)

    member _.DialAsync(key: PoolKey, ct: CancellationToken) : Task<HttpConnection> =
        task {
            let! transport = TransportConnector.connectAsync netCap tlsCtx key.IsTls key.Host key.Port key.Proxy ct
            return new HttpConnection(key, transport)
        }

    member _.Return(conn: HttpConnection, canReuse: bool) =
        let mutable keep = false
        lock gate (fun () ->
            let mutable cur = 0
            if activeCount.TryGetValue(conn.Key, &cur) && cur > 0 then
                activeCount.[conn.Key] <- cur - 1
            if not disposed && canReuse && conn.IsAlive && conn.ReadBuffer.ReadableLength = 0 then
                let mutable q = Unchecked.defaultof<Queue<HttpConnection>>
                if not (idle.TryGetValue(conn.Key, &q)) then
                    q <- Queue<HttpConnection>()
                    idle.[conn.Key] <- q
                if q.Count < maxPerOrigin then
                    conn.LastUsedTicks <- Environment.TickCount64
                    q.Enqueue(conn)
                    keep <- true)
        if not keep then
            conn.Abort()

    member _.ReleaseSlotOnly(key: PoolKey) =
        lock gate (fun () ->
            let mutable cur = 0
            if activeCount.TryGetValue(key, &cur) && cur > 0 then
                activeCount.[key] <- cur - 1)

    member _.Dispose() =
        let toClose = ResizeArray<HttpConnection>()
        lock gate (fun () ->
            disposed <- true
            for kv in idle do
                while kv.Value.Count > 0 do
                    toClose.Add(kv.Value.Dequeue())
            idle.Clear()
            activeCount.Clear())
        for c in toClose do
            c.Abort()

    interface IDisposable with
        member this.Dispose() = this.Dispose()

/// Lease callback: releases a connection either cleanly back to the pool or aborts it.
type internal LeaseRelease = bool -> unit

type internal EmptyBodyReader(keepAlive: bool, release: LeaseRelease, declared: int64 voption) =
    let mutable doneFlag = 0
    do release keepAlive
    interface IBodyReader with
        member _.DeclaredLength = declared
        member _.ReadAsync(_ct) = ValueTask<ReadOnlyMemory<byte>>(ReadOnlyMemory<byte>.Empty)
        member _.Dispose() =
            Interlocked.Exchange(&doneFlag, 1) |> ignore

/// Zero-copy Content-Length body reader: delays Consume() until the next ReadAsync
/// so the returned ReadOnlyMemory<byte> points directly into the SlabBuffer without
/// risking overwrite even on exact-end compaction.
type internal ZeroCopyContentLengthReader(conn: HttpConnection, totalLength: int64, keepAlive: bool, release: LeaseRelease) =
    let mutable remaining = totalLength
    let mutable pendingConsume = 0
    let mutable released = 0

    let flushConsume () =
        if pendingConsume > 0 then
            conn.ReadBuffer.Consume(pendingConsume)
            pendingConsume <- 0

    let finish (clean: bool) =
        if Interlocked.Exchange(&released, 1) = 0 then
            if clean then
                flushConsume ()
            release (clean && keepAlive)

    interface IBodyReader with
        member _.DeclaredLength = ValueSome totalLength

        member _.ReadAsync(ct) =
            ValueTask<ReadOnlyMemory<byte>>(task {
                if Volatile.Read(&released) <> 0 then
                    return ReadOnlyMemory<byte>.Empty
                else
                    try
                        flushConsume ()
                        if remaining = 0L then
                            finish true
                            return ReadOnlyMemory<byte>.Empty
                        else
                            let buf = conn.ReadBuffer
                            if buf.ReadableLength = 0 then
                                let! n = conn.Transport.FillAsync(buf, ct).ConfigureAwait(false)
                                if n <= 0 then
                                    finish false
                                    raise (IOException("Unexpected EOF before Content-Length reached"))
                            let take = int (min (int64 buf.ReadableLength) remaining)
                            let slice = buf.ReadableMemory.Slice(0, take)
                            pendingConsume <- take
                            remaining <- remaining - int64 take
                            return slice
                    with ex ->
                        finish false
                        return raise ex
            })

        member _.Dispose() =
            finish (remaining = 0L)

/// Zero-copy incremental HTTP/1.1 chunked transfer-encoding decoder (RFC 9112 §7.1).
type internal ChunkedBodyReader(conn: HttpConnection, keepAlive: bool, release: LeaseRelease) =
    let decoder = ChunkedDecoder()
    let mutable pendingConsume = 0
    let mutable released = 0

    let flushConsume () =
        if pendingConsume > 0 then
            conn.ReadBuffer.Consume(pendingConsume)
            pendingConsume <- 0

    let finish (clean: bool) =
        if Interlocked.Exchange(&released, 1) = 0 then
            if clean then
                flushConsume ()
            release (clean && keepAlive)

    let fillAsync (ct: CancellationToken) =
        task {
            let! n = conn.Transport.FillAsync(conn.ReadBuffer, ct).ConfigureAwait(false)
            if n <= 0 then
                raise (IOException("Unexpected EOF in chunked HTTP response"))
        }

    interface IBodyReader with
        member _.DeclaredLength = ValueNone

        member _.ReadAsync(ct) =
            ValueTask<ReadOnlyMemory<byte>>(task {
                if Volatile.Read(&released) <> 0 then
                    return ReadOnlyMemory<byte>.Empty
                else
                    try
                        flushConsume ()
                        let mutable result = ReadOnlyMemory<byte>.Empty
                        let mutable produced = false
                        while not produced do
                            ct.ThrowIfCancellationRequested()
                            let buf = conn.ReadBuffer
                            match decoder.Step(buf.ReadableSpan) with
                            | EndOfBody consumed ->
                                if consumed > 0 then buf.Consume(consumed)
                                finish true
                                produced <- true
                            | ChunkData(offset, length, consumed) ->
                                if offset > 0 then
                                    buf.Consume(offset)
                                    result <- buf.ReadableMemory.Slice(0, length)
                                    pendingConsume <- consumed - offset
                                else
                                    result <- buf.ReadableMemory.Slice(0, length)
                                    pendingConsume <- consumed
                                produced <- true
                            | NeedMoreBytes consumed ->
                                if consumed > 0 then buf.Consume(consumed)
                                do! fillAsync ct
                            | ChunkError msg ->
                                raise (InvalidDataException(msg))
                        return result
                    with ex ->
                        finish false
                        return raise ex
            })

        member _.Dispose() =
            finish decoder.IsDone

/// Zero-copy EOF-delimited HTTP/1.x body reader (connection is never reused).
type internal CloseDelimitedBodyReader(conn: HttpConnection, release: LeaseRelease) =
    let mutable pendingConsume = 0
    let mutable eof = false
    let mutable released = 0

    let flushConsume () =
        if pendingConsume > 0 then
            conn.ReadBuffer.Consume(pendingConsume)
            pendingConsume <- 0

    let finish () =
        if Interlocked.Exchange(&released, 1) = 0 then
            flushConsume ()
            release false

    interface IBodyReader with
        member _.DeclaredLength = ValueNone

        member _.ReadAsync(ct) =
            ValueTask<ReadOnlyMemory<byte>>(task {
                if eof || Volatile.Read(&released) <> 0 then
                    finish ()
                    return ReadOnlyMemory<byte>.Empty
                else
                    try
                        flushConsume ()
                        let buf = conn.ReadBuffer
                        if buf.ReadableLength = 0 then
                            let! n = conn.Transport.FillAsync(buf, ct).ConfigureAwait(false)
                            if n <= 0 then
                                eof <- true
                                finish ()
                                return ReadOnlyMemory<byte>.Empty
                            else
                                let take = buf.ReadableLength
                                let slice = buf.ReadableMemory.Slice(0, take)
                                pendingConsume <- take
                                return slice
                        else
                            let take = buf.ReadableLength
                            let slice = buf.ReadableMemory.Slice(0, take)
                            pendingConsume <- take
                            return slice
                    with
                    | :? IOException as ex when not ct.IsCancellationRequested ->
                        // Unauthenticated TLS EOF still throws IOException from TlsTransport.
                        finish ()
                        return raise ex
                    | ex ->
                        finish ()
                        return raise ex
            })

        member _.Dispose() =
            finish ()

module internal Http1Framing =
    /// RFC 9112 §6.3 strict message-length validation (prevents request/response smuggling).
    let validateAndClassify (methodName: HttpMethod) (status: int) (versionMinor: int) (headers: HeaderBlock) =
        Http1Core.validateAndClassify methodName status versionMinor headers

    let formatHostAuthority (uri: Uri) =
        Http1Core.formatHostAuthority uri

    let formatRequestTarget (uri: Uri) (proxy: ProxyTarget) =
        Http1Core.formatRequestTarget uri (match proxy with HttpProxy _ -> true | _ -> false)

    let mapTransportError (uri: Uri) (ex: exn) : FetchError =
        match ex with
        | :? OperationCanceledException -> Cancelled
        | :? DnsLookupException as dex -> DnsFailure(dex.Host, dex.Detail)
        | :? AuthenticationException as aex -> TlsFailure aex.Message
        | :? InvalidDataException as dex -> ProtocolError dex.Message
        | :? FetchException as fex -> fex.Error
        | :? IOException as ioex when ioex.Message.Contains("proxy", StringComparison.OrdinalIgnoreCase) -> ProxyFailure ioex.Message
        | :? IOException as ioex -> ConnectFailure(uri.IdnHost, uri.Port, ioex.Message)
        | :? System.Net.Sockets.SocketException as sex -> ConnectFailure(uri.IdnHost, uri.Port, sex.Message)
        | other -> ConnectFailure(uri.IdnHost, uri.Port, other.Message)
