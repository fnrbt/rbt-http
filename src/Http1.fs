namespace Rbt.Http

open System
open System.Buffers
open System.Collections.Generic
open System.IO
open System.Security.Authentication
open System.Threading
open System.Threading.Tasks
open Fsssl.TlsPipeline

[<Struct>]
type HttpMethod =
    | Get
    | Head
    | Post
    | Put
    | Delete
    | Patch
    | Options
    | Custom of string

    member this.AsString =
        match this with
        | Get -> "GET"
        | Head -> "HEAD"
        | Post -> "POST"
        | Put -> "PUT"
        | Delete -> "DELETE"
        | Patch -> "PATCH"
        | Options -> "OPTIONS"
        | Custom s -> s

    static member Parse(text: string) =
        if String.IsNullOrWhiteSpace text then Get
        else
            match text.Trim().ToUpperInvariant() with
            | "GET" -> Get
            | "HEAD" -> Head
            | "POST" -> Post
            | "PUT" -> Put
            | "DELETE" -> Delete
            | "PATCH" -> Patch
            | "OPTIONS" -> Options
            | other -> Custom other

type RequestBody =
    | Empty
    | Bytes of ReadOnlyMemory<byte>
    | Segments of ReadOnlyMemory<byte> list
    | Utf8Text of text: string * contentType: string voption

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
type internal ConnectionPool(tlsCtx: TlsClientContext, maxPerOrigin: int, idleTimeoutMs: int64) =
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
            let! transport = TransportConnector.connectAsync tlsCtx key.IsTls key.Host key.Port key.Proxy ct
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

type internal EmptyBodyReader(release: LeaseRelease, declared: int64 voption) =
    let mutable doneFlag = 0
    do release true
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

type private ChunkState =
    | ReadChunkSize
    | ReadChunkData of remaining: int64
    | ReadChunkCrlf
    | ReadTrailers
    | ChunkDone

/// Zero-copy incremental HTTP/1.1 chunked transfer-encoding decoder (RFC 9112 §7.1).
type internal ChunkedBodyReader(conn: HttpConnection, keepAlive: bool, release: LeaseRelease) =
    let mutable state = ReadChunkSize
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

    let tryParseChunkSizeLine (sp: ReadOnlySpan<byte>) : struct (int * int64) =
        // Returns (consumedBytes, size) or (0, -1) if need more, or (-1, -1) if malformed.
        let mutable nl = -1
        let mutable i = 0
        while nl < 0 && i + 1 < sp.Length do
            if sp.[i] = 0x0Duy && sp.[i + 1] = 0x0Auy then
                nl <- i
            elif sp.[i] = 0x0Auy then
                nl <- -2
            else
                i <- i + 1
        if nl = -2 then struct (-1, -1L)
        elif nl < 0 then
            if sp.Length > 8192 then struct (-1, -1L)
            else struct (0, -1L)
        elif nl = 0 then
            struct (-1, -1L)
        else
            let mutable size = 0L
            let mutable sawDigit = false
            let mutable j = 0
            let mutable ok = true
            while ok && j < nl do
                let b = sp.[j]
                if b = byte ';' || b = 0x20uy || b = 0x09uy then
                    j <- nl // chunk extension begins
                else
                    let d =
                        if b >= byte '0' && b <= byte '9' then int64 (b - byte '0')
                        elif b >= byte 'a' && b <= byte 'f' then int64 (b - byte 'a' + 10uy)
                        elif b >= byte 'A' && b <= byte 'F' then int64 (b - byte 'A' + 10uy)
                        else -1L
                    if d < 0L || size > (Int64.MaxValue - d) / 16L then
                        ok <- false
                    else
                        size <- size * 16L + d
                        sawDigit <- true
                        j <- j + 1
            if not ok || not sawDigit then struct (-1, -1L)
            else struct (nl + 2, size)

    let tryFindTrailerEnd (sp: ReadOnlySpan<byte>) : int =
        let mutable nl = -1
        let mutable i = 0
        while nl < 0 && i + 1 < sp.Length do
            if sp.[i] = 0x0Duy && sp.[i + 1] = 0x0Auy then nl <- i
            elif sp.[i] = 0x0Auy then nl <- -2
            else i <- i + 1
        nl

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
                            match state with
                            | ChunkDone ->
                                finish true
                                produced <- true
                            | ReadChunkSize ->
                                let struct (consumed, size) = tryParseChunkSizeLine buf.ReadableSpan
                                if consumed < 0 then
                                    raise (InvalidDataException("Malformed HTTP chunk size"))
                                elif consumed = 0 then
                                    do! fillAsync ct
                                else
                                    buf.Consume(consumed)
                                    state <- if size = 0L then ReadTrailers else ReadChunkData size
                            | ReadChunkData rem ->
                                if buf.ReadableLength = 0 then
                                    do! fillAsync ct
                                else
                                    let take = int (min (int64 buf.ReadableLength) rem)
                                    result <- buf.ReadableMemory.Slice(0, take)
                                    pendingConsume <- take
                                    let nextRem = rem - int64 take
                                    state <- if nextRem = 0L then ReadChunkCrlf else ReadChunkData nextRem
                                    produced <- true
                            | ReadChunkCrlf ->
                                if buf.ReadableLength < 2 then
                                    do! fillAsync ct
                                else
                                    let sp = buf.ReadableSpan
                                    if sp.[0] <> 0x0Duy || sp.[1] <> 0x0Auy then
                                        raise (InvalidDataException("Missing CRLF after HTTP chunk data"))
                                    buf.Consume(2)
                                    state <- ReadChunkSize
                            | ReadTrailers ->
                                let nl = tryFindTrailerEnd buf.ReadableSpan
                                if nl = -2 then
                                    raise (InvalidDataException("Malformed HTTP chunk trailer"))
                                elif nl < 0 then
                                    if buf.ReadableLength > 65536 then
                                        raise (InvalidDataException("HTTP chunk trailers too large"))
                                    do! fillAsync ct
                                elif nl = 0 then
                                    buf.Consume(2)
                                    state <- ChunkDone
                                else
                                    buf.Consume(nl + 2)
                        return result
                    with ex ->
                        finish false
                        return raise ex
            })

        member _.Dispose() =
            finish (match state with ChunkDone -> true | _ -> false)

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

[<Struct>]
type internal BodyFraming =
    | FrameNoBody
    | FrameEmpty
    | FrameContentLength of int64
    | FrameChunked
    | FrameCloseDelimited

module internal Http1Framing =
    /// RFC 9112 §6.3 strict message-length validation (prevents request/response smuggling).
    let validateAndClassify (methodName: HttpMethod) (status: int) (versionMinor: int) (headers: HeaderBlock) =
        let hasTe = headers.TryGetFirst(HeaderNames.TransferEncoding()).IsSome
        let isChunked = headers.HasTokenIgnoreCase(HeaderNames.TransferEncoding(), "chunked"B)
        let mutable clCount = 0
        let mutable clValue = -1L
        let mutable clError : string option = None

        headers.IterValues(HeaderNames.ContentLength(), fun v ->
            match v.TrimOws().TryParseInt64() with
            | ValueNone -> clError <- Some "Invalid Content-Length header"
            | ValueSome n ->
                if clCount = 0 then clValue <- n
                elif n <> clValue then clError <- Some "Conflicting duplicate Content-Length headers"
                clCount <- clCount + 1)

        if clError.IsSome then Error clError.Value
        elif hasTe && clCount > 0 then Error "Response contains both Transfer-Encoding and Content-Length"
        elif hasTe && not isChunked then Error "Unsupported Transfer-Encoding in response"
        else
            let keepAlive =
                if headers.HasTokenIgnoreCase(HeaderNames.Connection(), "close"B) then false
                elif versionMinor >= 1 then true
                else headers.HasTokenIgnoreCase(HeaderNames.Connection(), "keep-alive"B)
            let noBody =
                methodName = Head
                || (status >= 100 && status < 200)
                || status = 204
                || status = 304
            if noBody then Ok (FrameNoBody, keepAlive)
            elif isChunked then Ok (FrameChunked, keepAlive)
            elif clCount > 0 then
                if clValue = 0L then Ok (FrameEmpty, keepAlive)
                else Ok (FrameContentLength clValue, keepAlive)
            else Ok (FrameCloseDelimited, false)

    let formatHostAuthority (uri: Uri) =
        let host = if uri.HostNameType = UriHostNameType.IPv6 then uri.Host else uri.IdnHost
        if uri.IsDefaultPort then host else $"{host}:{uri.Port}"

    let formatRequestTarget (uri: Uri) (proxy: ProxyTarget) =
        match proxy with
        | HttpProxy _ when uri.Scheme.Equals("http", StringComparison.OrdinalIgnoreCase) ->
            let left = uri.GetLeftPart(UriPartial.Query)
            left
        | _ ->
            let pq = uri.PathAndQuery
            if String.IsNullOrEmpty pq then "/" else pq

    let mapTransportError (uri: Uri) (ex: exn) : FetchError =
        match ex with
        | :? OperationCanceledException -> Cancelled
        | :? AuthenticationException as aex -> TlsFailure aex.Message
        | :? InvalidDataException as dex -> ProtocolError dex.Message
        | :? FetchException as fex -> fex.Error
        | :? IOException as ioex when ioex.Message.Contains("proxy", StringComparison.OrdinalIgnoreCase) -> ProxyFailure ioex.Message
        | :? IOException as ioex -> ConnectFailure(uri.IdnHost, uri.Port, ioex.Message)
        | :? System.Net.Sockets.SocketException as sex -> ConnectFailure(uri.IdnHost, uri.Port, sex.Message)
        | other -> ConnectFailure(uri.IdnHost, uri.Port, other.Message)
