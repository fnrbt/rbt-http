namespace Rbt.Http

open System
open System.Buffers
open System.IO
open System.Net
open System.Net.Sockets
open System.Text
open System.Threading
open System.Threading.Tasks
open Fsssl.TlsPipeline

[<Struct>]
type ProxyTarget =
    | Direct
    | HttpProxy of host: string * port: int
    | Socks5Proxy of host: string * port: int

type ProxyConfig =
    | NoProxy
    | Explicit of ProxyTarget
    | SystemEnvironment

/// Unified byte transport over either a raw TCP Socket or Rbt.Tls TlsTransport.
[<AllowNullLiteral>]
type IByteTransport =
    inherit IDisposable
    abstract FillAsync: SlabBuffer * CancellationToken -> ValueTask<int>
    abstract WriteAsync: ReadOnlyMemory<byte> * CancellationToken -> ValueTask
    abstract WriteSegmentsAsync: ReadOnlyMemory<byte> * ReadOnlyMemory<byte> list * CancellationToken -> ValueTask
    abstract IsConnected: bool
    abstract NegotiatedAlpn: string option
    abstract CloseAsync: CancellationToken -> ValueTask
    abstract Abort: unit -> unit

type internal PlainSocketTransport(socket: Socket) =
    let mutable disposed = 0

    let isDisposed () = Volatile.Read(&disposed) <> 0

    let sendAllAsync (data: ReadOnlyMemory<byte>) (ct: CancellationToken) : Task =
        task {
            let mutable rem = data
            while not rem.IsEmpty do
                let! sent = socket.SendAsync(rem, SocketFlags.None, ct).ConfigureAwait(false)
                if sent <= 0 then
                    raise (IOException("Socket closed during send"))
                rem <- rem.Slice(sent)
        }

    interface IByteTransport with
        member _.FillAsync(dest, ct) =
            ValueTask<int>(task {
                let mem = dest.GetWritableMemory(16384)
                let! count = socket.ReceiveAsync(mem, SocketFlags.None, ct).ConfigureAwait(false)
                if count > 0 then
                    (dest :> IBufferWriter<byte>).Advance(count)
                return count
            })

        member _.WriteAsync(data, ct) =
            ValueTask(sendAllAsync data ct)

        member _.WriteSegmentsAsync(first, rest, ct) =
            ValueTask(task {
                if not first.IsEmpty then
                    do! sendAllAsync first ct
                for seg in rest do
                    if not seg.IsEmpty then
                        do! sendAllAsync seg ct
            })

        member _.IsConnected =
            not (isDisposed ()) && socket.Connected

        member _.NegotiatedAlpn = None

        member _.CloseAsync(_ct) =
            ValueTask(task {
                if not (isDisposed ()) then
                    try socket.Shutdown(SocketShutdown.Send) with _ -> ()
            })

        member _.Abort() =
            if Interlocked.Exchange(&disposed, 1) = 0 then
                try socket.Dispose() with _ -> ()

        member this.Dispose() =
            (this :> IByteTransport).Abort()

type internal TlsByteTransport(tls: TlsTransport) =
    interface IByteTransport with
        member _.FillAsync(dest, ct) = tls.FillPlaintextAsync(dest, ct)
        member _.WriteAsync(data, ct) = tls.WritePlaintextAsync(data, ct)
        member _.WriteSegmentsAsync(first, rest, ct) = tls.WritePlaintextSegmentsAsync(first, rest, ct)
        member _.IsConnected = not tls.IsClosed
        member _.NegotiatedAlpn = tls.NegotiatedApplicationProtocol
        member _.CloseAsync(ct) = tls.CloseAsync(ct)
        member _.Abort() = tls.Abort()
        member _.Dispose() = (tls :> IDisposable).Dispose()

module internal ProxyResolution =
    let private env (name: string) =
        match Environment.GetEnvironmentVariable(name) with
        | null | "" -> None
        | v -> Some (v.Trim())

    let private isBypassed (host: string) (noProxy: string option) =
        match noProxy with
        | None -> false
        | Some raw ->
            let h = host.TrimEnd('.').ToLowerInvariant()
            raw.Split(',')
            |> Array.exists (fun entry ->
                let e = entry.Trim().TrimEnd('.').ToLowerInvariant()
                if e = "" then false
                elif e = "*" then true
                elif e.StartsWith(".", StringComparison.Ordinal) then
                    h = e.Substring(1) || h.EndsWith(e, StringComparison.Ordinal)
                else
                    h = e || h.EndsWith("." + e, StringComparison.Ordinal))

    let private parseProxyUri (raw: string) : Result<ProxyTarget, string> =
        let normalized = if raw.Contains("://") then raw else "http://" + raw
        let mutable uri = Unchecked.defaultof<Uri>
        if not (Uri.TryCreate(normalized, UriKind.Absolute, &uri)) then
            Error $"Invalid proxy URI: {raw}"
        elif uri.UserInfo <> "" then
            Error "Authenticated proxy tunnels are not supported"
        else
            match uri.Scheme.ToLowerInvariant() with
            | "http" ->
                let port = if uri.IsDefaultPort then 80 else uri.Port
                Ok (HttpProxy(uri.IdnHost, port))
            | "socks5" ->
                let port = if uri.IsDefaultPort then 1080 else uri.Port
                Ok (Socks5Proxy(uri.IdnHost, port))
            | scheme ->
                Error $"Unsupported proxy scheme: {scheme}"

    let resolve (config: ProxyConfig) (isTls: bool) (host: string) : Result<ProxyTarget, string> =
        match config with
        | NoProxy -> Ok Direct
        | Explicit target -> Ok target
        | SystemEnvironment ->
            let noProxy = env "NO_PROXY" |> Option.orElseWith (fun () -> env "no_proxy")
            if isBypassed host noProxy then Ok Direct
            else
                let selected =
                    if isTls then
                        env "HTTPS_PROXY"
                        |> Option.orElseWith (fun () -> env "https_proxy")
                        |> Option.orElseWith (fun () -> env "ALL_PROXY")
                        |> Option.orElseWith (fun () -> env "all_proxy")
                    else
                        env "HTTP_PROXY"
                        |> Option.orElseWith (fun () -> env "http_proxy")
                        |> Option.orElseWith (fun () -> env "ALL_PROXY")
                        |> Option.orElseWith (fun () -> env "all_proxy")
                match selected with
                | None -> Ok Direct
                | Some raw -> parseProxyUri raw

module internal TransportConnector =
    let private formatHostForHeader (host: string) (port: int) =
        let h =
            match IPAddress.TryParse(host) with
            | true, ip when ip.AddressFamily = AddressFamily.InterNetworkV6 && not (host.StartsWith("[")) -> $"[{host}]"
            | _ -> host
        $"{h}:{port}"

    let private receiveExactAsync (socket: Socket) (buf: byte[]) (offset: int) (count: int) (ct: CancellationToken) : Task =
        task {
            let mutable doneBytes = 0
            while doneBytes < count do
                let! n = socket.ReceiveAsync(Memory<byte>(buf, offset + doneBytes, count - doneBytes), SocketFlags.None, ct).ConfigureAwait(false)
                if n <= 0 then
                    raise (IOException("Unexpected EOF during SOCKS5 handshake"))
                doneBytes <- doneBytes + n
        }

    let private sendAllSocketAsync (socket: Socket) (data: ReadOnlyMemory<byte>) (ct: CancellationToken) : Task =
        task {
            let mutable rem = data
            while not rem.IsEmpty do
                let! n = socket.SendAsync(rem, SocketFlags.None, ct).ConfigureAwait(false)
                if n <= 0 then
                    raise (IOException("Unexpected EOF during proxy handshake"))
                rem <- rem.Slice(n)
        }

    let private socks5ConnectAsync (socket: Socket) (destHost: string) (destPort: int) (ct: CancellationToken) : Task =
        task {
            let buf = Array.zeroCreate<byte> 262
            buf.[0] <- 5uy
            buf.[1] <- 1uy
            buf.[2] <- 0uy // unauthenticated only
            do! sendAllSocketAsync socket (ReadOnlyMemory<byte>(buf, 0, 3)) ct
            do! receiveExactAsync socket buf 0 2 ct
            if buf.[0] <> 5uy || buf.[1] <> 0uy then
                raise (IOException("SOCKS5 proxy rejected unauthenticated access"))

            buf.[1] <- 1uy // CONNECT
            let portOffset =
                match IPAddress.TryParse(destHost) with
                | true, ip ->
                    buf.[3] <- if ip.AddressFamily = AddressFamily.InterNetwork then 1uy else 4uy
                    let mutable written = 0
                    ip.TryWriteBytes(Span<byte>(buf, 4, buf.Length - 4), &written) |> ignore
                    4 + written
                | _ ->
                    if destHost.Length > 255 then
                        raise (IOException("SOCKS5 destination name too long"))
                    buf.[3] <- 3uy
                    buf.[4] <- byte destHost.Length
                    5 + Encoding.ASCII.GetBytes(destHost, 0, destHost.Length, buf, 5)
            buf.[portOffset] <- byte (destPort >>> 8)
            buf.[portOffset + 1] <- byte destPort
            do! sendAllSocketAsync socket (ReadOnlyMemory<byte>(buf, 0, portOffset + 2)) ct
            do! receiveExactAsync socket buf 0 4 ct
            if buf.[0] <> 5uy || buf.[1] <> 0uy || buf.[2] <> 0uy then
                raise (IOException($"SOCKS5 proxy rejected CONNECT (reply {buf.[1]})"))
            if buf.[3] = 3uy then
                do! receiveExactAsync socket buf 4 1 ct
            let addrLen =
                match buf.[3] with
                | 1uy -> 4
                | 3uy -> int buf.[4]
                | 4uy -> 16
                | _ -> raise (IOException("Invalid SOCKS5 reply address type"))
            do! receiveExactAsync socket buf 0 (addrLen + 2) ct
        }

    let internal httpConnectTunnelAsync (socket: Socket) (destHost: string) (destPort: int) (ct: CancellationToken) : Task<byte[]> =
        task {
            use reqBuf = new SlabBuffer(256)
            let authority = formatHostForHeader destHost destPort
            match HeaderWriter.writeRequestLine "CONNECT" authority reqBuf with
            | Error msg -> raise (IOException(msg))
            | Ok () -> ()
            match HeaderWriter.writeHeaderLiteral (HeaderNames.Host()) authority reqBuf with
            | Error msg -> raise (IOException(msg))
            | Ok () -> ()
            HeaderWriter.writeEndOfHeaders reqBuf
            do! sendAllSocketAsync socket reqBuf.ReadableMemory ct

            use respBuf = new SlabBuffer(4096)
            let mutable finished = false
            let mutable preRead = Array.empty<byte>
            while not finished do
                match HttpParser.tryParseResponseHead respBuf 65536 128 with
                | Complete(status, _, _, headers, _) ->
                    (headers :> IDisposable).Dispose()
                    if status <> 200 then
                        raise (IOException($"HTTP proxy rejected CONNECT (status {status})"))
                    if respBuf.ReadableLength > 0 then
                        preRead <- respBuf.ReadableSpan.ToArray()
                    finished <- true
                | Malformed msg ->
                    raise (IOException($"Malformed HTTP proxy CONNECT response: {msg}"))
                | NeedMore ->
                    let mem = respBuf.GetWritableMemory(2048)
                    let! n = socket.ReceiveAsync(mem, SocketFlags.None, ct).ConfigureAwait(false)
                    if n <= 0 then
                        raise (IOException("HTTP proxy closed connection during CONNECT"))
                    (respBuf :> IBufferWriter<byte>).Advance(n)
            return preRead
        }

    /// Connect to (host, port) through `proxy`, optionally wrapping with Rbt.Tls.
    /// When `not isTls` and `proxy = HttpProxy`, connects to the proxy directly and
    /// caller sends absolute-form request targets.
    let connectAsync (tlsCtx: TlsClientContext) (isTls: bool) (host: string) (port: int) (proxy: ProxyTarget) (ct: CancellationToken) : Task<IByteTransport> =
        task {
            let socket = new Socket(SocketType.Stream, ProtocolType.Tcp, NoDelay = true)
            try
                match proxy with
                | Direct ->
                    do! socket.ConnectAsync(host, port, ct).ConfigureAwait(false)
                    if isTls then
                        let! tls = tlsCtx.ConnectAsync(host, port, socket, ReadOnlyMemory<byte>.Empty, ct).ConfigureAwait(false)
                        return (new TlsByteTransport(tls) :> IByteTransport)
                    else
                        return (new PlainSocketTransport(socket) :> IByteTransport)
                | Socks5Proxy(pHost, pPort) ->
                    do! socket.ConnectAsync(pHost, pPort, ct).ConfigureAwait(false)
                    do! socks5ConnectAsync socket host port ct
                    if isTls then
                        let! tls = tlsCtx.ConnectAsync(host, port, socket, ReadOnlyMemory<byte>.Empty, ct).ConfigureAwait(false)
                        return (new TlsByteTransport(tls) :> IByteTransport)
                    else
                        return (new PlainSocketTransport(socket) :> IByteTransport)
                | HttpProxy(pHost, pPort) ->
                    do! socket.ConnectAsync(pHost, pPort, ct).ConfigureAwait(false)
                    if isTls then
                        let! preRead = httpConnectTunnelAsync socket host port ct
                        let! tls = tlsCtx.ConnectAsync(host, port, socket, ReadOnlyMemory<byte>(preRead), ct).ConfigureAwait(false)
                        return (new TlsByteTransport(tls) :> IByteTransport)
                    else
                        return (new PlainSocketTransport(socket) :> IByteTransport)
            with ex ->
                try socket.Dispose() with _ -> ()
                return raise ex
        }
