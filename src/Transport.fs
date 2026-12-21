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

/// Unified byte transport over either a raw TCP Socket, Rbt.Tls TlsTransport, or custom capability stream.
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

/// Interceptible network capability abstracting DNS resolution and TCP connection establishment.
/// Supply a custom implementation to FetchClient / WsClient to intercept or sandbox all outbound
/// DNS and socket traffic with zero ambient network calls.
[<AllowNullLiteral>]
type INetCapability =
    /// Resolve a hostname to one or more IP addresses.
    abstract ResolveHostAsync: host: string * ct: CancellationToken -> ValueTask<IPAddress[]>
    /// Open a connected byte transport to the specified IP address and TCP port.
    abstract ConnectTcpAsync: address: IPAddress * port: int * ct: CancellationToken -> ValueTask<IByteTransport>

type internal DnsLookupException(host: string, detail: string, inner: exn) =
    inherit IOException($"DNS lookup failed for {host}: {detail}", inner)
    member _.Host = host
    member _.Detail = detail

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

    member internal _.Socket = socket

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

/// Default INetCapability backed by System.Net.Dns and System.Net.Sockets.Socket.
type DotNetNetCapability() =
    static let defaultInstance : INetCapability = new DotNetNetCapability() :> INetCapability

    static member Default : INetCapability = defaultInstance

    interface INetCapability with
        member _.ResolveHostAsync(host, ct) =
            match IPAddress.TryParse(host) with
            | true, ip -> ValueTask<IPAddress[]>([| ip |])
            | _ -> ValueTask<IPAddress[]>(Dns.GetHostAddressesAsync(host, ct))

        member _.ConnectTcpAsync(address, port, ct) =
            ValueTask<IByteTransport>(task {
                let socket = new Socket(address.AddressFamily, SocketType.Stream, ProtocolType.Tcp, NoDelay = true)
                try
                    do! socket.ConnectAsync(address, port, ct).ConfigureAwait(false)
                    return (new PlainSocketTransport(socket) :> IByteTransport)
                with ex ->
                    try socket.Dispose() with _ -> ()
                    return raise ex
            })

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

    let private ensureBytesAsync (transport: IByteTransport) (buf: SlabBuffer) (needed: int) (ct: CancellationToken) : Task =
        task {
            while buf.ReadableLength < needed do
                let! n = transport.FillAsync(buf, ct).ConfigureAwait(false)
                if n <= 0 then
                    raise (IOException("Unexpected EOF during SOCKS5 handshake"))
        }

    let internal socks5ConnectTransportAsync (transport: IByteTransport) (destHost: string) (destPort: int) (ct: CancellationToken) : Task =
        task {
            use readBuf = new SlabBuffer(512)
            let buf = Array.zeroCreate<byte> 262
            buf.[0] <- 5uy
            buf.[1] <- 1uy
            buf.[2] <- 0uy // unauthenticated only
            do! transport.WriteAsync(ReadOnlyMemory<byte>(buf, 0, 3), ct).ConfigureAwait(false)
            do! ensureBytesAsync transport readBuf 2 ct
            let g0, g1 =
                let greet = readBuf.ReadableSpan
                greet.[0], greet.[1]
            if g0 <> 5uy || g1 <> 0uy then
                raise (IOException("SOCKS5 proxy rejected unauthenticated access"))
            readBuf.Consume(2)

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
            do! transport.WriteAsync(ReadOnlyMemory<byte>(buf, 0, portOffset + 2), ct).ConfigureAwait(false)
            do! ensureBytesAsync transport readBuf 4 ct
            let r0, r1, r2, atyp =
                let s = readBuf.ReadableSpan
                s.[0], s.[1], s.[2], s.[3]
            if r0 <> 5uy || r1 <> 0uy || r2 <> 0uy then
                raise (IOException($"SOCKS5 proxy rejected CONNECT (reply {r1})"))
            let headerConsumed, addrLen =
                match atyp with
                | 1uy -> 4, 4
                | 4uy -> 4, 16
                | 3uy -> -1, -1
                | _ -> raise (IOException("Invalid SOCKS5 reply address type"))
            if headerConsumed < 0 then
                do! ensureBytesAsync transport readBuf 5 ct
                let domainLen = int readBuf.ReadableSpan.[4]
                let totalReply = 5 + domainLen + 2
                do! ensureBytesAsync transport readBuf totalReply ct
                readBuf.Consume(totalReply)
            else
                let totalReply = headerConsumed + addrLen + 2
                do! ensureBytesAsync transport readBuf totalReply ct
                readBuf.Consume(totalReply)
        }

    let internal httpConnectTunnelTransportAsync (transport: IByteTransport) (destHost: string) (destPort: int) (ct: CancellationToken) : Task<byte[]> =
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
            do! transport.WriteAsync(reqBuf.ReadableMemory, ct).ConfigureAwait(false)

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
                    let! n = transport.FillAsync(respBuf, ct).ConfigureAwait(false)
                    if n <= 0 then
                        raise (IOException("HTTP proxy closed connection during CONNECT"))
            return preRead
        }

    let internal httpConnectTunnelAsync (socket: Socket) (destHost: string) (destPort: int) (ct: CancellationToken) : Task<byte[]> =
        let transport = new PlainSocketTransport(socket) :> IByteTransport
        httpConnectTunnelTransportAsync transport destHost destPort ct

    let private dialEndpointAsync (netCap: INetCapability) (host: string) (port: int) (ct: CancellationToken) : Task<IByteTransport> =
        task {
            let! addrs =
                task {
                    try
                        return! netCap.ResolveHostAsync(host, ct).ConfigureAwait(false)
                    with
                    | :? OperationCanceledException as cex -> return raise cex
                    | ex -> return raise (DnsLookupException(host, ex.Message, ex))
                }
            if isNull addrs || addrs.Length = 0 then
                raise (DnsLookupException(host, "DNS lookup returned no addresses", null))
                return Unchecked.defaultof<IByteTransport>
            else
                let mutable connected : IByteTransport = null
                let mutable lastEx : exn = null
                let mutable i = 0
                while isNull connected && i < addrs.Length do
                    ct.ThrowIfCancellationRequested()
                    try
                        let! t = netCap.ConnectTcpAsync(addrs.[i], port, ct).ConfigureAwait(false)
                        connected <- t
                    with
                    | :? OperationCanceledException as cex -> raise cex
                    | ex -> lastEx <- ex
                    i <- i + 1
                if not (isNull connected) then
                    return connected
                elif not (isNull lastEx) then
                    raise lastEx
                    return Unchecked.defaultof<IByteTransport>
                else
                    raise (IOException($"Failed to connect to {host}:{port}"))
                    return Unchecked.defaultof<IByteTransport>
        }

    let private upgradeTlsIfNeeded (tlsCtx: TlsClientContext) (isTls: bool) (host: string) (port: int) (rawTransport: IByteTransport) (preRead: byte[]) (ct: CancellationToken) : Task<IByteTransport> =
        task {
            if not isTls then
                return rawTransport
            else
                match rawTransport with
                | :? PlainSocketTransport as pst ->
                    let! tls = tlsCtx.ConnectAsync(host, port, pst.Socket, ReadOnlyMemory<byte>(preRead), ct).ConfigureAwait(false)
                    return (new TlsByteTransport(tls) :> IByteTransport)
                | _ ->
                    return raise (IOException("TLS upgrade requires a socket-backed transport from INetCapability"))
        }

    /// Connect to (host, port) through `proxy` using `netCap`, optionally wrapping with Rbt.Tls.
    /// When `not isTls` and `proxy = HttpProxy`, connects to the proxy directly and
    /// caller sends absolute-form request targets.
    let connectAsync (netCap: INetCapability) (tlsCtx: TlsClientContext) (isTls: bool) (host: string) (port: int) (proxy: ProxyTarget) (ct: CancellationToken) : Task<IByteTransport> =
        task {
            let effCap = if isNull netCap then DotNetNetCapability.Default else netCap
            let mutable rawTransport : IByteTransport = null
            try
                match proxy with
                | Direct ->
                    let! t = dialEndpointAsync effCap host port ct
                    rawTransport <- t
                    return! upgradeTlsIfNeeded tlsCtx isTls host port rawTransport Array.empty<byte> ct
                | Socks5Proxy(pHost, pPort) ->
                    let! t = dialEndpointAsync effCap pHost pPort ct
                    rawTransport <- t
                    do! socks5ConnectTransportAsync rawTransport host port ct
                    return! upgradeTlsIfNeeded tlsCtx isTls host port rawTransport Array.empty<byte> ct
                | HttpProxy(pHost, pPort) ->
                    let! t = dialEndpointAsync effCap pHost pPort ct
                    rawTransport <- t
                    if isTls then
                        let! preRead = httpConnectTunnelTransportAsync rawTransport host port ct
                        return! upgradeTlsIfNeeded tlsCtx true host port rawTransport preRead ct
                    else
                        return rawTransport
            with ex ->
                if not (isNull rawTransport) then
                    try rawTransport.Abort() with _ -> ()
                return raise ex
        }
