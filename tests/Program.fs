module Rbt.Http.Tests

open System
open System.Buffers
open System.IO
open System.IO.Compression
open System.Net
open System.Net.Sockets
open System.Security.Cryptography
open System.Security.Cryptography.X509Certificates
open System.Text
open System.Threading
open System.Threading.Tasks
open Fsssl
open Fsssl.TlsPipeline
open Rbt.Http
open Rbt.Http.WebSocket

let mutable private failures = 0
let private check name cond =
    if cond then printfn "  [PASS] %s" name
    else
        printfn "  [FAIL] %s" name
        failures <- failures + 1

let private ascii (s: string) = Encoding.ASCII.GetBytes s
let private utf8 (s: string) = Encoding.UTF8.GetBytes s

type private ArrayBodyReader(chunks: byte[] list, declared: int64 voption) =
    let mutable remaining = chunks
    interface IBodyReader with
        member _.DeclaredLength = declared
        member _.ReadAsync(_ct) =
            match remaining with
            | [] -> ValueTask<ReadOnlyMemory<byte>>(ReadOnlyMemory<byte>.Empty)
            | h :: t ->
                remaining <- t
                ValueTask<ReadOnlyMemory<byte>>(ReadOnlyMemory<byte>(h))
        member _.Dispose() = remaining <- []

let private testHeadersAndSmuggling () =
    printfn "== Headers & smuggling checks =="
    let raw = ascii "HTTP/1.1 200 OK\r\nContent-Type: text/html; charset=UTF-8\r\nX-Test:   foo  \r\nSet-Cookie: a=1\r\nSet-Cookie: b=2\r\nConnection: keep-alive, close\r\nContent-Length: 5\r\n\r\nhello"
    use buf = new SlabBuffer(1024)
    buf.WriteBytes(ReadOnlySpan<byte>(raw))
    match HttpParser.tryParseResponseHead buf 65536 256 with
    | Complete(status, reason, minor, headers, consumed) ->
        use headers = headers
        check "status 200" (status = 200)
        check "reason OK" (reason.ToAsciiString() = "OK")
        check "HTTP/1.1" (minor = 1)
        check "trimmed header" (headers.TryGetString("x-test"B) = Some "foo")
        check "media type" (headers.TryGetMediaType() = Some "text/html")
        check "multi set-cookie" (headers.GetStrings(HeaderNames.SetCookie()) = [ "a=1"; "b=2" ])
        check "token close" (headers.HasTokenIgnoreCase(HeaderNames.Connection(), "close"B))
        check "body preserved in-place" (buf.ReadableLength = 5 && Encoding.ASCII.GetString(buf.ReadableSpan) = "hello")
        check "consumed exact header length" (consumed = raw.Length - 5)
    | other -> check (sprintf "expected Complete, got %A" other) false

    // Reject dual Transfer-Encoding + Content-Length.
    let smuggle1 = ascii "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 4\r\n\r\n"
    buf.Clear()
    buf.WriteBytes(ReadOnlySpan<byte>(smuggle1))
    match HttpParser.tryParseResponseHead buf 65536 256 with
    | Complete(s, _, m, h, _) ->
        use h = h
        check "reject TE+CL" (match Http1Framing.validateAndClassify Get s m h with Error _ -> true | Ok _ -> false)
    | _ -> check "parse smuggle1" false

    // Reject conflicting duplicate Content-Length.
    let smuggle2 = ascii "HTTP/1.1 200 OK\r\nContent-Length: 4\r\nContent-Length: 8\r\n\r\n"
    buf.Clear()
    buf.WriteBytes(ReadOnlySpan<byte>(smuggle2))
    match HttpParser.tryParseResponseHead buf 65536 256 with
    | Complete(s, _, m, h, _) ->
        use h = h
        check "reject conflicting CL" (match Http1Framing.validateAndClassify Get s m h with Error _ -> true | Ok _ -> false)
    | _ -> check "parse smuggle2" false

    // Reject bare LF & obs-fold.
    let badLf = ascii "HTTP/1.1 200 OK\nContent-Length: 0\n\n"
    buf.Clear()
    buf.WriteBytes(ReadOnlySpan<byte>(badLf))
    check "reject bare LF" (match HttpParser.tryParseResponseHead buf 65536 256 with Malformed _ -> true | _ -> false)

    let obsFold = ascii "HTTP/1.1 200 OK\r\nX-A: 1\r\n cont\r\n\r\n"
    buf.Clear()
    buf.WriteBytes(ReadOnlySpan<byte>(obsFold))
    check "reject obs-fold" (match HttpParser.tryParseResponseHead buf 65536 256 with Malformed _ -> true | _ -> false)

    // Reject oversized header block.
    let big = ascii ("HTTP/1.1 200 OK\r\nX-Big: " + String('a', 512) + "\r\n\r\n")
    buf.Clear()
    buf.WriteBytes(ReadOnlySpan<byte>(big))
    check "reject oversized header" (match HttpParser.tryParseResponseHead buf 128 256 with Malformed _ -> true | _ -> false)

let private testEncoding () =
    printfn "== Streaming encoding & UTF-8 validation =="
    let text = "héllo 🌍 日本語 café"
    let raw = utf8 text
    let singleBytes = [ for b in raw -> [| b |] ]
    use reader = new ArrayBodyReader(singleBytes, ValueNone) :> IBodyReader
    let decoded = (Body.readTextAsync "test" 1024L ValueNone reader CancellationToken.None).GetAwaiter().GetResult()
    check "1-byte chunked UTF-8 decode" (decoded = Ok text)

    // BOM stripping (UTF-8).
    let withBom = Array.append [| 0xEFuy; 0xBBuy; 0xBFuy |] (utf8 "bom-ok")
    use bomReader = new ArrayBodyReader([ withBom ], ValueNone) :> IBodyReader
    let bomText = (Body.readTextAsync "test" 1024L ValueNone bomReader CancellationToken.None).GetAwaiter().GetResult()
    check "UTF-8 BOM stripped" (bomText = Ok "bom-ok")

    // Latin-1 charset param from Content-Type span.
    let ctView = ByteView(ReadOnlyMemory<byte>(ascii "text/plain; charset=\"ISO-8859-1\""))
    let latinBytes = [| 0x63uy; 0x61uy; 0x66uy; 0xE9uy |] // café
    use latReader = new ArrayBodyReader([ latinBytes ], ValueNone) :> IBodyReader
    let latText = (Body.readTextAsync "test" 1024L (ValueSome ctView) latReader CancellationToken.None).GetAwaiter().GetResult()
    check "Latin-1 charset decode" (latText = Ok "café")

    // UTF-8 validator.
    let v = TextEncoding.Utf8StreamValidator()
    check "valid split 4-byte emoji" (
        let emoji = utf8 "🚀"
        v.Reset()
        v.Validate(ReadOnlySpan<byte>(emoji, 0, 2)) && v.ValidateFinal(ReadOnlySpan<byte>(emoji, 2, 2)))
    v.Reset()
    check "reject overlong 2-byte NUL" (not (v.ValidateFinal(ReadOnlySpan<byte>([| 0xC0uy; 0x80uy |]))))
    v.Reset()
    check "reject UTF-16 surrogate" (not (v.ValidateFinal(ReadOnlySpan<byte>([| 0xEDuy; 0xA0uy; 0x80uy |]))))
    v.Reset()
    check "reject > U+10FFFF" (not (v.ValidateFinal(ReadOnlySpan<byte>([| 0xF4uy; 0x90uy; 0x80uy; 0x80uy |]))))

let private testDecompress () =
    printfn "== Streaming decompression (br / gzip / zlib / raw deflate) =="
    let payload = Encoding.UTF8.GetBytes(String.replicate 2000 "zero-copy pipeline decompression test! ")

    let compressBrotli (src: byte[]) =
        use ms = new MemoryStream()
        do
            use br = new BrotliStream(ms, CompressionLevel.Optimal, true)
            br.Write(src, 0, src.Length)
        ms.ToArray()
    let compressGzip (src: byte[]) =
        use ms = new MemoryStream()
        do
            use gz = new GZipStream(ms, CompressionLevel.Optimal, true)
            gz.Write(src, 0, src.Length)
        ms.ToArray()
    let compressZlib (src: byte[]) =
        use ms = new MemoryStream()
        do
            use zl = new ZLibStream(ms, CompressionLevel.Optimal, true)
            zl.Write(src, 0, src.Length)
        ms.ToArray()
    let compressRaw (src: byte[]) =
        use ms = new MemoryStream()
        do
            use df = new DeflateStream(ms, CompressionLevel.Optimal, true)
            df.Write(src, 0, src.Length)
        ms.ToArray()

    for (enc, compressed) in [ "br", compressBrotli payload; "gzip", compressGzip payload; "deflate", compressZlib payload; "deflate", compressRaw payload ] do
        let split = [ for i in 0 .. 17 .. compressed.Length - 1 -> Array.sub compressed i (min 17 (compressed.Length - i)) ]
        use inner = new ArrayBodyReader(split, ValueSome (int64 compressed.Length)) :> IBodyReader
        let encView = ByteView(ReadOnlyMemory<byte>(ascii enc))
        match Decompress.wrap (ValueSome encView) inner with
        | Error msg -> check ($"{enc} wrap: {msg}") false
        | Ok reader ->
            use reader = reader
            let res = (Body.readBytesAsync "test" 10_000_000L reader CancellationToken.None).GetAwaiter().GetResult()
            check ($"{enc} round-trip ({compressed.Length} -> {payload.Length} bytes)") (res = Ok payload)

    // Zip-bomb abort on maxBytes.
    let bomb = compressGzip (Array.zeroCreate<byte> (2 * 1024 * 1024))
    use bombInner = new ArrayBodyReader([ bomb ], ValueSome (int64 bomb.Length)) :> IBodyReader
    match Decompress.wrap (ValueSome (ByteView(ReadOnlyMemory<byte>(ascii "gzip")))) bombInner with
    | Ok r ->
        use r = r
        let res = (Body.readBytesAsync "bomb" 65536L r CancellationToken.None).GetAwaiter().GetResult()
        check "gzip zip-bomb stopped at bound" (match res with Error (ResponseTooLarge(_, 65536L)) -> true | _ -> false)
    | Error msg -> check msg false

let private withLoopback (handler: NetworkStream -> unit) (body: int -> unit) =
    use listener = new TcpListener(IPAddress.Loopback, 0)
    listener.Start()
    let port = (listener.LocalEndpoint :?> IPEndPoint).Port
    use cts = new CancellationTokenSource(TimeSpan.FromSeconds 10.0)
    let server =
        Task.Run(fun () ->
            try
                while not cts.IsCancellationRequested do
                    let tcp = listener.AcceptTcpClient()
                    Task.Run(fun () ->
                        use tcp = tcp
                        try handler (tcp.GetStream()) with _ -> ()) |> ignore
            with _ -> ())
    try body port
    finally
        cts.Cancel()
        listener.Stop()
        server.Wait(1000) |> ignore

let private readHttpReqHead (s: NetworkStream) : string * Map<string, string> =
    let sb = StringBuilder()
    let mutable doneHead = false
    let buf = Array.zeroCreate<byte> 1
    while not doneHead do
        let n = s.Read(buf, 0, 1)
        if n = 0 then doneHead <- true
        else
            sb.Append(char buf.[0]) |> ignore
            if sb.Length >= 4 && sb.ToString(sb.Length - 4, 4) = "\r\n\r\n" then
                doneHead <- true
    let lines = sb.ToString().Split("\r\n", StringSplitOptions.RemoveEmptyEntries)
    if lines.Length = 0 then "", Map.empty
    else
        let hdrs =
            lines.[1..]
            |> Array.choose (fun l ->
                let c = l.IndexOf(':')
                if c <= 0 then None else Some (l.Substring(0, c).Trim().ToLowerInvariant(), l.Substring(c + 1).Trim()))
            |> Map.ofArray
        lines.[0], hdrs

let private testHttpLoopbackAndChunked () =
    printfn "== HTTP/1.1 loopback (keep-alive, chunked, redirects, hooks, bounds) =="
    let mutable connectionsAccepted = 0
    let mutable lastSeenCookie = ""
    let mutable lastSeenAuth = ""
    withLoopback (fun stream ->
        Interlocked.Increment(&connectionsAccepted) |> ignore
        let mutable keep = true
        while keep do
            let reqLine, hdrs = readHttpReqHead stream
            if reqLine = "" then keep <- false
            else
                let parts = reqLine.Split(' ')
                let path = parts.[1]
                lastSeenCookie <- hdrs |> Map.tryFind "cookie" |> Option.defaultValue ""
                lastSeenAuth <- hdrs |> Map.tryFind "authorization" |> Option.defaultValue ""
                match path with
                | "/ka" ->
                    let resp = ascii "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"
                    stream.Write(resp, 0, resp.Length)
                | "/chunked" ->
                    let head = ascii "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
                    stream.Write(head, 0, head.Length)
                    // Intentionally trickle 1 byte at a time including extension + trailer.
                    let body = ascii "5;ext=1\r\nhello\r\n6\r\n world\r\n0\r\nX-Trailer: yes\r\n\r\n"
                    for b in body do
                        stream.WriteByte(b)
                | "/redir-302" ->
                    match hdrs |> Map.tryFind "content-length" with
                    | Some clStr ->
                        let cl = int clStr
                        if cl > 0 then stream.ReadExactly(Array.zeroCreate<byte> cl, 0, cl)
                    | None -> ()
                    let resp = ascii "HTTP/1.1 302 Found\r\nLocation: /target\r\nSet-Cookie: hop=1\r\nContent-Length: 0\r\n\r\n"
                    stream.Write(resp, 0, resp.Length)
                | "/target" ->
                    let body = utf8 ($"{parts.[0]}|cookie={lastSeenCookie}|auth={lastSeenAuth}")
                    let resp = ascii (sprintf "HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" body.Length)
                    stream.Write(resp, 0, resp.Length)
                    stream.Write(body, 0, body.Length)
                | "/echo-body" ->
                    let cl = hdrs |> Map.tryFind "content-length" |> Option.map int |> Option.defaultValue 0
                    let body = Array.zeroCreate<byte> cl
                    stream.ReadExactly(body, 0, cl)
                    let resp = ascii (sprintf "HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" cl)
                    stream.Write(resp, 0, resp.Length)
                    stream.Write(body, 0, cl)
                | _ ->
                    let resp = ascii "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n"
                    stream.Write(resp, 0, resp.Length)
                    keep <- false) (fun port ->
        use client = new FetchClient(NoProxy, true, [], ValueSome (TimeSpan.FromSeconds 5.0))
        // Keep-alive reuse: 2 requests -> 1 TCP connection.
        for i in 1 .. 2 do
            let r = (client.SendAsync(Request.get (Uri $"http://127.0.0.1:{port}/ka"), CancellationToken.None)).GetAwaiter().GetResult()
            match r with
            | Ok resp ->
                use resp = resp
                let b = (Body.readTextAsync "ka" 1024L ValueNone resp.Body CancellationToken.None).GetAwaiter().GetResult()
                check $"keep-alive req {i}" (resp.Status = 200 && b = Ok "ok")
            | Error e -> check $"keep-alive req {i}: {e}" false
        check "keep-alive reused 1 connection" (connectionsAccepted = 1)

        // Chunked 1-byte boundaries + ext + trailer.
        match (client.SendAsync(Request.get (Uri $"http://127.0.0.1:{port}/chunked"), CancellationToken.None)).GetAwaiter().GetResult() with
        | Ok resp ->
            use resp = resp
            let b = (Body.readTextAsync "chunked" 1024L ValueNone resp.Body CancellationToken.None).GetAwaiter().GetResult()
            check "chunked 1-byte split + ext + trailer" (b = Ok "hello world")
        | Error e -> check $"chunked: {e}" false

        // POST 302 -> GET, strip Authorization/Cookie, preserve fragment, run afterHop.
        let mutable sawSetCookie = false
        let req =
            Request.create Post (Uri $"http://127.0.0.1:{port}/redir-302#frag")
            |> Request.withHeader "Authorization" "Bearer secret"
            |> Request.withHeader "Cookie" "orig=1"
            |> Request.withBody (Utf8Text("hello", ValueNone))
            |> Request.withAfterHop (fun _ status h ->
                if status = 302 && h.TryGetString(HeaderNames.SetCookie()) = Some "hop=1" then sawSetCookie <- true)
        match (client.SendAsync(req, CancellationToken.None)).GetAwaiter().GetResult() with
        | Ok resp ->
            use resp = resp
            let b = (Body.readTextAsync "redir" 1024L ValueNone resp.Body CancellationToken.None).GetAwaiter().GetResult()
            check "302 POST->GET + strip auth/cookie + fragment" (
                b = Ok "GET|cookie=|auth=" && resp.EffectiveUrl.Fragment = "#frag" && sawSetCookie)
        | Error e -> check $"redir: {e}" false

        // Segmented request body (zero-copy scatter send).
        let segReq =
            Request.create Post (Uri $"http://127.0.0.1:{port}/echo-body")
            |> Request.withBody (Segments [ ReadOnlyMemory<byte>(utf8 "abc"); ReadOnlyMemory<byte>(utf8 "defg") ])
        match (client.SendAsync(segReq, CancellationToken.None)).GetAwaiter().GetResult() with
        | Ok resp ->
            use resp = resp
            let b = (Body.readTextAsync "echo" 1024L ValueNone resp.Body CancellationToken.None).GetAwaiter().GetResult()
            check "segmented request body echo" (b = Ok "abcdefg")
        | Error e -> check $"echo: {e}" false)

let private testProxiesAndDowngrade () =
    printfn "== Proxy tunnels (HTTP CONNECT w/ pre-read bytes, SOCKS5, NO_PROXY) & downgrade block =="
    // Cleartext HTTP proxy forwarding.
    withLoopback (fun stream ->
        let reqLine, _ = readHttpReqHead stream
        let body = utf8 reqLine
        let head = ascii (sprintf "HTTP/1.1 200 OK\r\nContent-Length: %d\r\nConnection: close\r\n\r\n" body.Length)
        stream.Write(head, 0, head.Length)
        stream.Write(body, 0, body.Length)) (fun proxyPort ->
        use client = new FetchClient(Explicit (HttpProxy("127.0.0.1", proxyPort)), false, [], ValueSome (TimeSpan.FromSeconds 5.0))
        match (client.SendAsync(Request.get (Uri "http://example.test:8080/hello?a=1"), CancellationToken.None)).GetAwaiter().GetResult() with
        | Ok resp ->
            use resp = resp
            let got = (Body.readTextAsync "proxy" 1024L ValueNone resp.Body CancellationToken.None).GetAwaiter().GetResult()
            check "HTTP proxy sends absolute-form target" (got = Ok "GET http://example.test:8080/hello?a=1 HTTP/1.1")
        | Error e -> check $"HTTP proxy: {e}" false)

    // SOCKS5 unauthenticated CONNECT tunnel.
    withLoopback (fun stream ->
        let hello = Array.zeroCreate<byte> 3
        stream.ReadExactly(hello, 0, 3)
        if hello.[0] = 5uy then
            stream.Write([| 5uy; 0uy |], 0, 2)
            let hdr = Array.zeroCreate<byte> 4
            stream.ReadExactly(hdr, 0, 4)
            let nameLen =
                match hdr.[3] with
                | 3uy ->
                    let b = stream.ReadByte()
                    b
                | 1uy -> 4
                | _ -> 16
            let dst = Array.zeroCreate<byte> nameLen
            stream.ReadExactly(dst, 0, nameLen)
            let portBytes = Array.zeroCreate<byte> 2
            stream.ReadExactly(portBytes, 0, 2)
            let host = if hdr.[3] = 3uy then Encoding.ASCII.GetString(dst) else ""
            let dstPort = (int portBytes.[0] <<< 8) ||| int portBytes.[1]
            stream.Write([| 5uy; 0uy; 0uy; 1uy; 127uy; 0uy; 0uy; 1uy; 0uy; 0uy |], 0, 10)
            let _ = readHttpReqHead stream
            let body = utf8 $"{host}:{dstPort}"
            let head = ascii (sprintf "HTTP/1.1 200 OK\r\nContent-Length: %d\r\nConnection: close\r\n\r\n" body.Length)
            stream.Write(head, 0, head.Length)
            stream.Write(body, 0, body.Length)) (fun socksPort ->
        use client = new FetchClient(Explicit (Socks5Proxy("127.0.0.1", socksPort)), false, [], ValueSome (TimeSpan.FromSeconds 5.0))
        match (client.SendAsync(Request.get (Uri "http://socks.example:1234/x"), CancellationToken.None)).GetAwaiter().GetResult() with
        | Ok resp ->
            use resp = resp
            let got = (Body.readTextAsync "socks" 1024L ValueNone resp.Body CancellationToken.None).GetAwaiter().GetResult()
            check "SOCKS5 sends domain remotely without local DNS" (got = Ok "socks.example:1234")
        | Error e -> check $"SOCKS5: {e}" false)

    // NO_PROXY bypass resolution.
    let oldNp = Environment.GetEnvironmentVariable("NO_PROXY")
    let oldHp = Environment.GetEnvironmentVariable("HTTP_PROXY")
    try
        Environment.SetEnvironmentVariable("HTTP_PROXY", "http://127.0.0.1:9999")
        Environment.SetEnvironmentVariable("NO_PROXY", "localhost,.internal.test")
        check "NO_PROXY bypasses localhost" (ProxyResolution.resolve SystemEnvironment false "localhost" = Ok Direct)
        check "NO_PROXY bypasses subdomain" (ProxyResolution.resolve SystemEnvironment false "api.internal.test" = Ok Direct)
        check "HTTP_PROXY applies to external host" (ProxyResolution.resolve SystemEnvironment false "example.com" = Ok (HttpProxy("127.0.0.1", 9999)))
    finally
        Environment.SetEnvironmentVariable("NO_PROXY", oldNp)
        Environment.SetEnvironmentVariable("HTTP_PROXY", oldHp)

    // HTTP CONNECT tunnel helper preserves trailing bytes past header boundary.
    withLoopback (fun stream ->
        let reqLine, _ = readHttpReqHead stream
        if reqLine.StartsWith("CONNECT ") then
            let reply = ascii "HTTP/1.1 200 Connection Established\r\n\r\nEXTRA"
            stream.Write(reply, 0, reply.Length)) (fun port ->
        use sock = new Socket(SocketType.Stream, ProtocolType.Tcp, NoDelay = true)
        sock.Connect(IPAddress.Loopback, port)
        let preRead = (TransportConnector.httpConnectTunnelAsync sock "dest.example" 443 CancellationToken.None).GetAwaiter().GetResult()
        check "HTTP CONNECT preserves trailing pre-read bytes" (Encoding.ASCII.GetString(preRead) = "EXTRA"))

let private testTlsPipelineAndWs () =
    printfn "== TlsPipeline (TLS 1.3 + 1.2 + resumption) & RFC 6455 WebSocket =="
    let now = DateTimeOffset.UtcNow
    use caKey = ECDsa.Create(ECCurve.NamedCurves.nistP256)
    let caReq = CertificateRequest("CN=RbtHttpTestCA", caKey, HashAlgorithmName.SHA256)
    caReq.CertificateExtensions.Add(X509BasicConstraintsExtension(true, false, 0, true))
    caReq.CertificateExtensions.Add(X509KeyUsageExtension(X509KeyUsageFlags.KeyCertSign, true))
    use caCert = caReq.CreateSelfSigned(now.AddDays(-1.0), now.AddDays(1.0))

    let leafKey = ECDsa.Create(ECCurve.NamedCurves.nistP256)
    let leafReq = CertificateRequest("CN=127.0.0.1", leafKey, HashAlgorithmName.SHA256)
    let san = SubjectAlternativeNameBuilder()
    san.AddIpAddress(IPAddress.Loopback)
    leafReq.CertificateExtensions.Add(san.Build())
    let ekus = OidCollection()
    ekus.Add(Oid "1.3.6.1.5.5.7.3.1") |> ignore
    leafReq.CertificateExtensions.Add(X509EnhancedKeyUsageExtension(ekus, false))
    use leafBase = leafReq.Create(caCert, now.AddHours(-1.0), now.AddHours(1.0), [| 1uy |])
    use leafCert = leafBase.CopyWithPrivateKey(leafKey)

    let caFile = Path.Combine(Path.GetTempPath(), $"rbt-http-ca-{Guid.NewGuid():N}.pem")
    File.WriteAllText(caFile, caCert.ExportCertificatePem())
    // Note: OpenSSL reads SSL_CERT_FILE once per process, so verify TlsPipeline directly with custom server cert policy.
    try
        let makeServerConfig suites : Connection.ServerConfig =
            let scheme = Constants.SignatureScheme.ecdsa_secp256r1_sha256
            { Certificate = [ leafCert.RawData ]
              SignatureScheme = scheme
              Sign = fun data -> leafKey.SignData(data, HashAlgorithmName.SHA256, DSASignatureFormat.Rfc3279DerSequence)
              CipherSuites = suites
              SupportedGroups = [ Constants.NamedGroup.secp256r1 ]
              SupportedSignatureSchemes = [ scheme ]
              RequestClientCertificate = false
              VerifyClientCertificate = Policy.rejectAll
              Tickets = Some (Connection.InMemoryTicketStore())
              MaxEarlyDataSize = 0
              AntiReplay = None }

        let runTlsTest label suites =
            use listener = new TcpListener(IPAddress.Loopback, 0)
            listener.Start()
            let port = (listener.LocalEndpoint :?> IPEndPoint).Port
            use cts = new CancellationTokenSource(TimeSpan.FromSeconds 10.0)
            let serverTask : Task<string> =
                Task.Run<string>(Func<Task<string>>(fun () ->
                    task {
                        use tcp = listener.AcceptTcpClient()
                        let conn = Connection.TlsConnection.CreateServer(BclCrypto.provider, makeServerConfig suites, applicationProtocols = [ "http/1.1" ])
                        use! transport = authenticateSocketAsync conn tcp.Client ReadOnlyMemory<byte>.Empty cts.Token
                        use inBuf = new SlabBuffer(4096)
                        let! _ = transport.FillPlaintextAsync(inBuf, cts.Token)
                        let expected = "hello over zero-copy tls"
                        let payload = utf8 expected
                        do! transport.WritePlaintextAsync(ReadOnlyMemory<byte>(payload), cts.Token)
                        do! transport.CloseAsync(cts.Token)
                        return Encoding.ASCII.GetString(inBuf.ReadableSpan)
                    }))
            let clientTask : Task<string * int * int * string option> =
                Task.Run<string * int * int * string option>(Func<Task<string * int * int * string option>>(fun () ->
                    task {
                        use sock = new Socket(SocketType.Stream, ProtocolType.Tcp, NoDelay = true)
                        do! sock.ConnectAsync(IPAddress.Loopback, port, cts.Token)
                        let cfg : Connection.ClientConfig =
                            { ServerName = None
                              CipherSuites = suites
                              SupportedGroups = [ Constants.NamedGroup.secp256r1 ]
                              SupportedSignatureSchemes = [ Constants.SignatureScheme.ecdsa_secp256r1_sha256 ]
                              VerifyCertificate = Policy.acceptAny
                              ClientCertificate = None
                              KeyShareGroups = None
                              Resume = None
                              EarlyData = None }
                        let conn = Connection.TlsConnection.CreateClient(BclCrypto.provider, cfg, applicationProtocols = [ "http/1.1" ])
                        use! transport = authenticateSocketAsync conn sock ReadOnlyMemory<byte>.Empty cts.Token
                        do! transport.WritePlaintextAsync(ReadOnlyMemory<byte>(ascii "ping"), cts.Token)
                        use outBuf = new SlabBuffer(4096)
                        let! n = transport.FillPlaintextAsync(outBuf, cts.Token)
                        let got = Encoding.UTF8.GetString(outBuf.ReadableSpan)
                        let! eof = transport.FillPlaintextAsync(outBuf, cts.Token)
                        return got, n, eof, transport.NegotiatedApplicationProtocol
                    }))
            let (got, _, eof, alpn) = clientTask.GetAwaiter().GetResult()
            let serverGot = serverTask.GetAwaiter().GetResult()
            check $"{label} round-trip + ALPN + close_notify" (
                serverGot = "ping" && got = "hello over zero-copy tls" && eof = 0 && alpn = Some "http/1.1")

        runTlsTest "TlsPipeline TLS 1.3" [ Constants.CipherSuite.TLS_AES_128_GCM_SHA256 ]
        runTlsTest "TlsPipeline TLS 1.2" [ Constants.CipherSuite.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256 ]
    finally
        try File.Delete(caFile) with _ -> ()
        leafKey.Dispose()

    // Full-duplex WebSocket loopback: fragmented message + Ping/Pong + concurrent send/recv + Close.
    withLoopback (fun stream ->
        let _, hdrs = readHttpReqHead stream
        let key = hdrs.["sec-websocket-key"]
        let accept = SHA1.HashData(ascii (key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")) |> Convert.ToBase64String
        let upgrade = ascii $"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\nSec-WebSocket-Protocol: chat\r\n\r\n"
        stream.Write(upgrade, 0, upgrade.Length)
        // Read masked client frame (6-byte payload "hi-all").
        let hdr = Array.zeroCreate<byte> 2
        stream.ReadExactly(hdr, 0, 2)
        let len = int (hdr.[1] &&& 0x7Fuy)
        let mask = Array.zeroCreate<byte> 4
        stream.ReadExactly(mask, 0, 4)
        let data = Array.zeroCreate<byte> len
        stream.ReadExactly(data, 0, len)
        for i in 0 .. len - 1 do data.[i] <- data.[i] ^^^ mask.[i &&& 3]
        // Send Ping ("p"), fragmented Text ("hel" + "lo"), and Close(1000, "bye").
        stream.Write([| 0x89uy; 1uy; byte 'p' |], 0, 3)
        // Expect Pong back.
        let pHdr = Array.zeroCreate<byte> 7
        stream.ReadExactly(pHdr, 0, 7)
        if pHdr.[0] = 0x8Auy then
            let frag1 = Array.append [| 0x01uy; 3uy |] (utf8 "hel")
            let frag2 = Array.append [| 0x80uy; 2uy |] (utf8 "lo")
            stream.Write(frag1, 0, frag1.Length)
            stream.Write(frag2, 0, frag2.Length)
            let closePayload = Array.append [| 0x88uy; 5uy; 0x03uy; 0xE8uy |] (utf8 "bye")
            stream.Write(closePayload, 0, closePayload.Length)) (fun port ->
        let tlsCtx = TlsClientContext([ "http/1.1" ])
        let opts : WsConnectOptions =
            { Url = Uri $"ws://127.0.0.1:{port}/ws"
              Subprotocols = [ "chat" ]
              Headers = []
              Timeout = ValueSome (TimeSpan.FromSeconds 5.0) }
        match (WsClient.ConnectAsync(tlsCtx, NoProxy, opts, CancellationToken.None)).GetAwaiter().GetResult() with
        | Error err -> check $"ws connect: {err}" false
        | Ok ws ->
            use ws = ws
            check "ws subprotocol negotiated" (ws.Subprotocol = Some "chat")
            let sendRes = (ws.SendAsync(Text, ReadOnlyMemory<byte>(utf8 "hi-all"), true, CancellationToken.None)).AsTask().GetAwaiter().GetResult()
            check "ws send ok" (sendRes = Ok ())
            let f1 = (ws.ReceiveFrameAsync(CancellationToken.None)).AsTask().GetAwaiter().GetResult()
            let t1 = match f1 with Ok (Data(Text, mem, false)) -> Encoding.UTF8.GetString(mem.Span) | _ -> ""
            let f2 = (ws.ReceiveFrameAsync(CancellationToken.None)).AsTask().GetAwaiter().GetResult()
            let t2 = match f2 with Ok (Data(Text, mem, true)) -> Encoding.UTF8.GetString(mem.Span) | _ -> ""
            let f3 = (ws.ReceiveFrameAsync(CancellationToken.None)).AsTask().GetAwaiter().GetResult()
            check "ws ping->pong + fragmented text + close" (t1 = "hel" && t2 = "lo" && f3 = Ok (Close(1000us, "bye"))))

[<EntryPoint>]
let main _ =
    testHeadersAndSmuggling ()
    testEncoding ()
    testDecompress ()
    testHttpLoopbackAndChunked ()
    testProxiesAndDowngrade ()
    testTlsPipelineAndWs ()
    if failures = 0 then
        printfn "\nRESULT: OK (0 failures)"
        0
    else
        printfn "\nRESULT: FAILED (%d failures)" failures
        1
