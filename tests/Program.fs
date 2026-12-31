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

    // 1-byte chunk streaming for br / gzip / zlib / raw deflate.
    let smallPayload = Encoding.UTF8.GetBytes("The quick brown fox jumps over the lazy dog. <html><head><title>HTTP/1.1 streaming dictionary test</title></head><body>content-type application/json transfer-encoding chunked</body></html>")
    for (enc, compressed) in [ "br", compressBrotli smallPayload; "gzip", compressGzip smallPayload; "deflate", compressZlib smallPayload; "deflate", compressRaw smallPayload ] do
        let oneByte = [ for b in compressed -> [| b |] ]
        use inner = new ArrayBodyReader(oneByte, ValueSome (int64 compressed.Length)) :> IBodyReader
        let encView = ByteView(ReadOnlyMemory<byte>(ascii enc))
        match Decompress.wrap (ValueSome encView) inner with
        | Error msg -> check ($"{enc} 1-byte wrap: {msg}") false
        | Ok reader ->
            use reader = reader
            let res = (Body.readBytesAsync "test" 1_000_000L reader CancellationToken.None).GetAwaiter().GetResult()
            check ($"{enc} 1-byte chunk streaming ({compressed.Length} -> {smallPayload.Length} bytes)") (res = Ok smallPayload)

    // Multi-member gzip (including empty middle member), whole and 1-byte chunks.
    let m1 = compressGzip (utf8 "member-one-")
    let mEmpty = compressGzip Array.empty<byte>
    let m2 = compressGzip (utf8 "member-two!")
    let multiGz = Array.concat [ m1; mEmpty; m2 ]
    let expectedMulti = utf8 "member-one-member-two!"
    for (label, chunks) in [ "whole", [ multiGz ]; "1-byte", [ for b in multiGz -> [| b |] ] ] do
        use inner = new ArrayBodyReader(chunks, ValueSome (int64 multiGz.Length)) :> IBodyReader
        match Decompress.wrap (ValueSome (ByteView(ReadOnlyMemory<byte>(ascii "gzip")))) inner with
        | Error msg -> check ($"multi-gzip {label}: {msg}") false
        | Ok reader ->
            use reader = reader
            let res = (Body.readBytesAsync "multi" 1_000_000L reader CancellationToken.None).GetAwaiter().GetResult()
            check ($"multi-member gzip ({label})") (res = Ok expectedMulti)

    // Multi-member gzip global output budget enforced across member boundaries.
    use multiBombInner = new ArrayBodyReader([ multiGz ], ValueSome (int64 multiGz.Length)) :> IBodyReader
    match Decompress.wrapWithLimit 15L (ValueSome (ByteView(ReadOnlyMemory<byte>(ascii "gzip")))) multiBombInner with
    | Error msg -> check ($"multi-gzip limit wrap: {msg}") false
    | Ok reader ->
        use reader = reader
        let res = (Body.readBytesAsync "multi-bomb" 1_000_000L reader CancellationToken.None).GetAwaiter().GetResult()
        check "multi-member gzip enforces global output budget" (match res with Error (ProtocolError _) -> true | _ -> false)

    // Decoder-level zip-bomb cap (wrapWithLimit).
    use decBombInner = new ArrayBodyReader([ bomb ], ValueSome (int64 bomb.Length)) :> IBodyReader
    match Decompress.wrapWithLimit 1024L (ValueSome (ByteView(ReadOnlyMemory<byte>(ascii "gzip")))) decBombInner with
    | Error msg -> check ($"dec-bomb wrap: {msg}") false
    | Ok reader ->
        use reader = reader
        let res = (Body.readBytesAsync "dec-bomb" 10_000_000L reader CancellationToken.None).GetAwaiter().GetResult()
        check "decoder-level zip-bomb cap rejects over-budget stream" (match res with Error (ProtocolError _) -> true | _ -> false)

    // Brotli static-dictionary-friendly English/HTML text.
    let dictText =
        utf8 "<!DOCTYPE html><html><head><meta charset=\"utf-8\"><title>The document</title></head><body><div>The information about the international community and government services is available on this website.</div><p>Please contact us for more information about the product description and terms of service.</p></body></html>"
    let dictBr = compressBrotli dictText
    use dictInner = new ArrayBodyReader([ for b in dictBr -> [| b |] ], ValueSome (int64 dictBr.Length)) :> IBodyReader
    match Decompress.wrap (ValueSome (ByteView(ReadOnlyMemory<byte>(ascii "br")))) dictInner with
    | Error msg -> check ($"br dict wrap: {msg}") false
    | Ok reader ->
        use reader = reader
        let res = (Body.readBytesAsync "br-dict" 1_000_000L reader CancellationToken.None).GetAwaiter().GetResult()
        check ($"br static-dictionary 1-byte stream ({dictBr.Length} -> {dictText.Length} bytes)") (res = Ok dictText)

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

type private InMemoryTransport(serverBytes: byte[], onWrite: byte[] -> unit) =
    let mutable offset = 0
    let mutable closed = false
    interface IByteTransport with
        member _.FillAsync(dest, _ct) =
            if closed || offset >= serverBytes.Length then
                ValueTask<int>(0)
            else
                let take = min 7 (serverBytes.Length - offset)
                let dst = dest.GetWritableSpan(take)
                ReadOnlySpan<byte>(serverBytes, offset, take).CopyTo(dst)
                (dest :> IBufferWriter<byte>).Advance(take)
                offset <- offset + take
                ValueTask<int>(take)
        member _.WriteAsync(data, _ct) =
            if not data.IsEmpty then onWrite (data.ToArray())
            ValueTask.CompletedTask
        member _.WriteSegmentsAsync(first, rest, _ct) =
            if not first.IsEmpty then onWrite (first.ToArray())
            for seg in rest do
                if not seg.IsEmpty then onWrite (seg.ToArray())
            ValueTask.CompletedTask
        member _.IsConnected = not closed
        member _.NegotiatedAlpn = None
        member _.CloseAsync(_ct) =
            closed <- true
            ValueTask.CompletedTask
        member _.Abort() = closed <- true
        member _.Dispose() = closed <- true

let private testNetCapabilityInterception () =
    printfn "== INetCapability interception (zero ambient socket) =="
    let resolvedHosts = ResizeArray<string>()
    let dialedEndpoints = ResizeArray<IPAddress * int>()
    let capturedRequest = new MemoryStream()
    let syntheticIp = IPAddress.Parse("192.0.2.42")
    let fakeResp = ascii "HTTP/1.1 200 OK\r\nContent-Length: 14\r\nConnection: close\r\n\r\nfrom-in-memory"
    let cap =
        { new INetCapability with
            member _.ResolveHostAsync(host, _ct) =
                resolvedHosts.Add(host)
                if host = "nxdomain.invalid" then
                    ValueTask<IPAddress[]>(Task.FromException<IPAddress[]>(IOException("no such host")))
                else
                    ValueTask<IPAddress[]>([| syntheticIp |])
            member _.ConnectTcpAsync(addr, port, _ct) =
                dialedEndpoints.Add(addr, port)
                let t = new InMemoryTransport(fakeResp, fun bytes -> capturedRequest.Write(bytes, 0, bytes.Length))
                ValueTask<IByteTransport>(t) }

    use client = new FetchClient(NoProxy, false, [], ValueSome (TimeSpan.FromSeconds 5.0), netCapability = cap)
    match (client.SendAsync(Request.get (Uri "http://sandbox.example:8088/cap-test"), CancellationToken.None)).GetAwaiter().GetResult() with
    | Ok resp ->
        use resp = resp
        let body = (Body.readTextAsync "cap" 1024L ValueNone resp.Body CancellationToken.None).GetAwaiter().GetResult()
        let reqText = Encoding.ASCII.GetString(capturedRequest.ToArray())
        check "INetCapability intercepted DNS & TCP with zero socket" (
            body = Ok "from-in-memory"
            && resolvedHosts.Contains("sandbox.example")
            && dialedEndpoints.Contains((syntheticIp, 8088))
            && reqText.StartsWith("GET /cap-test HTTP/1.1\r\n"))
    | Error e -> check $"INetCapability GET: {e}" false

    match (client.SendAsync(Request.get (Uri "http://nxdomain.invalid/x"), CancellationToken.None)).GetAwaiter().GetResult() with
    | Error (DnsFailure("nxdomain.invalid", _)) -> check "INetCapability DNS failure maps to DnsFailure" true
    | other -> check $"INetCapability DNS failure expected DnsFailure, got {other}" false

    // WebSocket over custom in-memory INetCapability.
    let mutable wsKey = ""
    let wsSent = new MemoryStream()
    let wsAcceptFor (k: string) = SHA1.HashData(ascii (k + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")) |> Convert.ToBase64String
    let mutable wsRespBuf : byte[] = Array.empty
    let mutable wsRespPos = 0
    let wsCap =
        { new INetCapability with
            member _.ResolveHostAsync(_host, _ct) = ValueTask<IPAddress[]>([| syntheticIp |])
            member _.ConnectTcpAsync(_addr, _port, _ct) =
                let t =
                    { new IByteTransport with
                        member _.FillAsync(dest, _ct) =
                            if wsRespBuf.Length = 0 && wsSent.Length > 0 then
                                let reqStr = Encoding.ASCII.GetString(wsSent.ToArray())
                                for line in reqStr.Split("\r\n") do
                                    if line.StartsWith("sec-websocket-key:", StringComparison.OrdinalIgnoreCase) then
                                        wsKey <- line.Substring(line.IndexOf(':') + 1).Trim()
                                let accept = wsAcceptFor wsKey
                                let upgrade = ascii $"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n\r\n"
                                use frameBuf = new SlabBuffer(64)
                                WebSocketCore.encodeFrame 0x01uy true ReadOnlySpan<byte>.Empty (ReadOnlySpan<byte>(utf8 "mem-ws")) frameBuf
                                wsRespBuf <- Array.append upgrade (frameBuf.ReadableSpan.ToArray())
                            if wsRespPos >= wsRespBuf.Length then ValueTask<int>(0)
                            else
                                let take = min 9 (wsRespBuf.Length - wsRespPos)
                                let dst = dest.GetWritableSpan(take)
                                ReadOnlySpan<byte>(wsRespBuf, wsRespPos, take).CopyTo(dst)
                                (dest :> IBufferWriter<byte>).Advance(take)
                                wsRespPos <- wsRespPos + take
                                ValueTask<int>(take)
                        member _.WriteAsync(data, _ct) =
                            let arr = data.ToArray()
                            wsSent.Write(arr, 0, arr.Length)
                            ValueTask.CompletedTask
                        member _.WriteSegmentsAsync(first, rest, _ct) =
                            if not first.IsEmpty then
                                let a = first.ToArray()
                                wsSent.Write(a, 0, a.Length)
                            for s in rest do
                                if not s.IsEmpty then
                                    let a = s.ToArray()
                                    wsSent.Write(a, 0, a.Length)
                            ValueTask.CompletedTask
                        member _.IsConnected = true
                        member _.NegotiatedAlpn = None
                        member _.CloseAsync(_ct) = ValueTask.CompletedTask
                        member _.Abort() = ()
                        member _.Dispose() = () }
                ValueTask<IByteTransport>(t) }

    let wsOpts : WsConnectOptions =
        { Url = Uri "ws://virtual.local:9001/sock"
          Subprotocols = []
          Headers = []
          Timeout = ValueSome (TimeSpan.FromSeconds 5.0) }
    match (WsClient.ConnectAsync(TlsClientContext([ "http/1.1" ]), NoProxy, wsOpts, wsCap, CancellationToken.None)).GetAwaiter().GetResult() with
    | Ok ws ->
        use ws = ws
        match (ws.ReceiveFrameAsync(CancellationToken.None)).AsTask().GetAwaiter().GetResult() with
        | Ok (Data(Text, mem, true)) -> check "WsClient over in-memory INetCapability" (Encoding.UTF8.GetString(mem.Span) = "mem-ws")
        | other -> check $"WsClient in-memory frame: {other}" false
    | Error err -> check $"WsClient in-memory connect: {err}" false

let private testSansIoCores () =
    printfn "== Sans-I/O Http1Core & WebSocketCore round-trips =="
    // Chunked encode -> 1-byte incremental decode via Http1Core.ChunkedDecoder.
    use chunkWire = new SlabBuffer(256)
    Http1Core.writeChunkFrame (ReadOnlySpan<byte>(utf8 "hello ")) chunkWire
    Http1Core.writeChunkFrame (ReadOnlySpan<byte>(utf8 "sans-io!")) chunkWire
    Http1Core.writeFinalChunk chunkWire
    let wireBytes = chunkWire.ReadableSpan.ToArray()
    let dec = ChunkedDecoder()
    use feed = new SlabBuffer(256)
    let decoded = new MemoryStream()
    let mutable stepErr : string option = None
    let mutable finished = false
    let mutable idx = 0
    while not finished && stepErr.IsNone do
        if idx < wireBytes.Length then
            feed.WriteByte(wireBytes.[idx])
            idx <- idx + 1
        match dec.Step(feed.ReadableSpan) with
        | ChunkData(off, len, consumed) ->
            decoded.Write(feed.ReadableSpan.Slice(off, len))
            feed.Consume(consumed)
        | NeedMoreBytes consumed ->
            if consumed > 0 then feed.Consume(consumed)
            if idx >= wireBytes.Length then stepErr <- Some "unexpected EOF"
        | EndOfBody consumed ->
            if consumed > 0 then feed.Consume(consumed)
            finished <- true
        | ChunkError msg ->
            stepErr <- Some msg
    check "Http1Core chunked 1-byte round-trip" (stepErr.IsNone && Encoding.UTF8.GetString(decoded.ToArray()) = "hello sans-io!")

    // Http1Core request serialization & redirect helpers.
    use reqBuf = new SlabBuffer(512)
    let hdrs = ResizeArray<string * string>([ "X-Custom", "1" ])
    match Http1Core.serializeRequestHead Post "/submit" "example.com" hdrs (Utf8Text("hi", ValueNone)) true reqBuf with
    | Ok [] ->
        let s = Encoding.ASCII.GetString(reqBuf.ReadableSpan)
        check "Http1Core serializeRequestHead POST UTF-8" (
            s.StartsWith("POST /submit HTTP/1.1\r\n")
            && s.Contains("content-length: 2\r\n")
            && s.Contains("accept-encoding: gzip, deflate, br\r\n")
            && s.EndsWith("\r\n\r\nhi"))
    | other -> check $"Http1Core serializeRequestHead: {other}" false

    // HTTPS -> HTTP downgrade blocked by Http1Core.tryRedirectTarget.
    use redirBuf = new SlabBuffer(256)
    redirBuf.WriteBytes(ReadOnlySpan<byte>(ascii "HTTP/1.1 302 Found\r\nLocation: http://insecure.example/x\r\n\r\n"))
    match HttpParser.tryParseResponseHead redirBuf 4096 64 with
    | Complete(st, _, _, h, _) ->
        use h = h
        check "Http1Core blocks HTTPS->HTTP downgrade" (Http1Core.tryRedirectTarget (Uri "https://secure.example/a") st h false = None)
        check "Http1Core allows downgrade when opted in" (Http1Core.tryRedirectTarget (Uri "https://secure.example/a") st h true = Some (Uri "http://insecure.example/x"))
    | _ -> check "parse redirect fixture" false

    // WebSocketCore encode/decode masked & unmasked frames (short + medium 126-len).
    let maskKey = [| 0x37uy; 0xFAuy; 0x21uy; 0x3Duy |]
    let medPayload = Array.init 300 (fun i -> byte (i &&& 0xFF))
    use wsBuf = new SlabBuffer(1024)
    WebSocketCore.encodeFrame 0x02uy true (ReadOnlySpan<byte>(maskKey)) (ReadOnlySpan<byte>(medPayload)) wsBuf
    match WebSocketCore.tryPeekFrameHeader wsBuf.ReadableSpan false with
    | HeaderOk hdr ->
        let unmasked = wsBuf.ReadableSpan.Slice(hdr.HeaderLength, int hdr.PayloadLength).ToArray()
        let keySlice = wsBuf.ReadableSpan.Slice(hdr.MaskKeyOffset, 4)
        WebSocketCore.maskInPlace (Span<byte>(unmasked)) keySlice
        check "WebSocketCore masked 300-byte frame round-trip" (
            hdr.Fin && hdr.Opcode = 0x02uy && hdr.Masked && hdr.PayloadLength = 300UL && unmasked = medPayload)
    | other -> check $"WebSocketCore peek masked: {other}" false
    check "WebSocketCore rejects masked frame when expectUnmasked=true" (
        match WebSocketCore.tryPeekFrameHeader wsBuf.ReadableSpan true with HeaderError _ -> true | _ -> false)

    // Close payload round-trip + validation.
    let closeWire = WebSocketCore.buildClosePayload 1000us "goodbye 🌍"
    check "WebSocketCore close payload round-trip" (WebSocketCore.parseClosePayload (ReadOnlySpan<byte>(closeWire)) = Ok (1000us, "goodbye 🌍"))
    check "WebSocketCore empty close -> 1005" (WebSocketCore.parseClosePayload ReadOnlySpan<byte>.Empty = Ok (1005us, ""))
    check "WebSocketCore rejects 1-byte close" (match WebSocketCore.parseClosePayload (ReadOnlySpan<byte>([| 0x03uy |])) with Error _ -> true | _ -> false)
    check "WebSocketCore rejects invalid UTF-8 close reason" (match WebSocketCore.parseClosePayload (ReadOnlySpan<byte>([| 0x03uy; 0xE8uy; 0xFFuy |])) with Error _ -> true | _ -> false)

    // Upgrade request/response validation.
    use upReq = new SlabBuffer(512)
    let protos = WebSocketCore.writeUpgradeRequest "/chat" "example.com" "dGhlIHNhbXBsZSBub25jZQ==" [ " chat "; "" ] [] upReq
    let expectedAccept = "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
    use upResp = new SlabBuffer(512)
    upResp.WriteBytes(ReadOnlySpan<byte>(ascii $"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {expectedAccept}\r\nSec-WebSocket-Protocol: chat\r\n\r\n"))
    match protos, HttpParser.tryParseResponseHead upResp 4096 64 with
    | Ok requested, Complete(st, reason, _, h, _) ->
        use h = h
        check "WebSocketCore upgrade request & response validation" (
            requested = [ "chat" ]
            && WebSocketCore.validateUpgradeResponse st reason h expectedAccept requested = Ok (Some "chat"))
    | _ -> check "WebSocketCore upgrade validation setup" false

let private testSyncClient () =
    printfn "== SyncClient (HTTP/1.1, redirects, chunked, streaming decompression, WebSocket) =="
    let fromUtf8 (b: byte[]) = Encoding.UTF8.GetString(b)
    let fromAscii (b: byte[]) = Encoding.ASCII.GetString(b)
    let containsCi (haystack: string) (needle: string) =
        haystack.IndexOf(needle, StringComparison.OrdinalIgnoreCase) >= 0
    let concatBytes (parts: byte[] list) : byte[] =
        use ms = new MemoryStream()
        for p in parts do ms.Write(p, 0, p.Length)
        ms.ToArray()
    let gzipCompress (data: byte[]) : byte[] =
        use ms = new MemoryStream()
        do
            use gz = new GZipStream(ms, CompressionLevel.Optimal, true)
            gz.Write(data, 0, data.Length)
        ms.ToArray()
    let zlibCompress (data: byte[]) : byte[] =
        use ms = new MemoryStream()
        do
            use zl = new ZLibStream(ms, CompressionLevel.Optimal, true)
            zl.Write(data, 0, data.Length)
        ms.ToArray()
    let rawDeflateCompress (data: byte[]) : byte[] =
        use ms = new MemoryStream()
        do
            use df = new DeflateStream(ms, CompressionLevel.Optimal, true)
            df.Write(data, 0, data.Length)
        ms.ToArray()
    let brotliCompress (data: byte[]) : byte[] =
        use ms = new MemoryStream()
        do
            use br = new BrotliStream(ms, CompressionLevel.Optimal, true)
            br.Write(data, 0, data.Length)
        ms.ToArray()
    let makeReq url : SyncClient.SyncRequest =
        { Method = "GET"
          Url = url
          Headers = []
          Body = None
          MaxResponseBytes = 1024 * 1024
          MaxRedirects = 5
          TimeoutMs = 5000 }
    let makeMockTransport (responseBytes: byte[]) (maxChunk: int) =
        let sent = new MemoryStream()
        let mutable off = 0
        let mutable closed = false
        let t : SyncClient.SyncTransport =
            { Send = fun buf sOff sLen ->
                  sent.Write(buf, sOff, sLen)
                  Ok sLen
              Recv = fun buf dOff dLen ->
                  if off >= responseBytes.Length then Ok 0
                  else
                      let n = min (min dLen maxChunk) (responseBytes.Length - off)
                      Array.Copy(responseBytes, off, buf, dOff, n)
                      off <- off + n
                      Ok n
              Close = fun () -> closed <- true }
        t, (fun () -> sent.ToArray()), (fun () -> closed)
    let makeOneShotConnector (responseBytes: byte[]) (maxChunk: int) =
        let mutable sentData = Array.empty<byte>
        let mutable seenTarget = ("", 0, false)
        let mutable wasClosed = false
        let conn : SyncClient.SyncConnector = fun host port useTls _ ->
            seenTarget <- (host, port, useTls)
            let t, getSent, isClosed = makeMockTransport responseBytes maxChunk
            Ok { t with Close = fun () ->
                     sentData <- getSent ()
                     t.Close ()
                     wasClosed <- isClosed () }
        conn, (fun () -> sentData), (fun () -> seenTarget), (fun () -> wasClosed)
    let makeScriptedConnector (handler: int -> string -> int -> bool -> string -> byte[]) =
        let requests = ResizeArray<string * int * bool * string>()
        let conn : SyncClient.SyncConnector = fun host port useTls _ ->
            let idx = requests.Count
            let sent = new MemoryStream()
            let mutable respOpt : byte[] option = None
            let mutable rOff = 0
            let ensureResp () =
                match respOpt with
                | Some r -> r
                | None ->
                    let reqStr = Encoding.UTF8.GetString(sent.ToArray())
                    requests.Add(host, port, useTls, reqStr)
                    let r = handler idx host port useTls reqStr
                    respOpt <- Some r
                    r
            Ok { Send = fun buf off len ->
                     sent.Write(buf, off, len)
                     Ok len
                 Recv = fun buf off len ->
                     let resp = ensureResp ()
                     if rOff >= resp.Length then Ok 0
                     else
                         let n = min len (resp.Length - rOff)
                         Array.Copy(resp, rOff, buf, off, n)
                         rOff <- rOff + n
                         Ok n
                 Close = fun () -> () }
        conn, requests
    let encodeServerWsFrame (opcode: byte) (fin: bool) (payload: byte[]) : byte[] =
        use ms = new MemoryStream()
        ms.WriteByte((if fin then 0x80uy else 0x00uy) ||| (opcode &&& 0x0Fuy))
        let len = payload.Length
        if len < 126 then
            ms.WriteByte(byte len)
        elif len <= 65535 then
            ms.WriteByte(126uy)
            ms.WriteByte(byte (len >>> 8))
            ms.WriteByte(byte len)
        else
            ms.WriteByte(127uy)
            let u = uint64 len
            for k = 0 to 7 do ms.WriteByte(byte (u >>> (8 * (7 - k))))
        if len > 0 then ms.Write(payload, 0, len)
        ms.ToArray()
    let decodeClientWsFrame (wire: byte[]) : byte * bool * byte[] =
        let fin = (wire.[0] &&& 0x80uy) <> 0uy
        let op = wire.[0] &&& 0x0Fuy
        let masked = (wire.[1] &&& 0x80uy) <> 0uy
        if not masked then failwith "Client WebSocket frame MUST be masked"
        let len7 = int (wire.[1] &&& 0x7Fuy)
        let plen, maskOff =
            if len7 < 126 then len7, 2
            elif len7 = 126 then ((int wire.[2] <<< 8) ||| int wire.[3]), 4
            else
                let mutable u = 0UL
                for k = 0 to 7 do u <- (u <<< 8) ||| uint64 wire.[2 + k]
                int u, 10
        let payOff = maskOff + 4
        let out = Array.zeroCreate<byte> plen
        for i = 0 to plen - 1 do
            out.[i] <- wire.[payOff + i] ^^^ wire.[maskOff + (i &&& 3)]
        op, fin, out
    let computeRfc6455Accept (key: string) : string =
        let raw = ascii (key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")
        Convert.ToBase64String(SHA1.HashData(raw))

    // 1. Plain HTTP/1.1 GET + Content-Length
    let rawResp = ascii "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 13\r\n\r\nHello, RBTOS!"
    let conn1, getSent1, getTarget1, isClosed1 = makeOneShotConnector rawResp 5
    match SyncClient.fetchWith conn1 (makeReq "http://example.com/hello?a=1#frag") with
    | Error e -> check ("SyncClient plain GET: " + e) false
    | Ok r ->
        check "SyncClient plain GET status" (r.Status = 200)
        check "SyncClient plain GET reason" (r.Reason = "OK")
        check "SyncClient plain GET body" (fromUtf8 r.Body = "Hello, RBTOS!")
        check "SyncClient plain GET final url strips fragment" (r.FinalUrl = "http://example.com/hello?a=1")
        check "SyncClient plain GET target" (getTarget1 () = ("example.com", 80, false))
        check "SyncClient plain GET closes transport" (isClosed1 ())
        let sent = fromAscii (getSent1 ())
        check "SyncClient request line has path+query without fragment" (sent.StartsWith("GET /hello?a=1 HTTP/1.1\r\n"))
        check "SyncClient request has Host" (containsCi sent "\r\nHost: example.com\r\n")
        check "SyncClient request has Accept-Encoding" (containsCi sent "\r\nAccept-Encoding: gzip, deflate, br\r\n")
        check "SyncClient request has Connection: close" (containsCi sent "\r\nConnection: close\r\n")

    // 2. HTTPS scheme + custom port + IPv4 literal
    let rawResp2 = ascii "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"
    let conn2, _, getTarget2, _ = makeOneShotConnector rawResp2 64
    match SyncClient.fetchWith conn2 (makeReq "https://127.0.0.1:8443/api") with
    | Error e -> check ("SyncClient https GET: " + e) false
    | Ok r ->
        check "SyncClient https target" (getTarget2 () = ("127.0.0.1", 8443, true))
        check "SyncClient https body" (fromUtf8 r.Body = "ok")

    // 3. Transfer-Encoding: chunked (byte-by-byte)
    let rawResp3 =
        ascii "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5;ext=1\r\nHello\r\n7\r\n World!\r\n0\r\nX-Trailer: yes\r\n\r\n"
    let conn3, _, _, _ = makeOneShotConnector rawResp3 1
    match SyncClient.fetchWith conn3 (makeReq "http://example.com/chunked") with
    | Error e -> check ("SyncClient chunked GET: " + e) false
    | Ok r -> check "SyncClient chunked body" (fromUtf8 r.Body = "Hello World!")

    // 4. Close-delimited body
    let rawResp4 = ascii "HTTP/1.0 200 OK\r\nContent-Type: text/plain\r\n\r\nclose-delimited-payload"
    let conn4, _, _, _ = makeOneShotConnector rawResp4 7
    match SyncClient.fetchWith conn4 (makeReq "http://example.com/close") with
    | Error e -> check ("SyncClient close-delimited GET: " + e) false
    | Ok r -> check "SyncClient close-delimited body" (fromUtf8 r.Body = "close-delimited-payload")

    // 5. Streaming decompression: gzip, deflate (zlib & raw), br
    let payload = utf8 (String.replicate 200 "The quick brown fox jumps over the lazy dog. ")
    let testEnc enc (compressed: byte[]) =
        let hdr = ascii (sprintf "HTTP/1.1 200 OK\r\nContent-Encoding: %s\r\nContent-Length: %d\r\n\r\n" enc compressed.Length)
        let conn, _, _, _ = makeOneShotConnector (concatBytes [ hdr; compressed ]) 13
        match SyncClient.fetchWith conn (makeReq ("http://example.com/" + enc)) with
        | Error e -> check ("SyncClient " + enc + " decompress: " + e) false
        | Ok r -> check ("SyncClient " + enc + " decompress exact") (r.Body = payload)
    testEnc "gzip" (gzipCompress payload)
    testEnc "deflate" (zlibCompress payload)
    let rawDf = rawDeflateCompress payload
    let hdrRaw = ascii (sprintf "HTTP/1.1 200 OK\r\nContent-Encoding: deflate\r\nContent-Length: %d\r\n\r\n" rawDf.Length)
    let connRaw, _, _, _ = makeOneShotConnector (concatBytes [ hdrRaw; rawDf ]) 17
    match SyncClient.fetchWith connRaw (makeReq "http://example.com/raw-deflate") with
    | Error e -> check ("SyncClient raw deflate fallback: " + e) false
    | Ok r -> check "SyncClient raw deflate fallback exact" (r.Body = payload)
    testEnc "br" (brotliCompress payload)

    // 6. Decompression bomb protection (MaxResponseBytes)
    let big = Array.create (200 * 1024) (byte 'A')
    let testBomb enc (compressed: byte[]) =
        let hdr = ascii (sprintf "HTTP/1.1 200 OK\r\nContent-Encoding: %s\r\nContent-Length: %d\r\n\r\n" enc compressed.Length)
        let conn, _, _, _ = makeOneShotConnector (concatBytes [ hdr; compressed ]) 64
        let req = { makeReq "http://example.com/bomb" with MaxResponseBytes = 4096 }
        match SyncClient.fetchWith conn req with
        | Ok _ -> check ("SyncClient " + enc + " bomb rejected") false
        | Error _ -> check ("SyncClient " + enc + " bomb rejected") true
    testBomb "gzip" (gzipCompress big)
    testBomb "deflate" (zlibCompress big)
    testBomb "br" (brotliCompress big)

    let hdrBig = ascii "HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\n"
    let connBig, _, _, _ = makeOneShotConnector (concatBytes [ hdrBig; Array.create 100 0x42uy ]) 64
    match SyncClient.fetchWith connBig { makeReq "http://example.com/big" with MaxResponseBytes = 50 } with
    | Ok _ -> check "SyncClient uncompressed max bytes rejected" false
    | Error _ -> check "SyncClient uncompressed max bytes rejected" true

    // 7. Strict URL parsing & rejection
    let dummyConn : SyncClient.SyncConnector = fun _ _ _ _ -> Error "should not connect"
    for bad in [ "file:///etc/passwd"; "javascript:alert(1)"; "ftp://example.com/"; "http://user:pass@example.com/"; "http://example.com:99999/"; "http://example.com/\r\nbad" ] do
        match SyncClient.fetchWith dummyConn (makeReq bad) with
        | Ok _ -> check ("SyncClient reject bad URL: " + bad) false
        | Error _ -> check ("SyncClient reject bad URL: " + bad) true

    // 8. Redirects (301/302/303/307/308, relative, POST->GET, header strip, loop cap)
    let conn303, reqs303 = makeScriptedConnector (fun idx _ _ _ _ ->
        match idx with
        | 0 -> ascii "HTTP/1.1 303 See Other\r\nLocation: ../done?ok=1#sec\r\nContent-Length: 0\r\n\r\n"
        | _ -> ascii "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\ndone")
    let postReq =
        { makeReq "http://example.com/a/b/submit" with
            Method = "POST"
            Headers = [ ("Authorization", "Bearer tok"); ("Cookie", "sid=1"); ("Content-Type", "text/plain") ]
            Body = Some (ascii "payload") }
    match SyncClient.fetchWith conn303 postReq with
    | Error e -> check ("SyncClient 303 redirect: " + e) false
    | Ok r ->
        check "SyncClient 303 final status" (r.Status = 200)
        check "SyncClient 303 final url" (r.FinalUrl = "http://example.com/a/done?ok=1")
        let (_, _, _, r1) = reqs303.[1]
        check "SyncClient 303 rewrites POST->GET" (r1.StartsWith("GET /a/done?ok=1 HTTP/1.1\r\n"))
        check "SyncClient 303 strips Content-Type" (not (containsCi r1 "Content-Type"))
        check "SyncClient 303 strips Content-Length" (not (containsCi r1 "Content-Length"))
        check "SyncClient 303 same-origin keeps Authorization" (containsCi r1 "Authorization: Bearer tok")
        check "SyncClient 303 same-origin keeps Cookie" (containsCi r1 "Cookie: sid=1")

    for code in [ 301; 302 ] do
        let conn, reqs = makeScriptedConnector (fun idx _ _ _ _ ->
            match idx with
            | 0 -> ascii (sprintf "HTTP/1.1 %d Redirect\r\nLocation: https://other.test/final\r\nContent-Length: 0\r\n\r\n" code)
            | _ -> ascii "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
        let req =
            { makeReq "http://example.com/start" with
                Method = "POST"
                Headers = [ ("Authorization", "Bearer secret"); ("Cookie", "c=1") ]
                Body = Some (ascii "abc") }
        match SyncClient.fetchWith conn req with
        | Error e -> check (sprintf "SyncClient %d cross-origin redirect: %s" code e) false
        | Ok r ->
            check (sprintf "SyncClient %d final url" code) (r.FinalUrl = "https://other.test/final")
            let (h, p, tls, r1) = reqs.[1]
            check (sprintf "SyncClient %d switched to tls" code) ((h, p, tls) = ("other.test", 443, true))
            check (sprintf "SyncClient %d rewrites POST->GET" code) (r1.StartsWith("GET /final HTTP/1.1\r\n"))
            check (sprintf "SyncClient %d strips Authorization" code) (not (containsCi r1 "Authorization"))
            check (sprintf "SyncClient %d strips Cookie" code) (not (containsCi r1 "Cookie"))

    for code in [ 307; 308 ] do
        let conn, reqs = makeScriptedConnector (fun idx _ _ _ _ ->
            match idx with
            | 0 -> ascii (sprintf "HTTP/1.1 %d Preserve\r\nLocation: /target\r\nContent-Length: 0\r\n\r\n" code)
            | _ -> ascii "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
        let req = { makeReq "http://example.com/src" with Method = "POST"; Body = Some (ascii "keepme") }
        match SyncClient.fetchWith conn req with
        | Error e -> check (sprintf "SyncClient %d redirect: %s" code e) false
        | Ok _ ->
            let (_, _, _, r1) = reqs.[1]
            check (sprintf "SyncClient %d preserves POST" code) (r1.StartsWith("POST /target HTTP/1.1\r\n"))
            check (sprintf "SyncClient %d preserves body" code) (r1.EndsWith("\r\n\r\nkeepme"))

    let connLoop, _ = makeScriptedConnector (fun _ _ _ _ _ ->
        ascii "HTTP/1.1 302 Found\r\nLocation: /loop\r\nContent-Length: 0\r\n\r\n")
    match SyncClient.fetchWith connLoop { makeReq "http://example.com/loop" with MaxRedirects = 3 } with
    | Ok _ -> check "SyncClient redirect loop rejected" false
    | Error _ -> check "SyncClient redirect loop rejected" true

    let connFile, _ = makeScriptedConnector (fun _ _ _ _ _ ->
        ascii "HTTP/1.1 302 Found\r\nLocation: file:///etc/passwd\r\nContent-Length: 0\r\n\r\n")
    match SyncClient.fetchWith connFile (makeReq "http://example.com/evil") with
    | Ok _ -> check "SyncClient redirect to file:// rejected" false
    | Error _ -> check "SyncClient redirect to file:// rejected" true

    // 9. HTTP smuggling / malformed header rejection
    let badCases =
        [ "bare LF", "HTTP/1.1 200 OK\nContent-Length: 0\r\n\r\n"
          "TE + CL", "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\n0\r\n\r\n"
          "conflicting CL", "HTTP/1.1 200 OK\r\nContent-Length: 5\r\nContent-Length: 6\r\n\r\nhello"
          "obs-fold", "HTTP/1.1 200 OK\r\nX-A: 1\r\n continued\r\nContent-Length: 0\r\n\r\n" ]
    for name, raw in badCases do
        let conn, _, _, _ = makeOneShotConnector (ascii raw) 64
        match SyncClient.fetchWith conn (makeReq "http://example.com/") with
        | Ok _ -> check ("SyncClient reject " + name) false
        | Error _ -> check ("SyncClient reject " + name) true

    // 10. WebSocket handshake + frames (text/binary/frag/16-bit/ping/pong/close)
    let rfcNonce = Convert.FromBase64String("dGhlIHNhbXBsZSBub25jZQ==")
    let rfcAccept = "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
    let sentFrames = ResizeArray<byte[]>()
    let bigBin = Array.init 300 (fun i -> byte (i &&& 0xFF))
    let serverTail =
        concatBytes
            [ encodeServerWsFrame 0x1uy true (utf8 "hi 🌍")
              encodeServerWsFrame 0x1uy false (utf8 "hel")
              encodeServerWsFrame 0x0uy true (utf8 "lo")
              encodeServerWsFrame 0x2uy true bigBin
              encodeServerWsFrame 0x9uy true (ascii "p1")
              encodeServerWsFrame 0xAuy true (ascii "p2")
              encodeServerWsFrame 0x8uy true (concatBytes [ [| 0x03uy; 0xE8uy |]; utf8 "bye" ]) ]
    let serverResp =
        concatBytes
            [ ascii (sprintf "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: %s\r\nSec-WebSocket-Protocol: chat\r\n\r\n" rfcAccept)
              serverTail ]
    let mutable rOff = 0
    let mutable reqCaptured = ""
    let wsConn : SyncClient.SyncConnector = fun _ _ _ _ ->
        Ok { Send = fun buf off len ->
                 let copy = Array.zeroCreate<byte> len
                 Array.Copy(buf, off, copy, 0, len)
                 if reqCaptured = "" then reqCaptured <- fromAscii copy
                 else sentFrames.Add copy
                 Ok len
             Recv = fun buf off len ->
                 if rOff >= serverResp.Length then Ok 0
                 else
                     let n = min (min len 11) (serverResp.Length - rOff)
                     Array.Copy(serverResp, rOff, buf, off, n)
                     rOff <- rOff + n
                     Ok n
             Close = fun () -> () }
    let rng n = if n = 16 then rfcNonce else [| 0x11uy; 0x22uy; 0x33uy; 0x44uy |]
    match SyncClient.wsConnectWithRng wsConn rng "wss://example.com/ws" [] [ "chat"; "superchat" ] 5000 with
    | Error e -> check ("SyncClient ws connect: " + e) false
    | Ok ws ->
        check "SyncClient ws upgrade request has key" (containsCi reqCaptured "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n")
        check "SyncClient ws negotiated subprotocol" (ws.NegotiatedProtocol = Some "chat")
        check "SyncClient ws recv text+utf8" (SyncClient.wsRecv ws = Ok (SyncClient.WsText "hi 🌍"))
        check "SyncClient ws recv fragmented text" (SyncClient.wsRecv ws = Ok (SyncClient.WsText "hello"))
        match SyncClient.wsRecv ws with
        | Ok (SyncClient.WsBinary b) -> check "SyncClient ws recv 16-bit binary" (b = bigBin)
        | _ -> check "SyncClient ws recv 16-bit binary" false
        match SyncClient.wsRecv ws with
        | Ok (SyncClient.WsPing b) -> check "SyncClient ws recv ping" (b = ascii "p1")
        | _ -> check "SyncClient ws recv ping" false
        match SyncClient.wsRecv ws with
        | Ok (SyncClient.WsPong b) -> check "SyncClient ws recv pong" (b = ascii "p2")
        | _ -> check "SyncClient ws recv pong" false
        check "SyncClient ws send text" (SyncClient.wsSend ws (SyncClient.WsText "client") = Ok ())
        let (op, fin, pay) = decodeClientWsFrame sentFrames.[0]
        check "SyncClient ws client text masked frame" ((op, fin, pay) = (0x1uy, true, utf8 "client"))
        check "SyncClient ws send ping" (SyncClient.wsSend ws (SyncClient.WsPing (ascii "hey")) = Ok ())
        let (pop, pfin, ppay) = decodeClientWsFrame sentFrames.[1]
        check "SyncClient ws client ping masked frame" ((pop, pfin, ppay) = (0x9uy, true, ascii "hey"))
        check "SyncClient ws recv close" (SyncClient.wsRecv ws = Ok (SyncClient.WsClose(1000us, "bye")))
        check "SyncClient ws close ok" (SyncClient.wsClose ws 1000us "bye" = Ok ())

    let badAcceptResp =
        ascii "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: WRONG=\r\n\r\n"
    let badConn, _, _, _ = makeOneShotConnector badAcceptResp 64
    match SyncClient.wsConnectWithRng badConn rng "ws://example.com/ws" [] [] 5000 with
    | Ok _ -> check "SyncClient ws bad accept rejected" false
    | Error _ -> check "SyncClient ws bad accept rejected" true

    let validAccept = computeRfc6455Accept "dGhlIHNhbXBsZSBub25jZQ=="
    let maskedSrv = concatBytes [ ascii (sprintf "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: %s\r\n\r\n" validAccept); [| 0x81uy; 0x82uy; 1uy; 2uy; 3uy; 4uy; 0x41uy; 0x42uy |] ]
    let mConn, _, _, _ = makeOneShotConnector maskedSrv 64
    match SyncClient.wsConnectWithRng mConn rng "ws://example.com/ws" [] [] 5000 with
    | Error e -> check ("SyncClient ws masked connect: " + e) false
    | Ok ws ->
        match SyncClient.wsRecv ws with
        | Ok _ -> check "SyncClient ws server masked frame rejected" false
        | Error _ -> check "SyncClient ws server masked frame rejected" true

[<EntryPoint>]
let main _ =
    testHeadersAndSmuggling ()
    testEncoding ()
    testDecompress ()
    testNetCapabilityInterception ()
    testSansIoCores ()
    testSyncClient ()
    testHttpLoopbackAndChunked ()
    testProxiesAndDowngrade ()
    testTlsPipelineAndWs ()

    // R5 security hardening regressions
    let dummyReader () =
        { new IBodyReader with
            member _.DeclaredLength = ValueNone
            member _.ReadAsync(_) = ValueTask<ReadOnlyMemory<byte>>(ReadOnlyMemory<byte>.Empty)
            member _.Dispose() = () }
    // Duplicate and >3 chained Content-Encoding rejected
    check "Decompress rejects duplicate gzip, gzip"
        (Result.isError (Decompress.wrap (ValueSome (ByteView(ReadOnlyMemory<byte>(ascii "gzip, gzip")))) (dummyReader ())))
    check "Decompress rejects duplicate gzip, x-gzip"
        (Result.isError (Decompress.wrap (ValueSome (ByteView(ReadOnlyMemory<byte>(ascii "gzip, x-gzip")))) (dummyReader ())))
    check "Decompress rejects >3 encodings"
        (Result.isError (Decompress.wrap (ValueSome (ByteView(ReadOnlyMemory<byte>(ascii "gzip, deflate, br, gzip")))) (dummyReader ())))
    // Strict RFC 9110 tchar validation on method, header name, and request target
    use hb = new SlabBuffer(256)
    check "HeaderWriter rejects space in method" (Result.isError (HeaderWriter.writeRequestLine "GET /evil" "/" hb))
    check "HeaderWriter rejects colon in header name" (Result.isError (HeaderWriter.writeHeader "X-Bad:Name" "v" hb))
    check "HeaderWriter rejects space in header name" (Result.isError (HeaderWriter.writeHeader "X-Bad Name" "v" hb))
    check "HeaderWriter rejects space in target" (Result.isError (HeaderWriter.writeRequestLine "GET" "/a HTTP/1.1" hb))
    // SyncClient blocks HTTPS -> HTTP downgrade by default
    match SyncClient.parseUrl "https://example.com/start" with
    | Ok httpsUrl ->
        check "SyncClient resolveRedirectUrl rejects https->http downgrade"
            (Result.isError (SyncClient.resolveRedirectUrl httpsUrl "http://example.com/plain"))
    | Error _ -> check "parseUrl https" false
    // Tightened Transfer-Encoding & chunked trailer/size checks
    let checkRejectHead label (raw: string) =
        use sb = new SlabBuffer(256)
        sb.WriteBytes(ReadOnlySpan<byte>(ascii raw))
        match HttpParser.tryParseResponseHead sb 65536 64 with
        | Complete(status, _, minor, hdrs, _) ->
            use h = hdrs
            check label (Result.isError (Http1Core.validateAndClassify Get status minor h))
        | _ -> check label true
    checkRejectHead "reject HTTP/1.0 Transfer-Encoding" "HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
    checkRejectHead "reject multi-coding TE" "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n"
    checkRejectHead "reject duplicate TE" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, chunked\r\n\r\n"
    checkRejectHead "reject two TE headers" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n"
    let struct (badCs, _) = Http1Core.tryParseChunkSizeLine (ReadOnlySpan<byte>(ascii "5 garbage\r\n"))
    check "chunk-size rejects non-semicolon whitespace garbage" (badCs < 0)
    let struct (okCs, okSz) = Http1Core.tryParseChunkSizeLine (ReadOnlySpan<byte>(ascii "5 ;ext=1\r\n"))
    check "chunk-size accepts BWS before semicolon ext" (okCs > 0 && okSz = 5L)
    let dec = ChunkedDecoder()
    let manyTrailers = "0\r\n" + String.Concat(List.replicate 70 "X-T: 1\r\n") + "\r\n"
    match dec.Step(ReadOnlySpan<byte>(ascii manyTrailers)) with
    | ChunkError _ -> check "ChunkedDecoder rejects >64 trailer lines" true
    | _ -> check "ChunkedDecoder rejects >64 trailer lines" false
    // SlabBuffer guards against disposed and overflow
    let disposedSlab = new SlabBuffer(256)
    (disposedSlab :> IDisposable).Dispose()
    let threwDisposed =
        try disposedSlab.EnsureFree(16); false
        with :? ObjectDisposedException -> true | _ -> false
    check "SlabBuffer rejects EnsureFree after Dispose" threwDisposed
    use bigSlab = new SlabBuffer(256)
    let threwOverflow =
        try bigSlab.EnsureFree(0x40000001); false
        with :? InvalidOperationException -> true | _ -> false
    check "SlabBuffer rejects int32 overflow EnsureFree" threwOverflow

    if failures = 0 then
        printfn "\nRESULT: OK (0 failures)"
        0
    else
        printfn "\nRESULT: FAILED (%d failures)" failures
        1
