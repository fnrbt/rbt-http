namespace Rbt.Http

open System
open System.Buffers
open System.IO
open System.Text
open System.Threading
open System.Threading.Tasks
open Fsssl.TlsPipeline

type RedirectPolicy =
    | NoRedirects
    | Follow of maxHops: int * allowDowngrade: bool

/// Mutable per-hop request context passed to BeforeHop (cookies, referer, origin policy).
type RequestContext =
    { Uri: Uri
      Method: HttpMethod
      Headers: ResizeArray<string * string>
      Hop: int }

type FetchRequest =
    { Url: Uri
      Method: HttpMethod
      Headers: (string * string) list
      Body: RequestBody
      Timeout: TimeSpan voption
      Decompress: bool
      Redirects: RedirectPolicy
      BeforeHop: (RequestContext -> Result<unit, string>) voption
      AfterHop: (Uri -> int -> HeaderBlock -> unit) voption }

/// Owns the underlying connection lease (via Body.Dispose) and pooled HeaderBlock.
type FetchResponse internal (status: int, reason: ByteView, effectiveUrl: Uri, headers: HeaderBlock, body: IBodyReader, cancelScope: CancellationTokenSource) =
    let mutable disposed = 0

    member _.Status = status
    member _.Reason = reason
    member _.EffectiveUrl = effectiveUrl
    member _.Headers = headers
    member _.ContentType = headers.TryGetMediaType()
    member _.Body = body
    member _.IsSuccess = status >= 200 && status < 300

    interface IDisposable with
        member _.Dispose() =
            if Interlocked.Exchange(&disposed, 1) = 0 then
                try body.Dispose() with _ -> ()
                try (headers :> IDisposable).Dispose() with _ -> ()
                if not (isNull cancelScope) then
                    cancelScope.Dispose()

/// Isolated HTTP/1.1 client: owns one TLS 1.3 session-ticket cache and one
/// cleartext/TLS-segregated keep-alive connection pool.
type FetchClient(proxyConfig: ProxyConfig, defaultDecompress: bool, defaultHeaders: (string * string) list, defaultTimeout: TimeSpan voption,
                 ?beforeHop: (RequestContext -> Result<unit, string>), ?afterHop: (Uri -> int -> HeaderBlock -> unit)) =
    let tlsCtx = TlsClientContext([ "http/1.1" ])
    let pool = new ConnectionPool(tlsCtx, maxPerOrigin = 8, idleTimeoutMs = 60_000L)
    let mutable disposed = 0

    let isRedirectStatus (status: int) =
        match status with
        | 300 | 301 | 302 | 303 | 307 | 308 -> true
        | _ -> false

    let tryRedirectTarget (current: Uri) (status: int) (headers: HeaderBlock) (allowDowngrade: bool) : Uri option =
        if not (isRedirectStatus status) then None
        else
            match headers.TryGetString(HeaderNames.Location()) with
            | None | Some "" -> None
            | Some locStr ->
                let mutable locUri = Unchecked.defaultof<Uri>
                if not (Uri.TryCreate(locStr, UriKind.RelativeOrAbsolute, &locUri)) then None
                else
                    let mutable nextUri = Unchecked.defaultof<Uri>
                    if not (Uri.TryCreate(current, locUri, &nextUri)) then None
                    else
                        let curScheme = current.Scheme.ToLowerInvariant()
                        let nextScheme = nextUri.Scheme.ToLowerInvariant()
                        let schemeAllowed =
                            nextScheme = "https"
                            || (nextScheme = "http" && (curScheme = "http" || allowDowngrade))
                        if not schemeAllowed then None
                        elif current.Fragment <> "" && not (locStr.Contains('#')) then
                            Some (UriBuilder(nextUri, Fragment = current.Fragment).Uri)
                        else
                            Some nextUri

    let stripRedirectHeaders (headers: ResizeArray<string * string>) =
        let mutable i = headers.Count - 1
        while i >= 0 do
            let name = fst headers.[i]
            if name.Equals("Authorization", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Proxy-Authorization", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Cookie", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Host", StringComparison.OrdinalIgnoreCase) then
                headers.RemoveAt(i)
            i <- i - 1

    let stripBodyHeaders (headers: ResizeArray<string * string>) =
        let mutable i = headers.Count - 1
        while i >= 0 do
            let name = fst headers.[i]
            if name.Equals("Content-Type", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Content-Length", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Transfer-Encoding", StringComparison.OrdinalIgnoreCase) then
                headers.RemoveAt(i)
            i <- i - 1

    let hasHeader (headers: ResizeArray<string * string>) (name: string) =
        let mutable found = false
        for i in 0 .. headers.Count - 1 do
            if not found && (fst headers.[i]).Equals(name, StringComparison.OrdinalIgnoreCase) then
                found <- true
        found

    let serializeRequestHead (methodName: HttpMethod) (uri: Uri) (proxy: ProxyTarget) (headers: ResizeArray<string * string>)
                             (body: RequestBody) (wantDecompress: bool) (dest: SlabBuffer) : Result<ReadOnlyMemory<byte> list, string> =
        let target = Http1Framing.formatRequestTarget uri proxy
        let authority = Http1Framing.formatHostAuthority uri
        match HeaderWriter.writeRequestLine methodName.AsString target dest with
        | Error msg -> Error msg
        | Ok () ->
            let mutable err : string option = None
            if not (hasHeader headers "Host") then
                match HeaderWriter.writeHeaderLiteral (HeaderNames.Host()) authority dest with
                | Error msg -> err <- Some msg
                | Ok () -> ()
            if err.IsNone && wantDecompress && not (hasHeader headers "Accept-Encoding") then
                HeaderWriter.writeHeaderPairLiteral (HeaderNames.AcceptEncoding()) "gzip, deflate, br"B dest

            let mutable bodySegs : ReadOnlyMemory<byte> list = []
            let mutable bodyLen = 0L
            let mutable inlineUtf8Body : string option = None
            let mutable defaultCt : string voption = ValueNone
            match body with
            | Empty -> ()
            | Bytes mem ->
                bodyLen <- int64 mem.Length
                if not mem.IsEmpty then bodySegs <- [ mem ]
            | Segments segs ->
                for s in segs do bodyLen <- bodyLen + int64 s.Length
                bodySegs <- segs |> List.filter (fun s -> not s.IsEmpty)
            | Utf8Text(text, ctOpt) ->
                defaultCt <- match ctOpt with ValueSome s -> ValueSome s | ValueNone -> ValueSome "text/plain; charset=utf-8"
                if not (String.IsNullOrEmpty text) then
                    bodyLen <- int64 (TextEncoding.utf8ByteCount text)
                    inlineUtf8Body <- Some text

            let mutable i = 0
            while err.IsNone && i < headers.Count do
                let (k, v) = headers.[i]
                match HeaderWriter.writeHeader k v dest with
                | Error msg -> err <- Some msg
                | Ok () -> ()
                i <- i + 1

            if err.IsNone && (bodyLen > 0L || (match body with Empty -> false | _ -> true)) then
                if not (hasHeader headers "Content-Length") && not (hasHeader headers "Transfer-Encoding") then
                    match HeaderWriter.writeHeaderLiteral (HeaderNames.ContentLength()) (string bodyLen) dest with
                    | Error msg -> err <- Some msg
                    | Ok () -> ()
                match defaultCt with
                | ValueSome ct when not (hasHeader headers "Content-Type") ->
                    match HeaderWriter.writeHeaderLiteral (HeaderNames.ContentType()) ct dest with
                    | Error msg -> err <- Some msg
                    | Ok () -> ()
                | _ -> ()

            match err with
            | Some msg -> Error msg
            | None ->
                HeaderWriter.writeEndOfHeaders dest
                match inlineUtf8Body with
                | Some text -> TextEncoding.writeUtf8 (text.AsSpan()) dest |> ignore
                | None -> ()
                Ok bodySegs

    let sendSingleHopAsync (methodName: HttpMethod) (uri: Uri) (headers: ResizeArray<string * string>)
                           (body: RequestBody) (wantDecompress: bool) (ct: CancellationToken) =
        task {
            let scheme = uri.Scheme.ToLowerInvariant()
            let isTls = scheme = "https"
            if scheme <> "http" && scheme <> "https" then
                return Error (InvalidUrl $"Unsupported transport: {scheme}")
            else
                match ProxyResolution.resolve proxyConfig isTls uri.IdnHost with
                | Error msg -> return Error (ProxyFailure msg)
                | Ok proxy ->
                    let key = { IsTls = isTls; Host = uri.IdnHost; Port = uri.Port; Proxy = proxy }
                    use headBuf = new SlabBuffer(1024)
                    match serializeRequestHead methodName uri proxy headers body wantDecompress headBuf with
                    | Error msg -> return Error (ProtocolError msg)
                    | Ok bodySegs ->
                        let canRetryOnStale =
                            match body with Empty | Bytes _ | Segments _ | Utf8Text _ -> true
                        let mutable attempt = 0
                        let mutable outcome = ValueNone
                        while outcome.IsNone do
                            attempt <- attempt + 1
                            let struct (rentedOpt, wasReused) = pool.TryRent(key)
                            let mutable conn : HttpConnection = null
                            let mutable handedOff = false
                            try
                                match rentedOpt with
                                | Some c -> conn <- c
                                | None ->
                                    let! dialed = pool.DialAsync(key, ct).ConfigureAwait(false)
                                    conn <- dialed

                                do! conn.Transport.WriteSegmentsAsync(headBuf.ReadableMemory, bodySegs, ct).ConfigureAwait(false)

                                let mutable parsed = ValueNone
                                while parsed.IsNone do
                                    match HttpParser.tryParseResponseHead conn.ReadBuffer 65536 256 with
                                    | Complete(status, reason, versionMinor, respHeaders, _) ->
                                        if status >= 100 && status < 200 && status <> 101 then
                                            // Skip 1xx interim responses.
                                            (respHeaders :> IDisposable).Dispose()
                                        else
                                            parsed <- ValueSome (Ok (status, reason, versionMinor, respHeaders))
                                    | Malformed msg ->
                                        parsed <- ValueSome (Error (ProtocolError msg))
                                    | NeedMore ->
                                        let! n = conn.Transport.FillAsync(conn.ReadBuffer, ct).ConfigureAwait(false)
                                        if n <= 0 then
                                            raise (IOException("Connection closed before HTTP response headers"))

                                match parsed.Value with
                                | Error err ->
                                    pool.Return(conn, false)
                                    handedOff <- true
                                    outcome <- ValueSome (Error err)
                                | Ok (status, reason, versionMinor, respHeaders) ->
                                    match Http1Framing.validateAndClassify methodName status versionMinor respHeaders with
                                    | Error msg ->
                                        (respHeaders :> IDisposable).Dispose()
                                        pool.Return(conn, false)
                                        handedOff <- true
                                        outcome <- ValueSome (Error (ProtocolError msg))
                                    | Ok (kind, keepAlive) ->
                                        let release = fun reuse -> pool.Return(conn, reuse)
                                        let rawReader : IBodyReader =
                                            match kind with
                                            | FrameNoBody -> new EmptyBodyReader(release, ValueNone) :> IBodyReader
                                            | FrameEmpty -> new EmptyBodyReader(release, ValueSome 0L) :> IBodyReader
                                            | FrameContentLength len -> new ZeroCopyContentLengthReader(conn, len, keepAlive, release) :> IBodyReader
                                            | FrameChunked -> new ChunkedBodyReader(conn, keepAlive, release) :> IBodyReader
                                            | FrameCloseDelimited -> new CloseDelimitedBodyReader(conn, release) :> IBodyReader
                                        handedOff <- true
                                        outcome <- ValueSome (Ok (status, reason, respHeaders, rawReader))
                            with ex ->
                                if not handedOff then
                                    if not (isNull conn) then pool.Return(conn, false)
                                    else pool.ReleaseSlotOnly(key)
                                if wasReused && attempt = 1 && canRetryOnStale && not ct.IsCancellationRequested then
                                    // Pooled keep-alive connection was closed by peer before responding; retry once on a fresh socket.
                                    ()
                                else
                                    outcome <- ValueSome (Error (Http1Framing.mapTransportError uri ex))
                        return outcome.Value
        }

    member _.TlsContext = tlsCtx
    member _.ProxyConfig = proxyConfig

    member _.SendAsync(request: FetchRequest, ct: CancellationToken) : Task<Result<FetchResponse, FetchError>> =
        task {
            if Volatile.Read(&disposed) <> 0 then
                return Error (BlockedByPolicy "FetchClient has been disposed")
            elif isNull request.Url || not request.Url.IsAbsoluteUri then
                return Error (InvalidUrl "Request URL must be absolute")
            else
                let effTimeout = match request.Timeout with ValueSome t -> ValueSome t | ValueNone -> defaultTimeout
                let cancelScope =
                    match effTimeout with
                    | ValueSome t when t > TimeSpan.Zero ->
                        let cts = CancellationTokenSource.CreateLinkedTokenSource(ct)
                        cts.CancelAfter(t)
                        cts
                    | _ -> null
                let effCt = if isNull cancelScope then ct else cancelScope.Token
                let maxHops, allowDowngrade =
                    match request.Redirects with
                    | NoRedirects -> 0, false
                    | Follow(m, d) -> m, d

                let mutable curUri = request.Url
                let mutable curMethod = request.Method
                let mutable curBody = request.Body
                let headers = ResizeArray<string * string>()
                for (k, v) in request.Headers do headers.Add(k, v)
                for (k, v) in defaultHeaders do
                    if not (hasHeader headers k) then headers.Add(k, v)

                let mutable remainingHops = maxHops
                let mutable hop = 0
                let mutable finalResult = ValueNone

                try
                    while finalResult.IsNone do
                        effCt.ThrowIfCancellationRequested()
                        let ctx = { Uri = curUri; Method = curMethod; Headers = headers; Hop = hop }
                        let hookResult =
                            match beforeHop with
                            | Some f -> f ctx
                            | None -> Ok ()
                            |> Result.bind (fun () ->
                                match request.BeforeHop with
                                | ValueSome f -> f ctx
                                | ValueNone -> Ok ())
                        match hookResult with
                        | Error msg ->
                            finalResult <- ValueSome (Error (BlockedByPolicy msg))
                        | Ok () ->
                            let! hopRes = sendSingleHopAsync curMethod curUri headers curBody request.Decompress effCt
                            match hopRes with
                            | Error err -> finalResult <- ValueSome (Error err)
                            | Ok (status, reason, respHeaders, rawReader) ->
                                // Invoke afterHop immediately on parsed headers (before body read / maxBytes check).
                                match afterHop with Some f -> f curUri status respHeaders | None -> ()
                                match request.AfterHop with ValueSome f -> f curUri status respHeaders | ValueNone -> ()

                                match (if remainingHops > 0 then tryRedirectTarget curUri status respHeaders allowDowngrade else None) with
                                | Some nextUri ->
                                    rawReader.Dispose()
                                    (respHeaders :> IDisposable).Dispose()
                                    if (status = 303 && curMethod <> Head) || (status <= 302 && curMethod = Post) then
                                        curMethod <- Get
                                        curBody <- Empty
                                        stripBodyHeaders headers
                                    stripRedirectHeaders headers
                                    curUri <- nextUri
                                    remainingHops <- remainingHops - 1
                                    hop <- hop + 1
                                | None ->
                                    let wrapResult =
                                        if request.Decompress && status <> 204 && status <> 304 && curMethod <> Head then
                                            Decompress.wrap (respHeaders.TryGetFirst(HeaderNames.ContentEncoding())) rawReader
                                        else
                                            Ok rawReader
                                    match wrapResult with
                                    | Error msg ->
                                        (respHeaders :> IDisposable).Dispose()
                                        finalResult <- ValueSome (Error (ProtocolError msg))
                                    | Ok bodyReader ->
                                        finalResult <- ValueSome (Ok (new FetchResponse(status, reason, curUri, respHeaders, bodyReader, cancelScope)))
                with
                | :? OperationCanceledException ->
                    if not (isNull cancelScope) && cancelScope.IsCancellationRequested && not ct.IsCancellationRequested then
                        finalResult <- ValueSome (Error TimedOut)
                    else
                        finalResult <- ValueSome (Error Cancelled)
                | ex ->
                    finalResult <- ValueSome (Error (Http1Framing.mapTransportError curUri ex))

                match finalResult.Value with
                | Ok resp -> return Ok resp
                | Error err ->
                    if not (isNull cancelScope) then cancelScope.Dispose()
                    if err = Cancelled && not (isNull cancelScope) && cancelScope.IsCancellationRequested && not ct.IsCancellationRequested then
                        return Error TimedOut
                    else
                        return Error err
        }

    interface IDisposable with
        member _.Dispose() =
            if Interlocked.Exchange(&disposed, 1) = 0 then
                pool.Dispose()

/// Ergonomic pipeline builders for FetchRequest.
module Request =
    let create (httpMethod: HttpMethod) (url: Uri) : FetchRequest =
        { Url = url
          Method = httpMethod
          Headers = []
          Body = Empty
          Timeout = ValueNone
          Decompress = true
          Redirects = Follow(50, false)
          BeforeHop = ValueNone
          AfterHop = ValueNone }

    let get (url: Uri) = create Get url

    let withHeader (name: string) (value: string) (req: FetchRequest) =
        { req with Headers = req.Headers @ [ name, value ] }

    let withHeaders (headers: (string * string) list) (req: FetchRequest) =
        { req with Headers = req.Headers @ headers }

    let withBody (body: RequestBody) (req: FetchRequest) =
        { req with Body = body }

    let withTimeout (timeout: TimeSpan) (req: FetchRequest) =
        { req with Timeout = ValueSome timeout }

    let withRedirects (policy: RedirectPolicy) (req: FetchRequest) =
        { req with Redirects = policy }

    let withDecompress (enabled: bool) (req: FetchRequest) =
        { req with Decompress = enabled }

    let withBeforeHop (hook: RequestContext -> Result<unit, string>) (req: FetchRequest) =
        { req with BeforeHop = ValueSome hook }

    let withAfterHop (hook: Uri -> int -> HeaderBlock -> unit) (req: FetchRequest) =
        { req with AfterHop = ValueSome hook }

/// Zero-copy streaming body consumption combinators with strict byte bounds.
module Body =
    let private mapBodyEx (url: string) (ct: CancellationToken) (ex: exn) =
        match ex with
        | :? OperationCanceledException -> Cancelled
        | :? InvalidDataException as dex -> ProtocolError dex.Message
        | :? FetchException as fex -> fex.Error
        | other when ct.IsCancellationRequested -> Cancelled
        | other -> ProtocolError other.Message

    /// Stream response bytes directly to `onChunk` without buffering the whole body.
    /// Checks `DeclaredLength` before reading a single byte and enforces `maxBytes` on every chunk.
    let streamToAsync (url: string) (maxBytes: int64) (onChunk: ReadOnlyMemory<byte> -> ValueTask) (body: IBodyReader) (ct: CancellationToken) : Task<Result<int64, FetchError>> =
        task {
            match body.DeclaredLength with
            | ValueSome declared when declared > maxBytes ->
                return Error (ResponseTooLarge(url, maxBytes))
            | _ ->
                let mutable total = 0L
                let mutable error = ValueNone
                let mutable eof = false
                try
                    while not eof && error.IsNone do
                        ct.ThrowIfCancellationRequested()
                        let! chunk = body.ReadAsync(ct).ConfigureAwait(false)
                        if chunk.IsEmpty then
                            eof <- true
                        else
                            total <- total + int64 chunk.Length
                            if total > maxBytes then
                                error <- ValueSome (ResponseTooLarge(url, maxBytes))
                            else
                                do! (onChunk chunk).ConfigureAwait(false)
                with ex ->
                    error <- ValueSome (mapBodyEx url ct ex)
                match error with
                | ValueSome err -> return Error err
                | ValueNone -> return Ok total
        }

    /// Read response into owned ArraySegment<byte> chunks (ready for ImmutableBufferChain).
    let readSegmentsAsync (url: string) (maxBytes: int64) (body: IBodyReader) (ct: CancellationToken) : Task<Result<ArraySegment<byte> list, FetchError>> =
        task {
            let chunks = ResizeArray<ArraySegment<byte>>()
            let! res =
                streamToAsync url maxBytes (fun mem ->
                    if not mem.IsEmpty then
                        chunks.Add(ArraySegment<byte>(mem.ToArray()))
                    ValueTask.CompletedTask) body ct
            match res with
            | Error err -> return Error err
            | Ok _ -> return Ok (chunks |> Seq.toList)
        }

    /// Read response into a single byte[]. When DeclaredLength is known and fits
    /// within maxBytes, performs exactly one allocation and copies straight into it.
    let readBytesAsync (url: string) (maxBytes: int64) (body: IBodyReader) (ct: CancellationToken) : Task<Result<byte[], FetchError>> =
        task {
            match body.DeclaredLength with
            | ValueSome declared when declared > maxBytes ->
                return Error (ResponseTooLarge(url, maxBytes))
            | ValueSome declared when declared = 0L ->
                return Ok Array.empty<byte>
            | ValueSome declared when declared <= int64 (Array.MaxLength) ->
                let target = Array.zeroCreate<byte> (int declared)
                let mutable offset = 0
                let mutable error = ValueNone
                let mutable eof = false
                try
                    while not eof && error.IsNone do
                        ct.ThrowIfCancellationRequested()
                        let! chunk = body.ReadAsync(ct).ConfigureAwait(false)
                        if chunk.IsEmpty then
                            eof <- true
                        elif int64 offset + int64 chunk.Length > maxBytes then
                            error <- ValueSome (ResponseTooLarge(url, maxBytes))
                        elif offset + chunk.Length > target.Length then
                            error <- ValueSome (ProtocolError "Server sent more bytes than declared Content-Length")
                        else
                            chunk.Span.CopyTo(Span<byte>(target, offset, chunk.Length))
                            offset <- offset + chunk.Length
                with ex ->
                    error <- ValueSome (mapBodyEx url ct ex)
                match error with
                | ValueSome err -> return Error err
                | ValueNone ->
                    if offset = target.Length then return Ok target
                    else return Ok (Array.sub target 0 offset)
            | _ ->
                let! segRes = readSegmentsAsync url maxBytes body ct
                match segRes with
                | Error err -> return Error err
                | Ok segs ->
                    let total = segs |> List.sumBy (fun s -> s.Count)
                    let bytes = Array.zeroCreate<byte> total
                    let mutable off = 0
                    for s in segs do
                        Array.Copy(s.Array, s.Offset, bytes, off, s.Count)
                        off <- off + s.Count
                    return Ok bytes
        }

    /// Stream-decode response bytes directly into UTF-16 char chunks (no full byte[] intermediate).
    let streamCharsAsync (url: string) (maxBytes: int64) (contentType: ByteView voption) (onChars: ReadOnlyMemory<char> -> ValueTask) (body: IBodyReader) (ct: CancellationToken) : Task<Result<int64, FetchError>> =
        task {
            let mutable decoder : TextEncoding.IncrementalTextDecoder = null
            let mutable totalChars = 0L
            let emit chars =
                totalChars <- totalChars + int64 (chars : ReadOnlyMemory<char>).Length
                onChars chars
            try
                let! byteRes =
                    streamToAsync url maxBytes (fun chunk ->
                        if isNull decoder then
                            let struct (enc, bomSkip) = TextEncoding.resolveEncoding contentType chunk.Span
                            decoder <- new TextEncoding.IncrementalTextDecoder(enc)
                            let slice = if bomSkip > 0 then chunk.Slice(bomSkip) else chunk
                            if slice.IsEmpty then ValueTask.CompletedTask
                            else ValueTask(decoder.DecodeChunkAsync(slice, false, emit))
                        else
                            ValueTask(decoder.DecodeChunkAsync(chunk, false, emit))) body ct
                match byteRes with
                | Error err -> return Error err
                | Ok _ ->
                    if not (isNull decoder) then
                        do! decoder.DecodeChunkAsync(ReadOnlyMemory<byte>.Empty, true, emit)
                    return Ok totalChars
            finally
                if not (isNull decoder) then
                    (decoder :> IDisposable).Dispose()
        }

    /// Read response directly as decoded text via IncrementalTextDecoder.
    let readTextAsync (url: string) (maxBytes: int64) (contentType: ByteView voption) (body: IBodyReader) (ct: CancellationToken) : Task<Result<string, FetchError>> =
        task {
            let sb = StringBuilder()
            let! res =
                streamCharsAsync url maxBytes contentType (fun chars ->
                    sb.Append(chars.Span) |> ignore
                    ValueTask.CompletedTask) body ct
            match res with
            | Error err -> return Error err
            | Ok _ -> return Ok (sb.ToString())
        }
