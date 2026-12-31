namespace Rbt.Http

open System
#if !RBT
open System.Buffers
#endif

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
#if RBT
        if isNull text || text.Length = 0 then Get
        else
            let mutable s = 0
            let mutable e = text.Length
            while s < e && (text.[s] = ' ' || text.[s] = '\t' || text.[s] = '\r' || text.[s] = '\n') do s <- s + 1
            while e > s && (text.[e - 1] = ' ' || text.[e - 1] = '\t' || text.[e - 1] = '\r' || text.[e - 1] = '\n') do e <- e - 1
            if s = e then Get
            else
                let chars = Array.zeroCreate<char> (e - s)
                for i = 0 to e - s - 1 do
                    let c = text.[s + i]
                    chars.[i] <- if c >= 'a' && c <= 'z' then char (int c - 32) else c
                match String(chars) with
                | "GET" -> Get
                | "HEAD" -> Head
                | "POST" -> Post
                | "PUT" -> Put
                | "DELETE" -> Delete
                | "PATCH" -> Patch
                | "OPTIONS" -> Options
                | other -> Custom other
#else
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
#endif

type RequestBody =
    | Empty
    | Bytes of ReadOnlyMemory<byte>
    | Segments of ReadOnlyMemory<byte> list
    | Utf8Text of text: string * contentType: string voption

[<Struct>]
type BodyFraming =
    | FrameNoBody
    | FrameEmpty
    | FrameContentLength of int64
    | FrameChunked
    | FrameCloseDelimited

[<Struct>]
type ChunkStep =
    | NeedMoreBytes of consumed: int
    | ChunkData of offset: int * length: int * consumed: int
    | EndOfBody of consumed: int
    | ChunkError of message: string

/// Pure sans-I/O HTTP/1.1 framing, chunked transfer-encoding, redirect policy,
/// and request serialization helpers. Contains zero async, socket, TLS, or System.IO calls.
module Http1Core =
    /// RFC 9112 §6.3 strict message-length validation (prevents request/response smuggling).
    let validateAndClassify (methodName: HttpMethod) (status: int) (versionMinor: int) (headers: HeaderBlock) : Result<BodyFraming * bool, string> =
        let mutable teHeaderCount = 0
        let mutable teTokenCount = 0
        let mutable teInvalid = false
        headers.IterValues(HeaderNames.TransferEncoding(), fun v ->
            teHeaderCount <- teHeaderCount + 1
            let mutable rem = v
            let mutable keep = true
            while keep do
                let comma = rem.IndexOf(byte ',')
                let part = (if comma >= 0 then rem.Slice(0, comma) else rem).TrimOws()
                if part.IsEmpty then
                    teInvalid <- true
                else
                    teTokenCount <- teTokenCount + 1
                    if not (part.EqualsAsciiIgnoreCase("chunked"B)) then
                        teInvalid <- true
                if comma >= 0 then
                    rem <- rem.Slice(comma + 1)
                else
                    keep <- false)
        let hasTe = teHeaderCount > 0
        let isChunked = hasTe && not teInvalid && teTokenCount = 1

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
        elif hasTe && versionMinor < 1 then Error "Transfer-Encoding is not allowed in HTTP/1.0"
        elif hasTe && clCount > 0 then Error "Response contains both Transfer-Encoding and Content-Length"
        elif hasTe && not isChunked then Error "Unsupported or duplicate Transfer-Encoding in response"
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

    /// Parse a single chunk-size line terminated by CRLF (ignoring chunk extensions).
    /// Returns (consumedBytes, size), (0, -1L) for need more data, or (-1, -1L) for malformed.
    let tryParseChunkSizeLine (sp: ReadOnlySpan<byte>) : struct (int * int64) =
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
                if b = byte ';' then
                    j <- nl // chunk extension begins
                elif b = 0x20uy || b = 0x09uy then
                    // RFC 9112 §7.1.1: BWS after chunk-size is only valid before ';'
                    while j < nl && (sp.[j] = 0x20uy || sp.[j] = 0x09uy) do
                        j <- j + 1
                    if j < nl && sp.[j] = byte ';' then
                        j <- nl
                    else
                        ok <- false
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

    /// Find end of a single chunk trailer line. Returns index of CRLF, -1 for need more, or -2 for bare LF.
    let tryFindTrailerEnd (sp: ReadOnlySpan<byte>) : int =
        let mutable nl = -1
        let mutable i = 0
        while nl < 0 && i + 1 < sp.Length do
            if sp.[i] = 0x0Duy && sp.[i + 1] = 0x0Auy then nl <- i
            elif sp.[i] = 0x0Auy then nl <- -2
            else i <- i + 1
        nl

    /// Encode a single non-empty HTTP/1.1 chunk into `dest`.
#if RBT
    let writeChunkFrame (payload: ReadOnlySpan<byte>) (dest: SlabBuffer) =
        if not payload.IsEmpty then
            let hexDigits = "0123456789abcdef"
            let tmp = Array.zeroCreate<byte> 16
            let mutable p = tmp.Length
            let mutable n = payload.Length
            while n > 0 do
                p <- p - 1
                tmp.[p] <- byte hexDigits.[n &&& 0xF]
                n <- n >>> 4
            dest.WriteBytes(tmp, p, tmp.Length - p)
            TextEncoding.writeLiteral "\r\n"B dest
            dest.WriteBytes(payload)
            TextEncoding.writeLiteral "\r\n"B dest

    /// Encode the terminating zero-length HTTP/1.1 chunk (without trailers) into `dest`.
    let writeFinalChunk (dest: SlabBuffer) =
        TextEncoding.writeLiteral "0\r\n\r\n"B dest
#else
    let writeChunkFrame (payload: ReadOnlySpan<byte>) (dest: IBufferWriter<byte>) =
        if not payload.IsEmpty then
            let hex = payload.Length.ToString("x")
            TextEncoding.writeAscii hex false dest |> ignore
            TextEncoding.writeLiteral "\r\n"B dest
            let dst = dest.GetSpan(payload.Length + 2)
            payload.CopyTo(dst)
            dst.[payload.Length] <- 0x0Duy
            dst.[payload.Length + 1] <- 0x0Auy
            dest.Advance(payload.Length + 2)

    /// Encode the terminating zero-length HTTP/1.1 chunk (without trailers) into `dest`.
    let writeFinalChunk (dest: IBufferWriter<byte>) =
        TextEncoding.writeLiteral "0\r\n\r\n"B dest

    let formatHostAuthority (uri: Uri) =
        let host = if uri.HostNameType = UriHostNameType.IPv6 then uri.Host else uri.IdnHost
        if uri.IsDefaultPort then host else host + ":" + string uri.Port

    let formatRequestTarget (uri: Uri) (proxyIsHttp: bool) =
        if proxyIsHttp && uri.Scheme.Equals("http", StringComparison.OrdinalIgnoreCase) then
            uri.GetLeftPart(UriPartial.Query)
        else
            let pq = uri.PathAndQuery
            if String.IsNullOrEmpty pq then "/" else pq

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
#endif

#if RBT
    let isRedirectStatus (status: int) =
        status = 300 || status = 301 || status = 302 || status = 303 || status = 307 || status = 308

    let private eqAsciiIgnoreCase (a: string) (b: string) =
        if a.Length <> b.Length then false
        else
            let mutable i = 0
            let mutable eq = true
            while eq && i < a.Length do
                let mutable ca = int a.[i]
                let mutable cb = int b.[i]
                if ca >= 0x41 && ca <= 0x5A then ca <- ca + 32
                if cb >= 0x41 && cb <= 0x5A then cb <- cb + 32
                if ca <> cb then eq <- false
                i <- i + 1
            eq

    let private int64ToAscii (value: int64) : string =
        if value = 0L then "0"
        elif value = Int64.MinValue then "-9223372036854775808"
        else
            let neg = value < 0L
            let mutable n = if neg then -value else value
            let buf = Array.zeroCreate<char> 24
            let mutable p = buf.Length
            while n > 0L do
                p <- p - 1
                buf.[p] <- char (int '0' + int (n % 10L))
                n <- n / 10L
            if neg then
                p <- p - 1
                buf.[p] <- '-'
            let len = buf.Length - p
            let out = Array.zeroCreate<char> len
            for i = 0 to len - 1 do out.[i] <- buf.[p + i]
            String(out)
#endif

    let shouldRewriteRedirectToGet (status: int) (currentMethod: HttpMethod) =
        (status = 303 && currentMethod <> Head) || (status <= 302 && currentMethod = Post)

    let stripRedirectHeaders (headers: ResizeArray<string * string>) =
        let mutable i = headers.Count - 1
        while i >= 0 do
            let name = fst headers.[i]
#if RBT
            if eqAsciiIgnoreCase name "Authorization"
               || eqAsciiIgnoreCase name "Proxy-Authorization"
               || eqAsciiIgnoreCase name "Cookie"
               || eqAsciiIgnoreCase name "Host" then
#else
            if name.Equals("Authorization", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Proxy-Authorization", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Cookie", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Host", StringComparison.OrdinalIgnoreCase) then
#endif
                headers.RemoveAt(i)
            i <- i - 1

    let stripBodyHeaders (headers: ResizeArray<string * string>) =
        let mutable i = headers.Count - 1
        while i >= 0 do
            let name = fst headers.[i]
#if RBT
            if eqAsciiIgnoreCase name "Content-Type"
               || eqAsciiIgnoreCase name "Content-Length"
               || eqAsciiIgnoreCase name "Transfer-Encoding" then
#else
            if name.Equals("Content-Type", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Content-Length", StringComparison.OrdinalIgnoreCase)
               || name.Equals("Transfer-Encoding", StringComparison.OrdinalIgnoreCase) then
#endif
                headers.RemoveAt(i)
            i <- i - 1

    let hasHeader (headers: ResizeArray<string * string>) (name: string) =
        let mutable found = false
        for i in 0 .. headers.Count - 1 do
#if RBT
            if not found && eqAsciiIgnoreCase (fst headers.[i]) name then
#else
            if not found && (fst headers.[i]).Equals(name, StringComparison.OrdinalIgnoreCase) then
#endif
                found <- true
        found

    let serializeRequestHead (methodName: HttpMethod) (target: string) (authority: string) (headers: ResizeArray<string * string>)
                             (body: RequestBody) (wantDecompress: bool) (dest: SlabBuffer) : Result<ReadOnlyMemory<byte> list, string> =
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
#if RBT
                if not (isNull text) && text.Length > 0 then
#else
                if not (String.IsNullOrEmpty text) then
#endif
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
#if RBT
                    let lenStr = int64ToAscii bodyLen
#else
                    let lenStr = string bodyLen
#endif
                    match HeaderWriter.writeHeaderLiteral (HeaderNames.ContentLength()) lenStr dest with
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
#if RBT
                | Some text -> TextEncoding.writeUtf8 text dest |> ignore
#else
                | Some text -> TextEncoding.writeUtf8 (text.AsSpan()) dest |> ignore
#endif
                | None -> ()
                Ok bodySegs

type private ChunkDecoderState =
    | ReadChunkSize
    | ReadChunkData of remaining: int64
    | ReadChunkCrlf
    | ReadTrailers
    | ChunkDone

/// Pure sans-I/O incremental RFC 9112 §7.1 chunked transfer-encoding state machine.
type ChunkedDecoder() =
    let maxTrailerBytes = 65536
    let maxTrailerLines = 64
    let mutable state = ReadChunkSize
    let mutable trailerBytes = 0
    let mutable trailerLines = 0

    member _.IsDone =
        match state with
        | ChunkDone -> true
        | _ -> false

    member _.Reset() =
        state <- ReadChunkSize
        trailerBytes <- 0
        trailerLines <- 0

    /// Advance the chunked state machine over `sp`.
    /// On `ChunkData(offset, length, consumed)`, the caller reads `sp.Slice(offset, length)`
    /// and then consumes `consumed` bytes from its input buffer.
    /// On `NeedMoreBytes(consumed)` or `EndOfBody(consumed)`, the caller consumes `consumed` bytes.
    member _.Step(sp: ReadOnlySpan<byte>) : ChunkStep =
        let mutable pos = 0
        let mutable result = ValueNone
        while result.IsNone do
            let rem = sp.Slice(pos)
            match state with
            | ChunkDone ->
                result <- ValueSome (EndOfBody pos)
            | ReadChunkSize ->
                let struct (consumed, size) = Http1Core.tryParseChunkSizeLine rem
                if consumed < 0 then
                    result <- ValueSome (ChunkError "Malformed HTTP chunk size")
                elif consumed = 0 then
                    result <- ValueSome (NeedMoreBytes pos)
                else
                    pos <- pos + consumed
                    state <- if size = 0L then ReadTrailers else ReadChunkData size
            | ReadChunkData remaining ->
                if rem.IsEmpty then
                    result <- ValueSome (NeedMoreBytes pos)
                else
                    let take = int (min (int64 rem.Length) remaining)
                    let nextRem = remaining - int64 take
                    state <- if nextRem = 0L then ReadChunkCrlf else ReadChunkData nextRem
                    result <- ValueSome (ChunkData(pos, take, pos + take))
            | ReadChunkCrlf ->
                if rem.Length < 2 then
                    result <- ValueSome (NeedMoreBytes pos)
                elif rem.[0] <> 0x0Duy || rem.[1] <> 0x0Auy then
                    result <- ValueSome (ChunkError "Missing CRLF after HTTP chunk data")
                else
                    pos <- pos + 2
                    state <- ReadChunkSize
            | ReadTrailers ->
                let nl = Http1Core.tryFindTrailerEnd rem
                if nl = -2 then
                    result <- ValueSome (ChunkError "Malformed HTTP chunk trailer")
                elif nl < 0 then
                    if trailerBytes + rem.Length > maxTrailerBytes then
                        result <- ValueSome (ChunkError "HTTP chunk trailers too large")
                    else
                        result <- ValueSome (NeedMoreBytes pos)
                elif nl = 0 then
                    pos <- pos + 2
                    state <- ChunkDone
                else
                    trailerLines <- trailerLines + 1
                    trailerBytes <- trailerBytes + nl + 2
                    if trailerLines > maxTrailerLines || trailerBytes > maxTrailerBytes then
                        result <- ValueSome (ChunkError "HTTP chunk trailers too large")
                    else
                        pos <- pos + nl + 2
        result.Value
