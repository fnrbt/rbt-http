namespace Rbt.Http

open System
open System.Buffers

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
        if uri.IsDefaultPort then host else $"{host}:{uri.Port}"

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

    let shouldRewriteRedirectToGet (status: int) (currentMethod: HttpMethod) =
        (status = 303 && currentMethod <> Head) || (status <= 302 && currentMethod = Post)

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

type private ChunkDecoderState =
    | ReadChunkSize
    | ReadChunkData of remaining: int64
    | ReadChunkCrlf
    | ReadTrailers
    | ChunkDone

/// Pure sans-I/O incremental RFC 9112 §7.1 chunked transfer-encoding state machine.
type ChunkedDecoder() =
    let mutable state = ReadChunkSize

    member _.IsDone =
        match state with
        | ChunkDone -> true
        | _ -> false

    member _.Reset() =
        state <- ReadChunkSize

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
                    if rem.Length > 65536 then
                        result <- ValueSome (ChunkError "HTTP chunk trailers too large")
                    else
                        result <- ValueSome (NeedMoreBytes pos)
                elif nl = 0 then
                    pos <- pos + 2
                    state <- ChunkDone
                else
                    pos <- pos + nl + 2
        result.Value
