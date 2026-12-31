/// Pure-F# synchronous HTTP/1.1 + redirects + chunked + streaming decompression
/// (gzip / deflate / brotli via Rbt.Stdlib.Compression) + RFC 6455 WebSocket client
/// over a pluggable synchronous transport seam.
/// Contains zero OS-specific code, zero System.Buffer.BlockCopy, zero System.Text.Encoding,
/// zero System.Uri, zero interpolated strings, zero IBufferWriter, zero BitConverter, and zero task { }.
module Rbt.Http.SyncClient

open System
open Rbt.Http
open Rbt.Http.WebSocket
open Rbt.Stdlib.Compression

type SyncTransport =
    { Send: byte[] -> int -> int -> Result<int, string>
      Recv: byte[] -> int -> int -> Result<int, string>
      Close: unit -> unit }

type SyncConnector = string -> int -> bool -> int -> Result<SyncTransport, string>

type SyncRequest =
    { Method: string
      Url: string
      Headers: (string * string) list
      Body: byte[] option
      MaxResponseBytes: int
      MaxRedirects: int
      TimeoutMs: int }

type SyncResponse =
    { Status: int
      Reason: string
      FinalUrl: string
      Headers: (string * string) list
      Body: byte[] }

type SyncWsMessage =
    | WsText of string
    | WsBinary of byte[]
    | WsPing of byte[]
    | WsPong of byte[]
    | WsClose of code: uint16 * reason: string

type ParsedUrl =
    { Scheme: string
      Host: string
      Port: int
      IsDefaultPort: bool
      PathAndQuery: string
      Authority: string }

// ---------------------------------------------------------------------------
// Pure-F# byte / string / buffer helpers (RBT --kernel clean)
// ---------------------------------------------------------------------------

let private sliceBytes (src: byte[]) (off: int) (len: int) : byte[] =
    if len <= 0 then Array.empty<byte>
    else
        let out = Array.zeroCreate<byte> len
        RbtBytes.copy src off out 0 len
        out

let private toUpperChar (c: char) : char =
    if c >= 'a' && c <= 'z' then char (int c - 32) else c

let private toLowerChar (c: char) : char =
    if c >= 'A' && c <= 'Z' then char (int c + 32) else c

let private eqIgnoreCase (a: string) (b: string) : bool =
    if a.Length <> b.Length then false
    else
        let mutable i = 0
        let mutable eq = true
        while eq && i < a.Length do
            if toLowerChar a.[i] <> toLowerChar b.[i] then eq <- false
            i <- i + 1
        eq

let private strToLower (s: string) : string =
    if s.Length = 0 then ""
    else
        let chars = Array.zeroCreate<char> s.Length
        for i = 0 to s.Length - 1 do
            chars.[i] <- toLowerChar s.[i]
        String(chars)

let private strToUpper (s: string) : string =
    if s.Length = 0 then ""
    else
        let chars = Array.zeroCreate<char> s.Length
        for i = 0 to s.Length - 1 do
            chars.[i] <- toUpperChar s.[i]
        String(chars)

let private strSlice (s: string) (off: int) (len: int) : string =
    if len <= 0 then ""
    else
        let chars = Array.zeroCreate<char> len
        for i = 0 to len - 1 do
            chars.[i] <- s.[off + i]
        String(chars)

let private strStartsWithIgnoreCase (s: string) (prefix: string) : bool =
    if s.Length < prefix.Length then false
    else
        let mutable i = 0
        let mutable ok = true
        while ok && i < prefix.Length do
            if toLowerChar s.[i] <> toLowerChar prefix.[i] then ok <- false
            i <- i + 1
        ok

let private strTrim (s: string) : string =
    let mutable a = 0
    let mutable b = s.Length
    while a < b && (s.[a] = ' ' || s.[a] = '\t' || s.[a] = '\r' || s.[a] = '\n') do a <- a + 1
    while b > a && (s.[b - 1] = ' ' || s.[b - 1] = '\t' || s.[b - 1] = '\r' || s.[b - 1] = '\n') do b <- b - 1
    strSlice s a (b - a)

let private strIndexOf (s: string) (ch: char) (start: int) : int =
    let mutable i = start
    let mutable found = -1
    while found < 0 && i < s.Length do
        if s.[i] = ch then found <- i
        i <- i + 1
    found

let private strToAsciiBytes (s: string) : byte[] =
    if s.Length = 0 then Array.empty<byte>
    else
        let out = Array.zeroCreate<byte> s.Length
        for i = 0 to s.Length - 1 do
            out.[i] <- byte (int s.[i] &&& 0xFF)
        out

let private decodeUtf8Strict (buf: byte[]) (off: int) (len: int) : Result<string, string> =
    if len <= 0 then Ok ""
    else
        let validator = TextEncoding.Utf8StreamValidator()
        if not (validator.ValidateFinal(ReadOnlySpan<byte>(buf, off, len))) then
            Error "Invalid UTF-8 sequence"
        else
            Ok (RbtBytes.decodeUtf8 buf off len)

let private intToStr (value: int) : string =
    if value = 0 then "0"
    elif value = Int32.MinValue then "-2147483648"
    else
        let neg = value < 0
        let mutable n = if neg then -value else value
        let buf = Array.zeroCreate<char> 16
        let mutable p = buf.Length
        while n > 0 do
            p <- p - 1
            buf.[p] <- char (int '0' + (n % 10))
            n <- n / 10
        if neg then
            p <- p - 1
            buf.[p] <- '-'
        let len = buf.Length - p
        let out = Array.zeroCreate<char> len
        for i = 0 to len - 1 do out.[i] <- buf.[p + i]
        String(out)

let private parseInt64Ascii (s: string) : int64 option =
    let t = strTrim s
    if t.Length = 0 then None
    else
        let mutable acc = 0L
        let mutable i = 0
        let mutable ok = true
        while ok && i < t.Length do
            let c = t.[i]
            if c >= '0' && c <= '9' then
                let d = int64 (int c - int '0')
                if acc > (Int64.MaxValue - d) / 10L then ok <- false
                else acc <- acc * 10L + d
            else
                ok <- false
            i <- i + 1
        if ok then Some acc else None

[<Literal>]
let private maxGrowBufBytes = 256 * 1024 * 1024

/// Zero-doubling chunked collector (Rbt.Pipe-style ChunkVec assembly):
/// accumulates owned exact slices without O(N log N) GrowBuf doubling, and
/// returns a single owned chunk directly with zero extra copy when possible.
type private ChunkCollector() =
    let chunks = ResizeArray<byte[] * int * int>(8)
    let mutable total = 0

    member _.Length = total

    member _.AddOwned(buf: byte[], off: int, count: int) =
        if count > 0 then
            if int64 total + int64 count > int64 maxGrowBufBytes then
                invalidOp "ChunkCollector maximum capacity exceeded"
            chunks.Add((buf, off, count))
            total <- total + count

    member _.WriteBytes(src: byte[], off: int, count: int) =
        if count > 0 then
            if int64 total + int64 count > int64 maxGrowBufBytes then
                invalidOp "ChunkCollector maximum capacity exceeded"
            let copy = Array.zeroCreate<byte> count
            RbtBytes.copy src off copy 0 count
            chunks.Add((copy, 0, count))
            total <- total + count

    member _.ToArray() : byte[] =
        if total = 0 then Array.empty<byte>
        elif chunks.Count = 1 then
            let (b, o, c) = chunks.[0]
            if o = 0 && c = b.Length then b
            else sliceBytes b o c
        else
            let out = Array.zeroCreate<byte> total
            let mutable pos = 0
            for i = 0 to chunks.Count - 1 do
                let (b, o, c) = chunks.[i]
                RbtBytes.copy b o out pos c
                pos <- pos + c
            out

    member _.ClearSensitive() =
        for i = 0 to chunks.Count - 1 do
            let (b, o, c) = chunks.[i]
            RbtBytes.zero b o c
        chunks.Clear()
        total <- 0

let private disposeSlab (s: SlabBuffer) =
#if !RBT
    (s :> IDisposable).Dispose()
#else
    s.ClearSensitive()
#endif

let private disposeHeaders (h: HeaderBlock) =
#if !RBT
    (h :> IDisposable).Dispose()
#else
    h.ClearSensitive()
#endif

// ---------------------------------------------------------------------------
// Pure-F# SHA-1 + Base64 (for RFC 6455 Sec-WebSocket-Accept)
// ---------------------------------------------------------------------------

let private rotl32 (x: uint32) (n: int) : uint32 =
    (x <<< n) ||| (x >>> (32 - n))

let private sha1 (data: byte[]) : byte[] =
    let bitLen = uint64 data.Length * 8UL
    let padLen =
        let rem = (data.Length + 1 + 8) % 64
        if rem = 0 then data.Length + 1 + 8 else data.Length + 1 + 8 + (64 - rem)
    let msg = Array.zeroCreate<byte> padLen
    if data.Length > 0 then RbtBytes.copy data 0 msg 0 data.Length
    msg.[data.Length] <- 0x80uy
    for i = 0 to 7 do
        msg.[padLen - 1 - i] <- byte (bitLen >>> (i * 8))

    let mutable h0 = 0x67452301u
    let mutable h1 = 0xEFCDAB89u
    let mutable h2 = 0x98BADCFEu
    let mutable h3 = 0x10325476u
    let mutable h4 = 0xC3D2E1F0u
    let w = Array.zeroCreate<uint32> 80

    let mutable off = 0
    while off < padLen do
        for i = 0 to 15 do
            let j = off + i * 4
            w.[i] <-
                (uint32 msg.[j] <<< 24)
                ||| (uint32 msg.[j + 1] <<< 16)
                ||| (uint32 msg.[j + 2] <<< 8)
                ||| uint32 msg.[j + 3]
        for i = 16 to 79 do
            w.[i] <- rotl32 (w.[i - 3] ^^^ w.[i - 8] ^^^ w.[i - 14] ^^^ w.[i - 16]) 1

        let mutable a = h0
        let mutable b = h1
        let mutable c = h2
        let mutable d = h3
        let mutable e = h4

        for i = 0 to 79 do
            let struct (f, k) =
                if i < 20 then struct ((b &&& c) ||| ((~~~b) &&& d), 0x5A827999u)
                elif i < 40 then struct (b ^^^ c ^^^ d, 0x6ED9EBA1u)
                elif i < 60 then struct ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDCu)
                else struct (b ^^^ c ^^^ d, 0xCA62C1D6u)
            let tmp = rotl32 a 5 + f + e + k + w.[i]
            e <- d
            d <- c
            c <- rotl32 b 30
            b <- a
            a <- tmp

        h0 <- h0 + a
        h1 <- h1 + b
        h2 <- h2 + c
        h3 <- h3 + d
        h4 <- h4 + e
        off <- off + 64

    let out = Array.zeroCreate<byte> 20
    let writeWord (idx: int) (v: uint32) =
        out.[idx] <- byte (v >>> 24)
        out.[idx + 1] <- byte (v >>> 16)
        out.[idx + 2] <- byte (v >>> 8)
        out.[idx + 3] <- byte v
    writeWord 0 h0
    writeWord 4 h1
    writeWord 8 h2
    writeWord 12 h3
    writeWord 16 h4
    out

let private base64Encode (data: byte[]) : string =
    let alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
    let n = data.Length
    let outLen = ((n + 2) / 3) * 4
    let chars = Array.zeroCreate<char> outLen
    let mutable i = 0
    let mutable o = 0
    while i < n do
        let b0 = int data.[i]
        let has1 = i + 1 < n
        let has2 = i + 2 < n
        let b1 = if has1 then int data.[i + 1] else 0
        let b2 = if has2 then int data.[i + 2] else 0
        let triple = (b0 <<< 16) ||| (b1 <<< 8) ||| b2
        chars.[o] <- alphabet.[(triple >>> 18) &&& 0x3F]
        chars.[o + 1] <- alphabet.[(triple >>> 12) &&& 0x3F]
        chars.[o + 2] <- if has1 then alphabet.[(triple >>> 6) &&& 0x3F] else '='
        chars.[o + 3] <- if has2 then alphabet.[triple &&& 0x3F] else '='
        i <- i + 3
        o <- o + 4
    String(chars)

let private computeWsAccept (secKey: string) : string =
    let combined = strToAsciiBytes (secKey + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")
    base64Encode (sha1 combined)

// ---------------------------------------------------------------------------
// Strict URL parsing & relative redirect resolution (http/https/ws/wss)
// ---------------------------------------------------------------------------

let private formatUrl (u: ParsedUrl) : string =
    u.Scheme + "://" + u.Authority + u.PathAndQuery

let private isSameOrigin (a: ParsedUrl) (b: ParsedUrl) : bool =
    a.Scheme = b.Scheme && eqIgnoreCase a.Host b.Host && a.Port = b.Port

let private hasCtlOrSpace (s: string) : bool =
    let mutable bad = false
    let mutable i = 0
    while not bad && i < s.Length do
        let c = int s.[i]
        if c <= 0x20 || c >= 0x7F then bad <- true
        i <- i + 1
    bad

let private isValidHostChar (c: char) : bool =
    (c >= 'a' && c <= 'z')
    || (c >= 'A' && c <= 'Z')
    || (c >= '0' && c <= '9')
    || c = '-' || c = '.' || c = '_'

let private parseUrlWithSchemes (rawUrl: string) (allowWs: bool) : Result<ParsedUrl, string> =
    if rawUrl.Length = 0 || rawUrl.Length > 8192 then Error "Invalid URL length"
    elif hasCtlOrSpace rawUrl then Error "Invalid control or whitespace character in URL"
    else
        let hashPos = strIndexOf rawUrl '#' 0
        let noFrag = if hashPos >= 0 then strSlice rawUrl 0 hashPos else rawUrl
        let mutable scheme = ""
        let mutable rest = ""
        let mutable defaultPort = 0
        let mutable validScheme = true
        if strStartsWithIgnoreCase noFrag "http://" then
            scheme <- "http"
            rest <- strSlice noFrag 7 (noFrag.Length - 7)
            defaultPort <- 80
        elif strStartsWithIgnoreCase noFrag "https://" then
            scheme <- "https"
            rest <- strSlice noFrag 8 (noFrag.Length - 8)
            defaultPort <- 443
        elif allowWs && strStartsWithIgnoreCase noFrag "ws://" then
            scheme <- "http"
            rest <- strSlice noFrag 5 (noFrag.Length - 5)
            defaultPort <- 80
        elif allowWs && strStartsWithIgnoreCase noFrag "wss://" then
            scheme <- "https"
            rest <- strSlice noFrag 6 (noFrag.Length - 6)
            defaultPort <- 443
        else
            validScheme <- false

        if not validScheme then Error "Unsupported URL scheme"
        else
            let mutable authEnd = rest.Length
            let mutable i = 0
            while i < rest.Length do
                let c = rest.[i]
                if c = '/' || c = '?' then
                    authEnd <- i
                    i <- rest.Length
                else
                    i <- i + 1
            let rawAuth = strSlice rest 0 authEnd
            let rawPath = strSlice rest authEnd (rest.Length - authEnd)
            let pathAndQuery =
                if rawPath.Length = 0 then "/"
                elif rawPath.[0] = '?' then "/" + rawPath
                else rawPath
            if rawAuth.Length = 0 then Error "Missing URL host"
            elif strIndexOf rawAuth '@' 0 >= 0 then Error "URL userinfo is not supported"
            elif rawAuth.[0] = '[' then Error "IPv6 literal URLs are not supported"
            else
                let colon = strIndexOf rawAuth ':' 0
                let host = if colon >= 0 then strSlice rawAuth 0 colon else rawAuth
                let portRes =
                    if colon < 0 then Ok defaultPort
                    else
                        let ps = strSlice rawAuth (colon + 1) (rawAuth.Length - colon - 1)
                        match parseInt64Ascii ps with
                        | Some p when p >= 1L && p <= 65535L -> Ok (int p)
                        | _ -> Error "Invalid URL port"
                match portRes with
                | Error e -> Error e
                | Ok port ->
                    if host.Length = 0 || host.Length > 253 then Error "Invalid URL host length"
                    else
                        let mutable hostOk = true
                        for j = 0 to host.Length - 1 do
                            if not (isValidHostChar host.[j]) then hostOk <- false
                        if not hostOk || host.[0] = '.' || host.[0] = '-' then Error "Invalid URL host"
                        else
                            let lowerHost = strToLower host
                            let isDefault = port = defaultPort
                            let authority = if isDefault then lowerHost else lowerHost + ":" + intToStr port
                            Ok { Scheme = scheme; Host = lowerHost; Port = port; IsDefaultPort = isDefault; PathAndQuery = pathAndQuery; Authority = authority }

let parseUrl (rawUrl: string) : Result<ParsedUrl, string> =
    parseUrlWithSchemes rawUrl false

let private removeDotSegments (path: string) : string =
    let segs = ResizeArray<string>()
    let mutable i = 0
    let n = path.Length
    let mutable trailingSlash = n > 0 && path.[n - 1] = '/'
    while i < n do
        while i < n && path.[i] = '/' do i <- i + 1
        if i < n then
            let mutable j = i
            while j < n && path.[j] <> '/' do j <- j + 1
            let seg = strSlice path i (j - i)
            if seg = "." then
                if j = n then trailingSlash <- true
            elif seg = ".." then
                if segs.Count > 0 then segs.RemoveAt(segs.Count - 1)
                if j = n then trailingSlash <- true
            else
                segs.Add seg
            i <- j
    if segs.Count = 0 then "/"
    else
        let mutable out = ""
        for k = 0 to segs.Count - 1 do
            out <- out + "/" + segs.[k]
        if trailingSlash then out + "/" else out

let resolveRedirectUrlWithDowngrade (allowDowngrade: bool) (current: ParsedUrl) (location: string) : Result<ParsedUrl, string> =
    let loc = strTrim location
    if loc.Length = 0 || hasCtlOrSpace loc then Error "Invalid redirect Location"
    else
        let resolved =
            let hashPos = strIndexOf loc '#' 0
            let noFrag = if hashPos >= 0 then strSlice loc 0 hashPos else loc
            if noFrag.Length = 0 then Ok current
            else
                let colon = strIndexOf noFrag ':' 0
                let slash = strIndexOf noFrag '/' 0
                let qmark = strIndexOf noFrag '?' 0
                let firstDelim =
                    let a = if slash < 0 then noFrag.Length else slash
                    let b = if qmark < 0 then noFrag.Length else qmark
                    min a b
                if colon > 0 && colon < firstDelim then
                    parseUrlWithSchemes noFrag false
                elif noFrag.Length >= 2 && noFrag.[0] = '/' && noFrag.[1] = '/' then
                    parseUrlWithSchemes (current.Scheme + ":" + noFrag) false
                elif noFrag.[0] = '/' then
                    let q = strIndexOf noFrag '?' 0
                    let p = if q >= 0 then strSlice noFrag 0 q else noFrag
                    let qs = if q >= 0 then strSlice noFrag q (noFrag.Length - q) else ""
                    Ok { current with PathAndQuery = removeDotSegments p + qs }
                elif noFrag.[0] = '?' then
                    let cq = strIndexOf current.PathAndQuery '?' 0
                    let basePath = if cq >= 0 then strSlice current.PathAndQuery 0 cq else current.PathAndQuery
                    Ok { current with PathAndQuery = basePath + noFrag }
                else
                    let cq = strIndexOf current.PathAndQuery '?' 0
                    let curPath = if cq >= 0 then strSlice current.PathAndQuery 0 cq else current.PathAndQuery
                    let mutable lastSlash = -1
                    for k = 0 to curPath.Length - 1 do
                        if curPath.[k] = '/' then lastSlash <- k
                    let dir = if lastSlash >= 0 then strSlice curPath 0 (lastSlash + 1) else "/"
                    let q = strIndexOf noFrag '?' 0
                    let relPath = if q >= 0 then strSlice noFrag 0 q else noFrag
                    let qs = if q >= 0 then strSlice noFrag q (noFrag.Length - q) else ""
                    Ok { current with PathAndQuery = removeDotSegments (dir + relPath) + qs }
        match resolved with
        | Error e -> Error e
        | Ok nextUrl ->
            if not allowDowngrade && current.Scheme = "https" && nextUrl.Scheme = "http" then
                Error "Refusing HTTPS to HTTP redirect downgrade"
            else
                Ok nextUrl

let resolveRedirectUrl (current: ParsedUrl) (location: string) : Result<ParsedUrl, string> =
    resolveRedirectUrlWithDowngrade false current location

// ---------------------------------------------------------------------------
// HTTP/1.x head parsing & transport I/O (reusing HttpParser, Http1Core, SlabBuffer)
// ---------------------------------------------------------------------------

let private maxHeaderBytes = 65536
let private maxHeaderCount = 128

type private ParsedHead =
    { Status: int
      Reason: string
      VersionMinor: int
      Headers: (string * string) list
      RawHeaders: HeaderBlock }

let private findHeader (headers: (string * string) list) (name: string) : string option =
    let rec loop xs =
        match xs with
        | [] -> None
        | (k, v) :: rest -> if eqIgnoreCase k name then Some v else loop rest
    loop headers

let private hasHeader (headers: (string * string) list) (name: string) : bool =
    (findHeader headers name).IsSome

let private writeAll (t: SyncTransport) (data: byte[]) (off: int) (len: int) : Result<unit, string> =
    let mutable pos = off
    let stop = off + len
    let mutable err : string option = None
    while err.IsNone && pos < stop do
        match t.Send data pos (stop - pos) with
        | Ok n when n > 0 -> pos <- pos + n
        | Ok _ -> err <- Some "Transport send returned 0 bytes"
        | Error e -> err <- Some e
    match err with
    | Some e -> Error e
    | None -> Ok ()

/// Zero-bounce receive: reads directly from transport into `rx`'s writable tail.
let private recvInto (t: SyncTransport) (rx: SlabBuffer) : Result<int, string> =
    let dst = rx.GetWritableArray(16384)
    let off = rx.WriteOffset
    let avail = dst.Length - off
    match t.Recv dst off avail with
    | Ok n when n > 0 ->
        rx.Advance n
        Ok n
    | Ok _ -> Ok 0
    | Error e -> Error e

let private readHead (t: SyncTransport) (rx: SlabBuffer) : Result<ParsedHead, string> =
    let mutable result : Result<ParsedHead, string> option = None
    while result.IsNone do
        match HttpParser.tryParseResponseHead rx maxHeaderBytes maxHeaderCount with
        | Complete(status, reason, minor, hdrBlock, _) ->
            let reasonStr = reason.ToAsciiString()
            let pairs = hdrBlock.ToPairs()
            result <- Some (Ok { Status = status; Reason = reasonStr; VersionMinor = minor; Headers = pairs; RawHeaders = hdrBlock })
        | Malformed msg ->
            result <- Some (Error msg)
        | NeedMore ->
            match recvInto t rx with
            | Error e -> result <- Some (Error e)
            | Ok 0 -> result <- Some (Error "Connection closed before HTTP response headers completed")
            | Ok _ -> ()
    result.Value

/// Serialize HTTP/1.1 request headers straight from SlabBuffer and stream any
/// request body directly without copying headers or body into an intermediate array.
let private sendRequest (t: SyncTransport) (methodUpper: string) (url: ParsedUrl) (headers: (string * string) list) (body: byte[] option) : Result<unit, string> =
    let buf = new SlabBuffer(512)
    try
        match HeaderWriter.writeRequestLine methodUpper url.PathAndQuery buf with
        | Error e -> Error e
        | Ok () ->
            let mutable err : string option = None
            let writeHdr (k: string) (v: string) =
                if err.IsNone then
                    match HeaderWriter.writeHeader k v buf with
                    | Error e -> err <- Some e
                    | Ok () -> ()
            if not (hasHeader headers "Host") then writeHdr "Host" url.Authority
            if not (hasHeader headers "Accept-Encoding") then writeHdr "Accept-Encoding" "gzip, deflate, br"
            if not (hasHeader headers "Connection") then writeHdr "Connection" "close"
            for (k, v) in headers do writeHdr k v
            match body with
            | Some b ->
                if not (hasHeader headers "Content-Length") && not (hasHeader headers "Transfer-Encoding") then
                    writeHdr "Content-Length" (intToStr b.Length)
            | None -> ()
            match err with
            | Some e -> Error e
            | None ->
                HeaderWriter.writeEndOfHeaders buf
                match writeAll t buf.RawBuffer buf.ReadOffset buf.ReadableLength with
                | Error e -> Error e
                | Ok () ->
                    match body with
                    | Some b when b.Length > 0 -> writeAll t b 0 b.Length
                    | _ -> Ok ()
    finally
        disposeSlab buf

// ---------------------------------------------------------------------------
// Rbt.Pipe-style streaming body + decompression stages (0 bounce, 0 doubling)
// ---------------------------------------------------------------------------

type private ChunkSink =
    { Push: byte[] -> int -> int -> Result<unit, string>
      Finish: unit -> Result<unit, string> }

let private streamBodyIntoSink (t: SyncTransport) (rx: SlabBuffer) (framing: BodyFraming) (maxWireBytes: int) (sink: ChunkSink) : Result<unit, string> =
    match framing with
    | FrameNoBody | FrameEmpty -> sink.Finish ()
    | FrameContentLength expected ->
        if expected < 0L || expected > int64 maxWireBytes then
            Error "Response body exceeds MaxResponseBytes"
        else
            let target = int expected
            let mutable received = 0
            let mutable err : string option = None
            while err.IsNone && received < target do
                let avail = rx.ReadableLength
                if avail > 0 then
                    let take = min avail (target - received)
                    match sink.Push rx.RawBuffer rx.ReadOffset take with
                    | Error e -> err <- Some e
                    | Ok () ->
                        rx.Consume take
                        received <- received + take
                else
                    match recvInto t rx with
                    | Error e -> err <- Some e
                    | Ok 0 -> err <- Some "Truncated HTTP response body"
                    | Ok _ -> ()
            match err with
            | Some e -> Error e
            | None -> sink.Finish ()
    | FrameCloseDelimited ->
        let mutable received = 0
        let mutable done_ = false
        let mutable err : string option = None
        while not done_ && err.IsNone do
            let avail = rx.ReadableLength
            if avail > 0 then
                if received + avail > maxWireBytes then
                    err <- Some "Response body exceeds MaxResponseBytes"
                else
                    match sink.Push rx.RawBuffer rx.ReadOffset avail with
                    | Error e -> err <- Some e
                    | Ok () ->
                        rx.Consume avail
                        received <- received + avail
            else
                match recvInto t rx with
                | Error e -> err <- Some e
                | Ok 0 -> done_ <- true
                | Ok _ -> ()
        match err with
        | Some e -> Error e
        | None -> sink.Finish ()
    | FrameChunked ->
        let decoder = ChunkedDecoder()
        let mutable received = 0
        let mutable done_ = false
        let mutable err : string option = None
        while not done_ && err.IsNone do
            let step = decoder.Step(rx.ReadableSpan)
            match step with
            | ChunkData(relOff, chunkLen, consumed) ->
                if received + chunkLen > maxWireBytes then
                    err <- Some "Response body exceeds MaxResponseBytes"
                else
                    match sink.Push rx.RawBuffer (rx.ReadOffset + relOff) chunkLen with
                    | Error e -> err <- Some e
                    | Ok () ->
                        rx.Consume consumed
                        received <- received + chunkLen
            | EndOfBody consumed ->
                rx.Consume consumed
                done_ <- true
            | ChunkError msg ->
                err <- Some msg
            | NeedMoreBytes consumed ->
                if consumed > 0 then rx.Consume consumed
                match recvInto t rx with
                | Error e -> err <- Some e
                | Ok 0 -> err <- Some "Truncated chunked HTTP response body"
                | Ok _ -> ()
        match err with
        | Some e -> Error e
        | None -> sink.Finish ()

/// Direct exact-buffer fast path for uncompressed Content-Length responses:
/// allocates the final byte[] once and reads straight from transport into it.
let private readContentLengthDirect (t: SyncTransport) (rx: SlabBuffer) (expected: int64) (maxWireBytes: int) : Result<byte[], string> =
    if expected < 0L || expected > int64 maxWireBytes then
        Error "Response body exceeds MaxResponseBytes"
    elif expected = 0L then
        Ok Array.empty<byte>
    else
        let target = int expected
        let out = Array.zeroCreate<byte> target
        let mutable written = 0
        let avail = rx.ReadableLength
        if avail > 0 then
            let take = min avail target
            RbtBytes.copy rx.RawBuffer rx.ReadOffset out 0 take
            rx.Consume take
            written <- take
        let mutable err : string option = None
        while err.IsNone && written < target do
            match t.Recv out written (target - written) with
            | Ok n when n > 0 -> written <- written + n
            | Ok _ -> err <- Some "Truncated HTTP response body"
            | Error e -> err <- Some e
        match err with
        | Some e ->
            RbtBytes.zero out 0 out.Length
            Error e
        | None -> Ok out

let private isZlibHeader (b0: byte) (b1: byte) : bool =
    (b0 &&& 0x0Fuy) = 8uy
    && (b0 >>> 4) <= 7uy
    && (((int b0 <<< 8) ||| int b1) % 31 = 0)

let private makeStreamingDecoderStage
    (step: byte[] -> int -> int -> byte[] -> int -> int -> struct (DecodeStatus * int * int))
    (lastError: unit -> string)
    (resetOnNextMember: (unit -> unit) option)
    (maxOut: int)
    (downstream: ChunkSink)
    : ChunkSink =
    let outSlab = Array.zeroCreate<byte> 16384
    let mutable totalOut = 0
    let mutable seenInput = false
    let mutable finished = false
    let mutable awaitingNextMember = false

    let pump (src: byte[]) (srcOff: int) (srcLen: int) (isEof: bool) : Result<unit, string> =
        let mutable pos = srcOff
        let stop = srcOff + srcLen
        let mutable err : string option = None
        let mutable keepGoing = true
        let mutable stalls = 0
        while keepGoing && err.IsNone do
            if awaitingNextMember then
                if pos < stop then
                    match resetOnNextMember with
                    | Some reset ->
                        reset ()
                        awaitingNextMember <- false
                    | None ->
                        finished <- true
                        keepGoing <- false
                else
                    if isEof then finished <- true
                    keepGoing <- false
            elif finished then
                keepGoing <- false
            elif isEof && not seenInput && resetOnNextMember.IsSome then
                finished <- true
                keepGoing <- false
            else
                let rem = stop - pos
                let struct (status, consumed, written) = step src pos rem outSlab 0 outSlab.Length
                pos <- pos + consumed
                if written > 0 then
                    if totalOut + written > maxOut then
                        err <- Some "Decompressed response exceeds MaxResponseBytes"
                    else
                        totalOut <- totalOut + written
                        match downstream.Push outSlab 0 written with
                        | Error e -> err <- Some e
                        | Ok () -> ()
                if err.IsNone then
                    match status with
                    | Done ->
                        if resetOnNextMember.IsSome then
                            awaitingNextMember <- true
                            if pos >= stop then
                                if isEof then finished <- true
                                keepGoing <- false
                        else
                            finished <- true
                            keepGoing <- false
                    | InvalidData ->
                        let msg = lastError ()
                        err <- Some (if msg.Length > 0 then msg else "Corrupt compressed response body")
                    | DestinationTooSmall ->
                        if consumed = 0 && written = 0 then
                            stalls <- stalls + 1
                            if stalls > 8 then err <- Some "Decompressor made no progress"
                        else stalls <- 0
                    | NeedMoreData ->
                        if pos >= stop then
                            if isEof then err <- Some "Truncated compressed response body"
                            else keepGoing <- false
                        elif consumed = 0 && written = 0 then
                            stalls <- stalls + 1
                            if stalls > 8 then err <- Some "Decompressor stalled on input"
                        else stalls <- 0
        match err with
        | Some e ->
            RbtBytes.zero outSlab 0 outSlab.Length
            Error e
        | None -> Ok ()

    { Push = fun src off len ->
          if len <= 0 then Ok ()
          else
              seenInput <- true
              pump src off len false
      Finish = fun () ->
          let res =
              if finished then Ok ()
              else pump Array.empty<byte> 0 0 true
          RbtBytes.zero outSlab 0 outSlab.Length
          match res with
          | Error e -> Error e
          | Ok () -> downstream.Finish () }

let private wrapDecompressStage (enc: string) (maxOut: int) (downstream: ChunkSink) : Result<ChunkSink, string> =
    let name = strToLower (strTrim enc)
    if name = "" || name = "identity" then
        let mutable totalOut = 0
        Ok { Push = fun src off len ->
                 if totalOut + len > maxOut then Error "Response body exceeds MaxResponseBytes"
                 else
                     totalOut <- totalOut + len
                     downstream.Push src off len
             Finish = downstream.Finish }
    elif name = "gzip" || name = "x-gzip" then
        let d = GzipDecoder(maxOut)
        Ok (makeStreamingDecoderStage
                (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol))
                (fun () -> d.LastError)
                (Some (fun () -> d.Reset()))
                maxOut
                downstream)
    elif name = "br" then
        let d = BrotliDecoder(maxOut)
        Ok (makeStreamingDecoderStage
                (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol))
                (fun () -> d.LastError)
                None
                maxOut
                downstream)
    elif name = "deflate" then
        // Lazy 2-byte RFC 1950 zlib vs RFC 1951 raw deflate probe without buffering whole body.
        let mutable inner : ChunkSink option = None
        let probe = Array.zeroCreate<byte> 2
        let mutable probeLen = 0
        let initInner (useZlib: bool) : ChunkSink =
            if useZlib then
                let zd = ZlibDecoder(maxOut)
                makeStreamingDecoderStage
                    (fun i io il o oo ol -> zd.Decompress(i, io, il, o, oo, ol))
                    (fun () -> zd.LastError)
                    None
                    maxOut
                    downstream
            else
                let dd = DeflateDecoder(maxOut)
                makeStreamingDecoderStage
                    (fun i io il o oo ol -> dd.Decompress(i, io, il, o, oo, ol))
                    (fun () -> dd.LastError)
                    None
                    maxOut
                    downstream
        Ok { Push = fun src off len ->
                 if len <= 0 then Ok ()
                 else
                     match inner with
                     | Some s -> s.Push src off len
                     | None ->
                         if probeLen = 0 then
                             if len >= 2 then
                                 let s = initInner (isZlibHeader src.[off] src.[off + 1])
                                 inner <- Some s
                                 s.Push src off len
                             else
                                 probe.[0] <- src.[off]
                                 probeLen <- 1
                                 Ok ()
                         else
                             let s = initInner (isZlibHeader probe.[0] src.[off])
                             inner <- Some s
                             let p0 = probe.[0]
                             probe.[0] <- 0uy
                             probeLen <- 0
                             match s.Push [| p0 |] 0 1 with
                             | Error e -> Error e
                             | Ok () -> s.Push src off len
             Finish = fun () ->
                 match inner with
                 | Some s -> s.Finish ()
                 | None ->
                     if probeLen = 0 then downstream.Finish ()
                     else
                         let s = initInner false
                         inner <- Some s
                         let p0 = probe.[0]
                         probe.[0] <- 0uy
                         probeLen <- 0
                         match s.Push [| p0 |] 0 1 with
                         | Error e -> Error e
                         | Ok () -> s.Finish () }
    else
        Error ("Unsupported Content-Encoding: " + name)

[<Literal>]
let private maxEncodingChainDepth = 3
[<Literal>]
let private maxEncodingTokens = 8

let private parseEncodings (headers: (string * string) list) : Result<string list, string> =
    let out = ResizeArray<string>()
    let mutable tokenCount = 0
    let mutable err : string option = None
    for (k, v) in headers do
        if err.IsNone && eqIgnoreCase k "Content-Encoding" then
            let mutable i = 0
            while err.IsNone && i <= v.Length do
                let comma = strIndexOf v ',' i
                let stop = if comma < 0 then v.Length else comma
                let part = strTrim (strSlice v i (stop - i))
                if part.Length > 0 then
                    tokenCount <- tokenCount + 1
                    if tokenCount > maxEncodingTokens then
                        err <- Some "Too many Content-Encoding tokens"
                    elif not (eqIgnoreCase part "identity") then
                        let lower = strToLower part
                        let canonical = if lower = "x-gzip" then "gzip" else lower
                        if canonical <> "gzip" && canonical <> "deflate" && canonical <> "br" then
                            err <- Some ("Unsupported Content-Encoding: " + part)
                        else
                            let mutable dup = false
                            for j = 0 to out.Count - 1 do
                                if out.[j] = canonical then dup <- true
                            if dup then
                                err <- Some ("Duplicate Content-Encoding: " + part)
                            elif out.Count >= maxEncodingChainDepth then
                                err <- Some "Content-Encoding chain depth exceeds maximum (3)"
                            else
                                out.Add(canonical)
                i <- if comma < 0 then v.Length + 1 else comma + 1
    match err with
    | Some e -> Error e
    | None ->
        // Keep wire-to-decoded order: last applied encoding is decoded first.
        Ok [ for k = out.Count - 1 downto 0 do yield out.[k] ]

let private buildDecompressPipeline (encs: string list) (maxOut: int) (finalSink: ChunkSink) : Result<ChunkSink, string> =
    // `encs` is [outermost; ...; innermost]. Wrap from innermost to outermost so outermost runs first.
    let rec wrapAll (revEncs: string list) (sink: ChunkSink) =
        match revEncs with
        | [] -> Ok sink
        | enc :: rest ->
            match wrapDecompressStage enc maxOut sink with
            | Error e -> Error e
            | Ok wrapped -> wrapAll rest wrapped
    wrapAll (List.rev encs) finalSink

// ---------------------------------------------------------------------------
// HTTP/1.1 client with strict redirects
// ---------------------------------------------------------------------------

let private isSyncRedirectStatus (status: int) : bool =
    status = 301 || status = 302 || status = 303 || status = 307 || status = 308

let private stripHeadersForRedirect (headers: (string * string) list) (crossOrigin: bool) (dropBody: bool) : (string * string) list =
    headers
    |> List.filter (fun (k, _) ->
        if eqIgnoreCase k "Host" then false
        elif crossOrigin && (eqIgnoreCase k "Authorization" || eqIgnoreCase k "Proxy-Authorization" || eqIgnoreCase k "Cookie") then false
        elif dropBody && (eqIgnoreCase k "Content-Type" || eqIgnoreCase k "Content-Length" || eqIgnoreCase k "Transfer-Encoding") then false
        else true)

let private fetchCore (connector: SyncConnector) (req: SyncRequest) (streamSink: (byte[] -> int -> int -> Result<unit, string>) option) : Result<SyncResponse, string> =
    if req.MaxResponseBytes < 0 then Error "Negative MaxResponseBytes"
    elif req.MaxRedirects < 0 then Error "Negative MaxRedirects"
    else
        match parseUrl req.Url with
        | Error e -> Error e
        | Ok startUrl ->
            let mutable curUrl = startUrl
            let mutable curMethod = strToUpper (strTrim req.Method)
            if curMethod.Length = 0 then curMethod <- "GET"
            let mutable curHeaders = req.Headers
            let mutable curBody = req.Body
            let mutable redirects = 0
            let mutable result : Result<SyncResponse, string> option = None

            while result.IsNone do
                match connector curUrl.Host curUrl.Port (curUrl.Scheme = "https") req.TimeoutMs with
                | Error e -> result <- Some (Error e)
                | Ok transport ->
                    let rx = new SlabBuffer(16384)
                    let outcome =
                        try
                            match sendRequest transport curMethod curUrl curHeaders curBody with
                            | Error e -> Error e
                            | Ok () ->
                                    let mutable headRes = readHead transport rx
                                    let mutable interimCount = 0
                                    while (match headRes with
                                           | Ok h when h.Status >= 100 && h.Status < 200 && h.Status <> 101 && interimCount < 4 ->
                                               disposeHeaders h.RawHeaders
                                               true
                                           | _ -> false) do
                                        interimCount <- interimCount + 1
                                        headRes <- readHead transport rx
                                    match headRes with
                                    | Error e -> Error e
                                    | Ok head ->
                                        try
                                            let parsedMethod = HttpMethod.Parse curMethod
                                            match Http1Core.validateAndClassify parsedMethod head.Status head.VersionMinor head.RawHeaders with
                                            | Error e -> Error e
                                            | Ok (framing, _) ->
                                                if isSyncRedirectStatus head.Status && (findHeader head.Headers "Location").IsSome then
                                                    Ok (Choice1Of2 (head.Status, head.Headers))
                                                else
                                                    match parseEncodings head.Headers with
                                                    | Error e -> Error e
                                                    | Ok encs ->
                                                        let hasEnc = not (List.isEmpty encs)
                                                        let maxWire =
                                                            if hasEnc then
                                                                let cap = req.MaxResponseBytes + 65536
                                                                if cap < req.MaxResponseBytes then Int32.MaxValue else max cap req.MaxResponseBytes
                                                            else req.MaxResponseBytes
                                                        match streamSink with
                                                        | Some onChunk ->
                                                            let mutable totalDelivered = 0
                                                            let leafSink =
                                                                { Push = fun src off len ->
                                                                      if totalDelivered + len > req.MaxResponseBytes then
                                                                          Error "Response body exceeds MaxResponseBytes"
                                                                      else
                                                                          totalDelivered <- totalDelivered + len
                                                                          onChunk src off len
                                                                  Finish = fun () -> Ok () }
                                                            match buildDecompressPipeline encs req.MaxResponseBytes leafSink with
                                                            | Error e -> Error e
                                                            | Ok pipeSink ->
                                                                match streamBodyIntoSink transport rx framing maxWire pipeSink with
                                                                | Error e -> Error e
                                                                | Ok () ->
                                                                    Ok (Choice2Of2 { Status = head.Status; Reason = head.Reason; FinalUrl = formatUrl curUrl; Headers = head.Headers; Body = Array.empty<byte> })
                                                        | None ->
                                                            if not hasEnc then
                                                                match framing with
                                                                | FrameContentLength expected ->
                                                                    match readContentLengthDirect transport rx expected maxWire with
                                                                    | Error e -> Error e
                                                                    | Ok body ->
                                                                        Ok (Choice2Of2 { Status = head.Status; Reason = head.Reason; FinalUrl = formatUrl curUrl; Headers = head.Headers; Body = body })
                                                                | _ ->
                                                                    let collector = ChunkCollector()
                                                                    let leafSink =
                                                                        { Push = fun src off len ->
                                                                              collector.WriteBytes(src, off, len)
                                                                              Ok ()
                                                                          Finish = fun () -> Ok () }
                                                                    match streamBodyIntoSink transport rx framing maxWire leafSink with
                                                                    | Error e ->
                                                                        collector.ClearSensitive()
                                                                        Error e
                                                                    | Ok () ->
                                                                        Ok (Choice2Of2 { Status = head.Status; Reason = head.Reason; FinalUrl = formatUrl curUrl; Headers = head.Headers; Body = collector.ToArray() })
                                                            else
                                                                let collector = ChunkCollector()
                                                                let leafSink =
                                                                    { Push = fun src off len ->
                                                                          collector.WriteBytes(src, off, len)
                                                                          Ok ()
                                                                      Finish = fun () -> Ok () }
                                                                match buildDecompressPipeline encs req.MaxResponseBytes leafSink with
                                                                | Error e -> Error e
                                                                | Ok pipeSink ->
                                                                    match streamBodyIntoSink transport rx framing maxWire pipeSink with
                                                                    | Error e ->
                                                                        collector.ClearSensitive()
                                                                        Error e
                                                                    | Ok () ->
                                                                        Ok (Choice2Of2 { Status = head.Status; Reason = head.Reason; FinalUrl = formatUrl curUrl; Headers = head.Headers; Body = collector.ToArray() })
                                        finally
                                            disposeHeaders head.RawHeaders
                        finally
                            disposeSlab rx
                            transport.Close ()

                    match outcome with
                    | Error e -> result <- Some (Error e)
                    | Ok (Choice2Of2 resp) -> result <- Some (Ok resp)
                    | Ok (Choice1Of2 (status, hdrs)) ->
                        if redirects >= req.MaxRedirects then
                            result <- Some (Error "Too many redirects")
                        else
                            let loc = Option.defaultValue "" (findHeader hdrs "Location")
                            match resolveRedirectUrl curUrl loc with
                            | Error e -> result <- Some (Error e)
                            | Ok nextUrl ->
                                let crossOrigin = not (isSameOrigin curUrl nextUrl)
                                let toGet = (status = 303 && curMethod <> "HEAD") || ((status = 301 || status = 302) && curMethod = "POST")
                                if toGet then
                                    curMethod <- "GET"
                                    curBody <- None
                                curHeaders <- stripHeadersForRedirect curHeaders crossOrigin toGet
                                curUrl <- nextUrl
                                redirects <- redirects + 1
            result.Value

let fetchWith (connector: SyncConnector) (req: SyncRequest) : Result<SyncResponse, string> =
    fetchCore connector req None

/// Rbt.Pipe-style streaming fetch: pipes framed & decompressed body chunks
/// directly to `onChunk` with zero intermediate bounce or whole-body accumulation.
let fetchStreamWith (connector: SyncConnector) (req: SyncRequest) (onChunk: byte[] -> int -> int -> Result<unit, string>) : Result<SyncResponse, string> =
    fetchCore connector req (Some onChunk)

// ---------------------------------------------------------------------------
// RFC 6455 WebSocket client
// ---------------------------------------------------------------------------

type SyncWsClient =
    { Transport: SyncTransport
      RxBuf: SlabBuffer
      Scratch: byte[]
      RandBytes: int -> byte[]
      NegotiatedProtocol: string option
      mutable Closed: bool }

let wsConnectWithRng
    (connector: SyncConnector)
    (randBytes: int -> byte[])
    (url: string)
    (extraHeaders: (string * string) list)
    (subprotocols: string list)
    (timeoutMs: int)
    : Result<SyncWsClient, string> =
    match parseUrlWithSchemes url true with
    | Error e -> Error e
    | Ok target ->
        let nonce = randBytes 16
        if nonce.Length <> 16 then Error "WebSocket RNG must return 16 bytes"
        else
            let secKey = base64Encode nonce
            let expectedAccept = computeWsAccept secKey
            let reqBuf = new SlabBuffer(512)
            let upgradeReqRes =
                try
                    match WebSocketCore.writeUpgradeRequest target.PathAndQuery target.Authority secKey subprotocols extraHeaders reqBuf with
                    | Error e -> Error e
                    | Ok cleanProtos -> Ok (cleanProtos, sliceBytes reqBuf.RawBuffer reqBuf.ReadOffset reqBuf.ReadableLength)
                finally
                    disposeSlab reqBuf
            match upgradeReqRes with
            | Error e -> Error e
            | Ok (cleanProtos, wireReq) ->
                match connector target.Host target.Port (target.Scheme = "https") timeoutMs with
                | Error e -> Error e
                | Ok transport ->
                    let rx = new SlabBuffer(16384)
                    let res =
                        match writeAll transport wireReq 0 wireReq.Length with
                        | Error e -> Error e
                        | Ok () ->
                            match readHead transport rx with
                            | Error e -> Error e
                            | Ok head ->
                                try
                                    let reasonView = ByteView(ReadOnlyMemory<byte>(strToAsciiBytes head.Reason))
                                    match WebSocketCore.validateUpgradeResponse head.Status reasonView head.RawHeaders expectedAccept cleanProtos with
                                    | Error e -> Error e
                                    | Ok neg ->
                                        Ok { Transport = transport; RxBuf = rx; Scratch = Array.empty<byte>; RandBytes = randBytes; NegotiatedProtocol = neg; Closed = false }
                                finally
                                    disposeHeaders head.RawHeaders
                    match res with
                    | Ok client -> Ok client
                    | Error e ->
                        disposeSlab rx
                        transport.Close ()
                        Error e

let wsConnectWith
    (connector: SyncConnector)
    (randBytes: int -> byte[])
    (url: string)
    (extraHeaders: (string * string) list)
    (subprotocols: string list)
    (timeoutMs: int)
    : Result<SyncWsClient, string> =
    wsConnectWithRng connector randBytes url extraHeaders subprotocols timeoutMs

let wsSend (ws: SyncWsClient) (msg: SyncWsMessage) : Result<unit, string> =
    if ws.Closed then Error "WebSocket is closed"
    else
        let mask = ws.RandBytes 4
        if mask.Length <> 4 then Error "WebSocket RNG must return 4 bytes"
        else
            let frameRes =
                match msg with
                | WsText text ->
                    let payload = TextEncoding.encodeUtf8 text
                    Ok (WebSocketCore.encodeFrameBytes 0x1uy true mask payload 0 payload.Length)
                | WsBinary data ->
                    Ok (WebSocketCore.encodeFrameBytes 0x2uy true mask data 0 data.Length)
                | WsPing data ->
                    if data.Length > 125 then Error "WebSocket ping payload exceeds 125 bytes"
                    else Ok (WebSocketCore.encodeFrameBytes 0x9uy true mask data 0 data.Length)
                | WsPong data ->
                    if data.Length > 125 then Error "WebSocket pong payload exceeds 125 bytes"
                    else Ok (WebSocketCore.encodeFrameBytes 0xAuy true mask data 0 data.Length)
                | WsClose(code, reason) ->
                    let payload = WebSocketCore.buildClosePayload code reason
                    Ok (WebSocketCore.encodeFrameBytes 0x8uy true mask payload 0 payload.Length)
            match frameRes with
            | Error e -> Error e
            | Ok frame ->
                match writeAll ws.Transport frame 0 frame.Length with
                | Error e -> Error e
                | Ok () ->
                    match msg with
                    | WsClose _ -> ws.Closed <- true
                    | _ -> ()
                    Ok ()

let wsRecv (ws: SyncWsClient) : Result<SyncWsMessage, string> =
    let maxFrameBytes = 16777216
    let mutable fragOpcode : byte = 0uy
    let mutable fragActive = false
    let fragBuf = ChunkCollector()
    let mutable result : Result<SyncWsMessage, string> option = None

    while result.IsNone do
        match WebSocketCore.tryPeekFrameHeader ws.RxBuf.ReadableSpan true with
        | HeaderError msg -> result <- Some (Error msg)
        | NeedMoreHeader ->
            match recvInto ws.Transport ws.RxBuf with
            | Error e -> result <- Some (Error e)
            | Ok 0 -> result <- Some (Error "WebSocket connection closed unexpectedly")
            | Ok _ -> ()
        | HeaderOk hdr ->
            if hdr.PayloadLength > uint64 maxFrameBytes then
                result <- Some (Error "WebSocket frame exceeds maximum size")
            else
                let plen = int hdr.PayloadLength
                let totalNeed = hdr.HeaderLength + plen
                let isControl = (hdr.Opcode &&& 0x08uy) <> 0uy
                if isControl && (not hdr.Fin || plen > 125) then
                    result <- Some (Error "Invalid WebSocket control frame")
                else
                    let mutable haveAll = ws.RxBuf.ReadableLength >= totalNeed
                    while not haveAll && result.IsNone do
                        match recvInto ws.Transport ws.RxBuf with
                        | Error e -> result <- Some (Error e)
                        | Ok 0 -> result <- Some (Error "WebSocket frame truncated")
                        | Ok _ -> haveAll <- ws.RxBuf.ReadableLength >= totalNeed
                    if result.IsNone then
                        let payOff = ws.RxBuf.ReadOffset + hdr.HeaderLength
                        let buf = ws.RxBuf.RawBuffer
                        if hdr.Opcode = 0x8uy then
                            match WebSocketCore.parseClosePayload (ReadOnlySpan<byte>(buf, payOff, plen)) with
                            | Error e -> result <- Some (Error e)
                            | Ok (code, reason) ->
                                ws.RxBuf.Consume totalNeed
                                ws.Closed <- true
                                result <- Some (Ok (WsClose(code, reason)))
                        elif hdr.Opcode = 0x9uy then
                            let data = sliceBytes buf payOff plen
                            ws.RxBuf.Consume totalNeed
                            result <- Some (Ok (WsPing data))
                        elif hdr.Opcode = 0xAuy then
                            let data = sliceBytes buf payOff plen
                            ws.RxBuf.Consume totalNeed
                            result <- Some (Ok (WsPong data))
                        elif hdr.Opcode = 0x1uy || hdr.Opcode = 0x2uy then
                            if fragActive then
                                result <- Some (Error "Unexpected new data frame during fragmented message")
                            elif hdr.Fin then
                                let res =
                                    if hdr.Opcode = 0x1uy then
                                        match decodeUtf8Strict buf payOff plen with
                                        | Ok text -> Ok (WsText text)
                                        | Error e -> Error e
                                    else
                                        Ok (WsBinary (sliceBytes buf payOff plen))
                                ws.RxBuf.Consume totalNeed
                                result <- Some res
                            else
                                fragActive <- true
                                fragOpcode <- hdr.Opcode
                                fragBuf.WriteBytes(buf, payOff, plen)
                                ws.RxBuf.Consume totalNeed
                        elif hdr.Opcode = 0x0uy then
                            if not fragActive then
                                result <- Some (Error "Unexpected WebSocket continuation frame")
                            elif fragBuf.Length + plen > maxFrameBytes then
                                result <- Some (Error "Fragmented WebSocket message exceeds maximum size")
                            else
                                fragBuf.WriteBytes(buf, payOff, plen)
                                ws.RxBuf.Consume totalNeed
                                if hdr.Fin then
                                    let assembled = fragBuf.ToArray()
                                    if fragOpcode = 0x1uy then
                                        match decodeUtf8Strict assembled 0 assembled.Length with
                                        | Ok text -> result <- Some (Ok (WsText text))
                                        | Error e -> result <- Some (Error e)
                                    else
                                        result <- Some (Ok (WsBinary assembled))
                        else
                            result <- Some (Error "Unsupported WebSocket opcode")
    result.Value

let wsClose (ws: SyncWsClient) (code: uint16) (reason: string) : Result<unit, string> =
    let sendRes =
        if ws.Closed then Ok ()
        else wsSend ws (WsClose(code, reason))
    ws.Closed <- true
    disposeSlab ws.RxBuf
    ws.Transport.Close ()
    sendRes
