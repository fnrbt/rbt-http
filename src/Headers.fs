namespace Rbt.Http

open System
#if !RBT
open System.Buffers
#endif
open System.Runtime.CompilerServices

/// Pre-allocated ASCII byte literals for zero-allocation header lookups and writes.
module HeaderNames =
    let inline ContentLength () = "content-length"B
    let inline TransferEncoding () = "transfer-encoding"B
    let inline ContentEncoding () = "content-encoding"B
    let inline ContentType () = "content-type"B
    let inline Connection () = "connection"B
    let inline Location () = "location"B
    let inline SetCookie () = "set-cookie"B
    let inline Host () = "host"B
    let inline CacheControl () = "cache-control"B
    let inline ETag () = "etag"B
    let inline LastModified () = "last-modified"B
    let inline Expires () = "expires"B
    let inline Date () = "date"B
    let inline Authorization () = "authorization"B
    let inline ProxyAuthorization () = "proxy-authorization"B
    let inline Cookie () = "cookie"B
    let inline Upgrade () = "upgrade"B
    let inline SecWebSocketKey () = "sec-websocket-key"B
    let inline SecWebSocketAccept () = "sec-websocket-accept"B
    let inline SecWebSocketProtocol () = "sec-websocket-protocol"B
    let inline SecWebSocketVersion () = "sec-websocket-version"B
    let inline AcceptEncoding () = "accept-encoding"B

/// Non-owning (name, value) slice pair pointing into a HeaderBlock's rented slab.
[<Struct; IsReadOnly>]
type HeaderView =
    { Name: ByteView
      Value: ByteView }

/// Immutable zero-copy view over parsed HTTP headers backed by a single pooled
/// byte slab and a pooled HeaderView[]. Allocates strings only on explicit request.
type HeaderBlock internal (slab: byte[], slabOwned: bool, headers: HeaderView[], count: int) =
    let mutable disposed = false
    let mutable backing = slab
    let mutable entries = headers

    static member Empty = new HeaderBlock(Array.empty<byte>, false, Array.empty<HeaderView>, 0)

    member _.Count = count
    member _.Item(index: int) =
        if uint index >= uint count then raise (IndexOutOfRangeException())
        entries.[index]

    member _.TryGetFirst(name: ReadOnlySpan<byte>) : ByteView voption =
        let mutable i = 0
        let mutable found = ValueNone
        while found.IsNone && i < count do
            if entries.[i].Name.EqualsAsciiIgnoreCase(name) then
                found <- ValueSome entries.[i].Value
            i <- i + 1
        found

    member this.TryGetInt64(name: ReadOnlySpan<byte>) : int64 voption =
        match this.TryGetFirst(name) with
        | ValueSome v -> v.TryParseInt64()
        | ValueNone -> ValueNone

    member _.IterValues(name: ReadOnlySpan<byte>, action: ByteView -> unit) =
        for i in 0 .. count - 1 do
            if entries.[i].Name.EqualsAsciiIgnoreCase(name) then
                action entries.[i].Value

    member _.HasTokenIgnoreCase(name: ReadOnlySpan<byte>, token: ReadOnlySpan<byte>) : bool =
        let mutable found = false
        for i in 0 .. count - 1 do
            if not found && entries.[i].Name.EqualsAsciiIgnoreCase(name) then
                let mutable rem = entries.[i].Value
                let mutable keep = true
                while keep && not found do
                    let comma = rem.IndexOf(byte ',')
                    let part = (if comma >= 0 then rem.Slice(0, comma) else rem).TrimOws()
                    if part.EqualsAsciiIgnoreCase(token) then
                        found <- true
                    elif comma >= 0 then
                        rem <- rem.Slice(comma + 1)
                    else
                        keep <- false
        found

    member this.TryGetMediaType() : string option =
        match this.TryGetFirst(HeaderNames.ContentType()) with
        | ValueNone -> None
        | ValueSome v ->
            let semi = v.IndexOf(byte ';')
            let mt = (if semi >= 0 then v.Slice(0, semi) else v).TrimOws()
            if mt.IsEmpty then None
#if RBT
            else
                let s = mt.ToAsciiString()
                let chars = Array.zeroCreate<char> s.Length
                for i = 0 to s.Length - 1 do
                    let c = s.[i]
                    chars.[i] <- if c >= 'A' && c <= 'Z' then char (int c + 32) else c
                Some (String(chars))
#else
            else Some (mt.ToAsciiString().ToLowerInvariant())
#endif

    member this.TryGetString(name: ReadOnlySpan<byte>) : string option =
        match this.TryGetFirst(name) with
        | ValueSome v -> Some (v.ToAsciiString())
        | ValueNone -> None

    member _.GetStrings(name: ReadOnlySpan<byte>) : string list =
        let acc = ResizeArray<string>()
        for i in 0 .. count - 1 do
            if entries.[i].Name.EqualsAsciiIgnoreCase(name) then
                acc.Add(entries.[i].Value.ToAsciiString())
        [ for i in 0 .. acc.Count - 1 -> acc.[i] ]

    member _.ToPairs() : (string * string) list =
        [ for i in 0 .. count - 1 -> entries.[i].Name.ToAsciiString(), entries.[i].Value.ToAsciiString() ]

    member _.ClearSensitive() =
        if slabOwned && backing.Length > 0 then
            RbtBytes.zero backing 0 backing.Length

#if !RBT
    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                let s = backing
                let e = entries
                backing <- Array.empty<byte>
                entries <- Array.empty<HeaderView>
                if slabOwned && s.Length > 0 then
                    RbtBytes.zero s 0 s.Length
                    ArrayPool<byte>.Shared.Return(s, false)
                if e.Length > 0 then
                    ArrayPool<HeaderView>.Shared.Return(e, true)
#endif

/// Result of attempting to parse an HTTP/1.x response status line + header block.
type ParseHeadResult =
    | NeedMore
    | Complete of status: int * reason: ByteView * versionMinor: int * headers: HeaderBlock * consumed: int
    | Malformed of string

/// Strict, zero-copy HTTP/1.x response parser (RFC 9112).
module HttpParser =
    let private isTokenChar (b: byte) =
        (b >= 0x30uy && b <= 0x39uy) || // 0-9
        (b >= 0x41uy && b <= 0x5Auy) || // A-Z
        (b >= 0x61uy && b <= 0x7Auy) || // a-z
        b = byte '!' || b = byte '#' || b = byte '$' || b = byte '%' || b = byte '&' ||
        b = byte '\'' || b = byte '*' || b = byte '+' || b = byte '-' || b = byte '.' ||
        b = byte '^' || b = byte '_' || b = byte '`' || b = byte '|' || b = byte '~'

    let private findHeaderEnd (sp: ReadOnlySpan<byte>) (maxHeaderBytes: int) : struct (int * bool) =
        // Returns (endOffsetExclusiveOfCrlfCrlf, overflowed). -2 means bare LF rejected.
        let limit = min sp.Length maxHeaderBytes
        let mutable i = 0
        let mutable found = -1
        let mutable bareLf = false
        while found < 0 && not bareLf && i < limit do
            if sp.[i] = 0x0Auy && (i = 0 || sp.[i - 1] <> 0x0Duy) then
                bareLf <- true
            elif i + 3 < limit && sp.[i] = 0x0Duy && sp.[i + 1] = 0x0Auy && sp.[i + 2] = 0x0Duy && sp.[i + 3] = 0x0Auy then
                found <- i + 4
            else
                i <- i + 1
        if bareLf then struct (-2, false)
        elif found >= 0 then struct (found, false)
        elif sp.Length >= maxHeaderBytes then struct (-1, true)
        else struct (-1, false)

    let private tryFindCrlf (sp: ReadOnlySpan<byte>) (start: int) (endExclusive: int) : int =
        let mutable i = start
        let mutable found = -1
        while found < 0 && i + 1 < endExclusive do
            if sp.[i] = 0x0Duy && sp.[i + 1] = 0x0Auy then
                found <- i
            elif sp.[i] = 0x0Auy then
                found <- -2 // bare LF rejected
            else
                i <- i + 1
        found

    /// Parse HTTP/1.x response head from `buf`. On Complete, ONLY the header
    /// bytes are copied into the returned HeaderBlock's pooled slab and consumed
    /// from `buf`, leaving any pipelined/initial body bytes untouched in place.
    let tryParseResponseHead (buf: SlabBuffer) (maxHeaderBytes: int) (maxHeaders: int) : ParseHeadResult =
        let sp = buf.ReadableSpan
        if sp.Length < 4 then
            NeedMore
        else
            let struct (headEnd, overflow) = findHeaderEnd sp maxHeaderBytes
            if headEnd = -2 then
                Malformed "Bare LF in HTTP response headers"
            elif overflow then
                Malformed "HTTP response header block exceeds maximum size"
            elif headEnd < 0 then
                // Handle empty-header edge case: status line + \r\n\r\n checked above.
                NeedMore
            else
                let lineEnd = tryFindCrlf sp 0 headEnd
                if lineEnd < 0 || lineEnd < 12 then
                    Malformed "Malformed HTTP status line"
                elif sp.[0] <> byte 'H' || sp.[1] <> byte 'T' || sp.[2] <> byte 'T' || sp.[3] <> byte 'P'
                     || sp.[4] <> byte '/' || sp.[5] <> byte '1' || sp.[6] <> byte '.'
                     || (sp.[7] <> byte '0' && sp.[7] <> byte '1')
                     || sp.[8] <> byte ' ' then
                    Malformed "Unsupported HTTP version in response"
                elif sp.[9] < byte '0' || sp.[9] > byte '9'
                     || sp.[10] < byte '0' || sp.[10] > byte '9'
                     || sp.[11] < byte '0' || sp.[11] > byte '9'
                     || (lineEnd > 12 && sp.[12] <> byte ' ') then
                    Malformed "Malformed HTTP status code"
                else
                    let versionMinor = int (sp.[7] - byte '0')
                    let status =
                        int (sp.[9] - byte '0') * 100 +
                        int (sp.[10] - byte '0') * 10 +
                        int (sp.[11] - byte '0')
                    let reasonStart = if lineEnd > 12 then 13 else 12
                    let reasonLen = max 0 (lineEnd - reasonStart)

                    // Copy only the header prefix into a pooled slab so body bytes stay in `buf`.
#if RBT
                    let slab = Array.zeroCreate<byte> headEnd
                    for k = 0 to headEnd - 1 do
                        slab.[k] <- sp.[k]
                    let slabMem = ReadOnlyMemory<byte>(slab, 0, headEnd)
                    let reason = ByteView(slabMem.Slice(reasonStart, reasonLen))
                    let entries = Array.zeroCreate<HeaderView> (max 16 (min maxHeaders 64))
#else
                    let slab = ArrayPool<byte>.Shared.Rent(headEnd)
                    sp.Slice(0, headEnd).CopyTo(Span<byte>(slab, 0, headEnd))
                    let slabMem = ReadOnlyMemory<byte>(slab, 0, headEnd)
                    let reason = ByteView(slabMem.Slice(reasonStart, reasonLen))
                    let entries = ArrayPool<HeaderView>.Shared.Rent(max 16 (min maxHeaders 64))
#endif
                    let mutable arr = entries
                    let mutable count = 0
                    let mutable pos = lineEnd + 2
                    let mutable err : string option = None

                    while err.IsNone && pos < headEnd - 2 do
                        let nl = tryFindCrlf sp pos headEnd
                        if nl < 0 then
                            err <- Some "Malformed header line terminator"
                        elif nl = pos then
                            pos <- headEnd
                        elif sp.[pos] = 0x20uy || sp.[pos] = 0x09uy then
                            err <- Some "Obsolete header line folding is not allowed"
                        else
                            let mutable colon = -1
                            let mutable j = pos
                            while colon < 0 && j < nl do
                                let b = sp.[j]
                                if b = byte ':' then
                                    colon <- j
                                elif not (isTokenChar b) then
                                    err <- Some "Invalid character in header field name"
                                    colon <- -2
                                else
                                    j <- j + 1
                            if err.IsNone then
                                if colon <= pos then
                                    err <- Some "Empty or missing header field name"
                                elif count >= maxHeaders then
                                    err <- Some "Too many HTTP response headers"
                                else
                                    if count = arr.Length then
#if RBT
                                        let grown = Array.zeroCreate<HeaderView> (arr.Length * 2)
                                        for k = 0 to count - 1 do grown.[k] <- arr.[k]
                                        arr <- grown
#else
                                        let grown = ArrayPool<HeaderView>.Shared.Rent(arr.Length * 2)
                                        Array.Copy(arr, 0, grown, 0, count)
                                        ArrayPool<HeaderView>.Shared.Return(arr, true)
                                        arr <- grown
#endif
                                    let nameView = ByteView(slabMem.Slice(pos, colon - pos))
                                    let rawVal = ByteView(slabMem.Slice(colon + 1, nl - (colon + 1)))
                                    let valView = rawVal.TrimOws()
                                    // Reject NUL/CR/LF inside header value.
                                    let vs = valView.Span
                                    for k in 0 .. vs.Length - 1 do
                                        if vs.[k] = 0x00uy || vs.[k] = 0x0Duy || vs.[k] = 0x0Auy then
                                            err <- Some "Control character in header value"
                                    arr.[count] <- { Name = nameView; Value = valView }
                                    count <- count + 1
                                    pos <- nl + 2

                    match err with
                    | Some msg ->
#if !RBT
                        RbtBytes.zero slab 0 slab.Length
                        ArrayPool<byte>.Shared.Return(slab, false)
                        ArrayPool<HeaderView>.Shared.Return(arr, true)
#else
                        RbtBytes.zero slab 0 slab.Length
#endif
                        Malformed msg
                    | None ->
                        buf.Consume(headEnd)
                        Complete(status, reason, versionMinor, new HeaderBlock(slab, true, arr, count), headEnd)

/// Zero-allocation HTTP/1.1 request header writer directly into an IBufferWriter<byte> (or SlabBuffer under RBT).
module HeaderWriter =
#if RBT
    let writeRequestLine (methodName: string) (target: string) (dest: SlabBuffer) : Result<unit, string> =
        if isNull methodName || methodName.Length = 0 || not (TextEncoding.writeToken methodName dest) then
            Error "Invalid HTTP method"
        else
            TextEncoding.writeLiteral " "B dest
            if isNull target || target.Length = 0 || not (TextEncoding.writeRequestTarget target dest) then
                Error "Invalid HTTP request target"
            else
                TextEncoding.writeLiteral " HTTP/1.1\r\n"B dest
                Ok ()

    let writeHeader (name: string) (value: string) (dest: SlabBuffer) : Result<unit, string> =
        if isNull name || name.Length = 0 || not (TextEncoding.writeToken name dest) then
            Error ("Invalid header name: " + name)
        else
            TextEncoding.writeLiteral ": "B dest
            if not (TextEncoding.writeAscii value true dest) then
                Error ("Invalid header value for " + name)
            else
                TextEncoding.writeLiteral "\r\n"B dest
                Ok ()

    let writeHeaderLiteral (name: ReadOnlySpan<byte>) (value: string) (dest: SlabBuffer) : Result<unit, string> =
        TextEncoding.writeLiteral name dest
        TextEncoding.writeLiteral ": "B dest
        if not (TextEncoding.writeAscii value true dest) then
            Error "Invalid header value"
        else
            TextEncoding.writeLiteral "\r\n"B dest
            Ok ()

    let writeHeaderPairLiteral (name: ReadOnlySpan<byte>) (value: ReadOnlySpan<byte>) (dest: SlabBuffer) =
        TextEncoding.writeLiteral name dest
        TextEncoding.writeLiteral ": "B dest
        TextEncoding.writeLiteral value dest
        TextEncoding.writeLiteral "\r\n"B dest

    let writeEndOfHeaders (dest: SlabBuffer) =
        TextEncoding.writeLiteral "\r\n"B dest
#else
    let writeRequestLine (methodName: string) (target: string) (dest: IBufferWriter<byte>) : Result<unit, string> =
        if String.IsNullOrEmpty methodName || not (TextEncoding.writeToken methodName dest) then
            Error "Invalid HTTP method"
        else
            TextEncoding.writeLiteral " "B dest
            if String.IsNullOrEmpty target || not (TextEncoding.writeRequestTarget target dest) then
                Error "Invalid HTTP request target"
            else
                TextEncoding.writeLiteral " HTTP/1.1\r\n"B dest
                Ok ()

    let writeHeader (name: string) (value: string) (dest: IBufferWriter<byte>) : Result<unit, string> =
        if String.IsNullOrEmpty name || not (TextEncoding.writeToken name dest) then
            Error ("Invalid header name: " + name)
        else
            TextEncoding.writeLiteral ": "B dest
            if not (TextEncoding.writeAscii value true dest) then
                Error ("Invalid header value for " + name)
            else
                TextEncoding.writeLiteral "\r\n"B dest
                Ok ()

    let writeHeaderLiteral (name: ReadOnlySpan<byte>) (value: string) (dest: IBufferWriter<byte>) : Result<unit, string> =
        TextEncoding.writeLiteral name dest
        TextEncoding.writeLiteral ": "B dest
        if not (TextEncoding.writeAscii value true dest) then
            Error "Invalid header value"
        else
            TextEncoding.writeLiteral "\r\n"B dest
            Ok ()

    let writeHeaderPairLiteral (name: ReadOnlySpan<byte>) (value: ReadOnlySpan<byte>) (dest: IBufferWriter<byte>) =
        TextEncoding.writeLiteral name dest
        TextEncoding.writeLiteral ": "B dest
        TextEncoding.writeLiteral value dest
        TextEncoding.writeLiteral "\r\n"B dest

    let writeEndOfHeaders (dest: IBufferWriter<byte>) =
        TextEncoding.writeLiteral "\r\n"B dest
#endif
