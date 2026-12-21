/// Zero-copy streaming character encoding, decoding, and RFC 3629 UTF-8 validation.
module Rbt.Http.TextEncoding

open System
open System.Buffers
open System.Text

let private utf8NoBom = UTF8Encoding(false, false)
let private latin1 = Encoding.Latin1

let utf8ByteCount (text: string) : int =
    if String.IsNullOrEmpty text then 0
    else Encoding.UTF8.GetByteCount(text)

/// Write ASCII text directly into `dest`, validating no CTL (< 0x20 except optional tab)
/// or DEL (0x7F) or non-ASCII bytes appear. Returns false if any character is rejected.
let writeAscii (text: string) (allowTab: bool) (dest: IBufferWriter<byte>) : bool =
    if String.IsNullOrEmpty text then true
    else
        let n = text.Length
        let dst = dest.GetSpan(n)
        let mutable ok = true
        let mutable i = 0
        while ok && i < n do
            let c = text.[i]
            let code = int c
            if code > 0x7F || code = 0x7F || (code < 0x20 && not (allowTab && code = 0x09)) then
                ok <- false
            else
                dst.[i] <- byte code
                i <- i + 1
        if ok then dest.Advance(n)
        ok

/// Write an ASCII byte literal directly into `dest`.
let inline writeLiteral (bytes: ReadOnlySpan<byte>) (dest: IBufferWriter<byte>) =
    let dst = dest.GetSpan(bytes.Length)
    bytes.CopyTo(dst)
    dest.Advance(bytes.Length)

/// Write a non-negative integer as ASCII decimal directly into `dest`.
let writeInt (value: int) (dest: IBufferWriter<byte>) =
    let mutable written = 0
    if System.Buffers.Text.Utf8Formatter.TryFormat(value, dest.GetSpan(16), &written) then
        dest.Advance(written)
    else
        let s = string value
        writeAscii s false dest |> ignore

/// Stream-encode UTF-16 chars directly into `dest` as UTF-8 without allocating an intermediate byte[].
let writeUtf8 (text: ReadOnlySpan<char>) (dest: IBufferWriter<byte>) : int =
    if text.IsEmpty then 0
    else
        let encoder = Encoding.UTF8.GetEncoder()
        let mutable remaining = text
        let mutable totalWritten = 0
        let mutable completed = false
        while not completed do
            let dst = dest.GetSpan(max 64 (min 4096 (remaining.Length * 3)))
            let mutable charsUsed = 0
            let mutable bytesUsed = 0
            let mutable isComplete = false
            encoder.Convert(remaining, dst, true, &charsUsed, &bytesUsed, &isComplete)
            if bytesUsed > 0 then
                dest.Advance(bytesUsed)
                totalWritten <- totalWritten + bytesUsed
            remaining <- remaining.Slice(charsUsed)
            completed <- isComplete && remaining.IsEmpty
        totalWritten

let private lookupEncodingByCharset (charset: ByteView) : Encoding voption =
    let c = charset.TrimOws()
    if c.IsEmpty then ValueNone
    elif c.EqualsAsciiIgnoreCase("utf-8"B) || c.EqualsAsciiIgnoreCase("utf8"B) then ValueSome (utf8NoBom :> Encoding)
    elif c.EqualsAsciiIgnoreCase("us-ascii"B) || c.EqualsAsciiIgnoreCase("ascii"B) then ValueSome Encoding.ASCII
    elif c.EqualsAsciiIgnoreCase("iso-8859-1"B) || c.EqualsAsciiIgnoreCase("latin1"B)
         || c.EqualsAsciiIgnoreCase("latin-1"B) || c.EqualsAsciiIgnoreCase("windows-1252"B)
         || c.EqualsAsciiIgnoreCase("cp1252"B) then ValueSome latin1
    elif c.EqualsAsciiIgnoreCase("utf-16le"B) || c.EqualsAsciiIgnoreCase("utf-16"B) then ValueSome Encoding.Unicode
    elif c.EqualsAsciiIgnoreCase("utf-16be"B) then ValueSome Encoding.BigEndianUnicode
    else ValueNone

let private extractCharsetParam (contentType: ByteView) : ByteView voption =
    let sp = contentType.Span
    let mutable pos = sp.IndexOf(byte ';')
    let mutable result = ValueNone
    while pos >= 0 && result.IsNone do
        let rest = contentType.Slice(pos + 1)
        let semi = rest.IndexOf(byte ';')
        let part = (if semi >= 0 then rest.Slice(0, semi) else rest).TrimOws()
        let eq = part.IndexOf(byte '=')
        if eq > 0 then
            let key = part.Slice(0, eq).TrimOws()
            if key.EqualsAsciiIgnoreCase("charset"B) then
                let mutable v = part.Slice(eq + 1).TrimOws()
                if v.Length >= 2 && v.Span.[0] = byte '"' && v.Span.[v.Length - 1] = byte '"' then
                    v <- v.Slice(1, v.Length - 2)
                result <- ValueSome v
        pos <- if semi >= 0 then pos + 1 + semi else -1
    result

/// Resolve response text encoding and BOM byte count to skip without allocating strings.
let resolveEncoding (contentType: ByteView voption) (leadingBytes: ReadOnlySpan<byte>) : struct (Encoding * int) =
    if leadingBytes.Length >= 3 && leadingBytes.[0] = 0xEFuy && leadingBytes.[1] = 0xBBuy && leadingBytes.[2] = 0xBFuy then
        struct (utf8NoBom :> Encoding, 3)
    elif leadingBytes.Length >= 2 && leadingBytes.[0] = 0xFFuy && leadingBytes.[1] = 0xFEuy then
        struct (Encoding.Unicode, 2)
    elif leadingBytes.Length >= 2 && leadingBytes.[0] = 0xFEuy && leadingBytes.[1] = 0xFFuy then
        struct (Encoding.BigEndianUnicode, 2)
    else
        match contentType with
        | ValueSome ct ->
            match extractCharsetParam ct |> ValueOption.bind lookupEncodingByCharset with
            | ValueSome enc -> struct (enc, 0)
            | ValueNone -> struct (utf8NoBom :> Encoding, 0)
        | ValueNone -> struct (utf8NoBom :> Encoding, 0)

/// Streaming decoder over ReadOnlyMemory<byte> chunks backed by a pooled char[].
/// Avoids buffering an entire raw response byte[] before decoding text.
[<AllowNullLiteral>]
type IncrementalTextDecoder(encoding: Encoding) =
    let decoder = encoding.GetDecoder()
    let mutable charBuf = ArrayPool<char>.Shared.Rent(4096)
    let mutable disposed = false

    let ensureCharCap (needed: int) =
        if charBuf.Length < needed then
            let mutable nextSize = charBuf.Length * 2
            while nextSize < needed do nextSize <- nextSize * 2
            let old = charBuf
            charBuf <- ArrayPool<char>.Shared.Rent(nextSize)
            ArrayPool<char>.Shared.Return(old)

    member _.DecodeChunk(bytes: ReadOnlySpan<byte>, flush: bool, emit: ReadOnlyMemory<char> -> unit) =
        let mutable rem = bytes
        let mutable doneChunk = false
        while not doneChunk do
            let maxChars = max 64 (min 16384 (decoder.GetCharCount(rem, flush)))
            ensureCharCap maxChars
            let mutable bytesUsed = 0
            let mutable charsUsed = 0
            let mutable completed = false
            decoder.Convert(rem, Span<char>(charBuf), flush, &bytesUsed, &charsUsed, &completed)
            if charsUsed > 0 then
                emit (ReadOnlyMemory<char>(charBuf, 0, charsUsed))
            rem <- rem.Slice(bytesUsed)
            doneChunk <- completed && rem.IsEmpty

    member _.DecodeChunkAsync(bytes: ReadOnlyMemory<byte>, flush: bool, emit: ReadOnlyMemory<char> -> Threading.Tasks.ValueTask) =
        task {
            let mutable offset = 0
            let mutable doneChunk = false
            while not doneChunk do
                let remLen = bytes.Length - offset
                let struct (bytesUsed, charsUsed, completed) =
                    let rem = bytes.Span.Slice(offset, remLen)
                    let maxChars = max 64 (min 16384 (decoder.GetCharCount(rem, flush)))
                    ensureCharCap maxChars
                    let mutable bu = 0
                    let mutable cu = 0
                    let mutable comp = false
                    decoder.Convert(rem, Span<char>(charBuf), flush, &bu, &cu, &comp)
                    struct (bu, cu, comp)
                if charsUsed > 0 then
                    do! (emit (ReadOnlyMemory<char>(charBuf, 0, charsUsed))).ConfigureAwait(false)
                offset <- offset + bytesUsed
                doneChunk <- completed && offset >= bytes.Length
        }

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                let old = charBuf
                charBuf <- Array.empty<char>
                if old.Length > 0 then
                    ArrayPool<char>.Shared.Return(old)

/// Incremental RFC 3629 UTF-8 validator (rejects overlong sequences, surrogates
/// U+D800..U+DFFF, and code points > U+10FFFF) usable across fragmented frames.
type Utf8StreamValidator() =
    let mutable remaining = 0
    let mutable codepoint = 0
    let mutable minCodepoint = 0

    member _.Reset() =
        remaining <- 0
        codepoint <- 0
        minCodepoint <- 0

    member _.IsAtBoundary = remaining = 0

    member _.Validate(bytes: ReadOnlySpan<byte>) : bool =
        let mutable i = 0
        let mutable ok = true
        while ok && i < bytes.Length do
            let b = int bytes.[i]
            if remaining = 0 then
                if b < 0x80 then
                    ()
                elif b >= 0xC2 && b <= 0xDF then
                    remaining <- 1
                    codepoint <- b &&& 0x1F
                    minCodepoint <- 0x80
                elif b >= 0xE0 && b <= 0xEF then
                    remaining <- 2
                    codepoint <- b &&& 0x0F
                    minCodepoint <- 0x800
                elif b >= 0xF0 && b <= 0xF4 then
                    remaining <- 3
                    codepoint <- b &&& 0x07
                    minCodepoint <- 0x10000
                else
                    ok <- false
            else
                if (b &&& 0xC0) <> 0x80 then
                    ok <- false
                else
                    codepoint <- (codepoint <<< 6) ||| (b &&& 0x3F)
                    remaining <- remaining - 1
                    if remaining = 0 then
                        if codepoint < minCodepoint || codepoint > 0x10FFFF || (codepoint >= 0xD800 && codepoint <= 0xDFFF) then
                            ok <- false
            i <- i + 1
        ok

    member this.ValidateFinal(bytes: ReadOnlySpan<byte>) : bool =
        this.Validate(bytes) && remaining = 0
