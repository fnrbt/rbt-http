namespace Rbt.Http

open System
#if !RBT
open System.Buffers
open System.Security.Cryptography
open System.Text
#endif
open System.Runtime.CompilerServices

module internal RbtBytes =
    let copy (src: byte[]) (srcOff: int) (dst: byte[]) (dstOff: int) (len: int) =
        if len > 0 then
#if RBT
            let mutable i = 0
            let limit8 = len - 7
            while i < limit8 do
                dst.[dstOff + i]     <- src.[srcOff + i]
                dst.[dstOff + i + 1] <- src.[srcOff + i + 1]
                dst.[dstOff + i + 2] <- src.[srcOff + i + 2]
                dst.[dstOff + i + 3] <- src.[srcOff + i + 3]
                dst.[dstOff + i + 4] <- src.[srcOff + i + 4]
                dst.[dstOff + i + 5] <- src.[srcOff + i + 5]
                dst.[dstOff + i + 6] <- src.[srcOff + i + 6]
                dst.[dstOff + i + 7] <- src.[srcOff + i + 7]
                i <- i + 8
            while i < len do
                dst.[dstOff + i] <- src.[srcOff + i]
                i <- i + 1
#else
            Buffer.BlockCopy(src, srcOff, dst, dstOff, len)
#endif

    let zero (buf: byte[]) (off: int) (len: int) =
        if len > 0 then
#if RBT
            let mutable i = 0
            let limit8 = len - 7
            while i < limit8 do
                buf.[off + i]     <- 0uy
                buf.[off + i + 1] <- 0uy
                buf.[off + i + 2] <- 0uy
                buf.[off + i + 3] <- 0uy
                buf.[off + i + 4] <- 0uy
                buf.[off + i + 5] <- 0uy
                buf.[off + i + 6] <- 0uy
                buf.[off + i + 7] <- 0uy
                i <- i + 8
            while i < len do
                buf.[off + i] <- 0uy
                i <- i + 1
#else
            CryptographicOperations.ZeroMemory(Span<byte>(buf, off, len))
#endif

    let decodeAscii (src: byte[]) (off: int) (len: int) : string =
        if len <= 0 then ""
        else
            let chars = Array.zeroCreate<char> len
            for i = 0 to len - 1 do
                chars.[i] <- char (int src.[off + i] &&& 0x7F)
            String(chars)

    /// Pure-F# UTF-8 decoder with U+FFFD replacement on malformed sequences.
    let decodeUtf8 (src: byte[]) (off: int) (len: int) : string =
        if len <= 0 then ""
        else
            let chars = ResizeArray<char>(len)
            let stop = off + len
            let mutable i = off
            while i < stop do
                let b0 = int src.[i]
                if b0 < 0x80 then
                    chars.Add(char b0)
                    i <- i + 1
                elif b0 >= 0xC2 && b0 <= 0xDF && i + 1 < stop then
                    let b1 = int src.[i + 1]
                    if (b1 &&& 0xC0) = 0x80 then
                        chars.Add(char (((b0 &&& 0x1F) <<< 6) ||| (b1 &&& 0x3F)))
                        i <- i + 2
                    else
                        chars.Add('\uFFFD')
                        i <- i + 1
                elif b0 >= 0xE0 && b0 <= 0xEF && i + 2 < stop then
                    let b1 = int src.[i + 1]
                    let b2 = int src.[i + 2]
                    if (b1 &&& 0xC0) = 0x80 && (b2 &&& 0xC0) = 0x80 then
                        let cp = ((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6) ||| (b2 &&& 0x3F)
                        if cp >= 0x800 && not (cp >= 0xD800 && cp <= 0xDFFF) then
                            chars.Add(char cp)
                            i <- i + 3
                        else
                            chars.Add('\uFFFD')
                            i <- i + 1
                    else
                        chars.Add('\uFFFD')
                        i <- i + 1
                elif b0 >= 0xF0 && b0 <= 0xF4 && i + 3 < stop then
                    let b1 = int src.[i + 1]
                    let b2 = int src.[i + 2]
                    let b3 = int src.[i + 3]
                    if (b1 &&& 0xC0) = 0x80 && (b2 &&& 0xC0) = 0x80 && (b3 &&& 0xC0) = 0x80 then
                        let cp = ((b0 &&& 0x07) <<< 18) ||| ((b1 &&& 0x3F) <<< 12) ||| ((b2 &&& 0x3F) <<< 6) ||| (b3 &&& 0x3F)
                        if cp >= 0x10000 && cp <= 0x10FFFF then
                            let u = cp - 0x10000
                            chars.Add(char (0xD800 + (u >>> 10)))
                            chars.Add(char (0xDC00 + (u &&& 0x3FF)))
                            i <- i + 4
                        else
                            chars.Add('\uFFFD')
                            i <- i + 1
                    else
                        chars.Add('\uFFFD')
                        i <- i + 1
                else
                    chars.Add('\uFFFD')
                    i <- i + 1
            let arr = Array.zeroCreate<char> chars.Count
            for j = 0 to chars.Count - 1 do
                arr.[j] <- chars.[j]
            String(arr)

/// Non-owning slice over a pooled or caller-owned byte buffer.
[<Struct; IsReadOnly>]
type ByteView(memory: ReadOnlyMemory<byte>) =
    member _.Memory = memory
    member inline this.Span = this.Memory.Span
    member inline this.Length = this.Memory.Length
    member inline this.IsEmpty = this.Memory.IsEmpty

    member inline this.Slice(start: int, length: int) =
        ByteView(this.Memory.Slice(start, length))

    member inline this.Slice(start: int) =
        ByteView(this.Memory.Slice(start))

    member _.IndexOf(value: byte) =
#if RBT
        let sp = memory.Span
        let mutable i = 0
        let mutable found = -1
        while found < 0 && i < sp.Length do
            if sp.[i] = value then found <- i
            i <- i + 1
        found
#else
        memory.Span.IndexOf(value)
#endif

    member _.TrimOws() =
        let sp = memory.Span
        let mutable s = 0
        let mutable e = sp.Length
        while s < e && (sp.[s] = 0x20uy || sp.[s] = 0x09uy) do
            s <- s + 1
        while e > s && (sp.[e - 1] = 0x20uy || sp.[e - 1] = 0x09uy) do
            e <- e - 1
        if s = 0 && e = sp.Length then ByteView(memory)
        else ByteView(memory.Slice(s, e - s))

    member _.EqualsAsciiIgnoreCase(other: ReadOnlySpan<byte>) =
        let sp = memory.Span
        if sp.Length <> other.Length then false
        else
            let mutable i = 0
            let mutable eq = true
            while eq && i < sp.Length do
                let mutable a = sp.[i]
                let mutable b = other.[i]
                if a >= 0x41uy && a <= 0x5Auy then a <- a + 32uy
                if b >= 0x41uy && b <= 0x5Auy then b <- b + 32uy
                if a <> b then eq <- false
                i <- i + 1
            eq

    member _.StartsWithAsciiIgnoreCase(prefix: ReadOnlySpan<byte>) =
        let sp = memory.Span
        if sp.Length < prefix.Length then false
        else
            let mutable i = 0
            let mutable eq = true
            while eq && i < prefix.Length do
                let mutable a = sp.[i]
                let mutable b = prefix.[i]
                if a >= 0x41uy && a <= 0x5Auy then a <- a + 32uy
                if b >= 0x41uy && b <= 0x5Auy then b <- b + 32uy
                if a <> b then eq <- false
                i <- i + 1
            eq

    member _.TryParseInt64() : int64 voption =
        let sp = memory.Span
        if sp.IsEmpty then ValueNone
        else
            let mutable acc = 0L
            let mutable i = 0
            let mutable ok = true
            while ok && i < sp.Length do
                let b = sp.[i]
                if b >= 0x30uy && b <= 0x39uy then
                    let d = int64 (b - 0x30uy)
                    if acc > (Int64.MaxValue - d) / 10L then ok <- false
                    else acc <- acc * 10L + d
                else
                    ok <- false
                i <- i + 1
            if ok then ValueSome acc else ValueNone

    member _.ToAsciiString() =
        if memory.IsEmpty then ""
#if RBT
        else
            let sp = memory.Span
            let chars = Array.zeroCreate<char> sp.Length
            for i = 0 to sp.Length - 1 do
                chars.[i] <- char (int sp.[i] &&& 0x7F)
            String(chars)
#else
        else Encoding.ASCII.GetString(memory.Span)
#endif

    member _.ToUtf8String() =
        if memory.IsEmpty then ""
#if RBT
        else
            let sp = memory.Span
            let arr = Array.zeroCreate<byte> sp.Length
            for i = 0 to sp.Length - 1 do
                arr.[i] <- sp.[i]
            RbtBytes.decodeUtf8 arr 0 arr.Length
#else
        else Encoding.UTF8.GetString(memory.Span)
#endif

    member _.ToArray() =
        if memory.IsEmpty then Array.empty<byte>
        else memory.ToArray()

    static member Empty = ByteView(ReadOnlyMemory<byte>.Empty)

/// Pooled contiguous byte buffer implementing IBufferWriter<byte>.
/// Supports incremental parsing (headers, chunked framing, WebSocket frames)
/// with zero-copy ReadOnlyMemory<byte> / ReadOnlySpan<byte> views and automatic
/// compaction/doubling backed by ArrayPool<byte>.Shared.
[<AllowNullLiteral>]
type SlabBuffer(initialCapacity: int) =
#if RBT
    let mutable buf = Array.zeroCreate<byte> (max 256 initialCapacity)
#else
    let mutable buf = ArrayPool<byte>.Shared.Rent(max 256 initialCapacity)
#endif
    let mutable readPos = 0
    let mutable writePos = 0
    let mutable disposed = false

    let maxSlabBytes = 256 * 1024 * 1024

    let ensureFree (minBytes: int) =
        if disposed || buf.Length = 0 then
#if RBT
            invalidOp "SlabBuffer is disposed"
#else
            raise (ObjectDisposedException("SlabBuffer"))
#endif
        if minBytes < 0 then
            raise (ArgumentOutOfRangeException("minBytes"))
        let free = buf.Length - writePos
        if free < minBytes then
            let live = writePos - readPos
            let needed64 = int64 live + int64 minBytes
            if needed64 > int64 maxSlabBytes then
                invalidOp "SlabBuffer maximum capacity exceeded"
            if readPos > 0 && int64 buf.Length - int64 live >= int64 minBytes then
                if live > 0 then RbtBytes.copy buf readPos buf 0 live
                if writePos > live then RbtBytes.zero buf live (writePos - live)
                readPos <- 0
                writePos <- live
            else
                let mutable nextSize64 = max 256L (int64 buf.Length * 2L)
                while nextSize64 < needed64 do
                    nextSize64 <- nextSize64 * 2L
                if nextSize64 > int64 maxSlabBytes then
                    nextSize64 <- int64 maxSlabBytes
                let allocLen = int nextSize64
#if RBT
                let next = Array.zeroCreate<byte> allocLen
                if live > 0 then RbtBytes.copy buf readPos next 0 live
                let old = buf
                buf <- next
                readPos <- 0
                writePos <- live
                if old.Length > 0 then RbtBytes.zero old 0 old.Length
#else
                let next = ArrayPool<byte>.Shared.Rent(allocLen)
                if live > 0 then
                    Buffer.BlockCopy(buf, readPos, next, 0, live)
                let old = buf
                buf <- next
                readPos <- 0
                writePos <- live
                if old.Length > 0 then
                    RbtBytes.zero old 0 old.Length
                    ArrayPool<byte>.Shared.Return(old, false)
#endif

    member _.ReadableLength = writePos - readPos
    member _.ReadableSpan = ReadOnlySpan<byte>(buf, readPos, writePos - readPos)
    member _.ReadableMemory = ReadOnlyMemory<byte>(buf, readPos, writePos - readPos)
    member _.RawBuffer = buf
    member _.ReadOffset = readPos
    member _.WriteOffset = writePos

    member _.Consume(count: int) =
        if count < 0 || readPos + count > writePos then
            raise (ArgumentOutOfRangeException("count"))
        readPos <- readPos + count
        if readPos = writePos then
            readPos <- 0
            writePos <- 0

    member _.Clear() =
        readPos <- 0
        writePos <- 0

    member _.Reset() =
        readPos <- 0
        writePos <- 0

    member _.EnsureFree(minBytes: int) =
        ensureFree minBytes

    member _.GetWritableArray(minBytes: int) : byte[] =
        ensureFree (max 1 minBytes)
        buf

    member _.Advance(count: int) =
        if count < 0 || writePos + count > buf.Length then
            raise (ArgumentOutOfRangeException("count"))
        writePos <- writePos + count

    member _.GetWritableMemory(minBytes: int) =
        ensureFree (max 1 minBytes)
        Memory<byte>(buf, writePos, buf.Length - writePos)

    member _.GetWritableSpan(minBytes: int) =
        ensureFree (max 1 minBytes)
        Span<byte>(buf, writePos, buf.Length - writePos)

    member _.WriteByte(b: byte) =
        ensureFree 1
        buf.[writePos] <- b
        writePos <- writePos + 1

    member _.WriteBytes(src: byte[], offset: int, length: int) =
        if length > 0 then
            ensureFree length
            RbtBytes.copy src offset buf writePos length
            writePos <- writePos + length

    member _.WriteBytes(data: ReadOnlySpan<byte>) =
        if not data.IsEmpty then
            ensureFree data.Length
#if RBT
            for i = 0 to data.Length - 1 do
                buf.[writePos + i] <- data.[i]
#else
            data.CopyTo(Span<byte>(buf, writePos, data.Length))
#endif
            writePos <- writePos + data.Length

    member _.ClearSensitive() =
        if buf.Length > 0 then
            RbtBytes.zero buf 0 buf.Length
        readPos <- 0
        writePos <- 0

#if !RBT
    interface IBufferWriter<byte> with
        member _.GetMemory(sizeHint) =
            ensureFree (max 256 sizeHint)
            Memory<byte>(buf, writePos, buf.Length - writePos)
        member _.GetSpan(sizeHint) =
            ensureFree (max 256 sizeHint)
            Span<byte>(buf, writePos, buf.Length - writePos)
        member this.Advance(count) =
            this.Advance(count)

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                let old = buf
                buf <- Array.empty<byte>
                readPos <- 0
                writePos <- 0
                if old.Length > 0 then
                    RbtBytes.zero old 0 old.Length
                    ArrayPool<byte>.Shared.Return(old, false)
#endif
