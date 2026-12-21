namespace Rbt.Http

open System
open System.Buffers
open System.Runtime.CompilerServices
open System.Text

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
        memory.Span.IndexOf(value)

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
        else Encoding.ASCII.GetString(memory.Span)

    member _.ToUtf8String() =
        if memory.IsEmpty then ""
        else Encoding.UTF8.GetString(memory.Span)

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
    let mutable buf = ArrayPool<byte>.Shared.Rent(max 256 initialCapacity)
    let mutable readPos = 0
    let mutable writePos = 0
    let mutable disposed = false

    let ensureFree (minBytes: int) =
        let free = buf.Length - writePos
        if free < minBytes then
            let live = writePos - readPos
            if readPos > 0 && buf.Length - live >= minBytes then
                Buffer.BlockCopy(buf, readPos, buf, 0, live)
                readPos <- 0
                writePos <- live
            else
                let mutable nextSize = buf.Length * 2
                let needed = live + minBytes
                while nextSize < needed do
                    nextSize <- nextSize * 2
                let next = ArrayPool<byte>.Shared.Rent(nextSize)
                if live > 0 then
                    Buffer.BlockCopy(buf, readPos, next, 0, live)
                let old = buf
                buf <- next
                readPos <- 0
                writePos <- live
                ArrayPool<byte>.Shared.Return(old)

    member _.ReadableLength = writePos - readPos
    member _.ReadableSpan = ReadOnlySpan<byte>(buf, readPos, writePos - readPos)
    member _.ReadableMemory = ReadOnlyMemory<byte>(buf, readPos, writePos - readPos)
    member _.RawBuffer = buf
    member _.ReadOffset = readPos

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

    member _.WriteBytes(data: ReadOnlySpan<byte>) =
        if not data.IsEmpty then
            ensureFree data.Length
            data.CopyTo(Span<byte>(buf, writePos, data.Length))
            writePos <- writePos + data.Length

    interface IBufferWriter<byte> with
        member _.GetMemory(sizeHint) =
            ensureFree (max 256 sizeHint)
            Memory<byte>(buf, writePos, buf.Length - writePos)
        member _.GetSpan(sizeHint) =
            ensureFree (max 256 sizeHint)
            Span<byte>(buf, writePos, buf.Length - writePos)
        member _.Advance(count) =
            if count < 0 || writePos + count > buf.Length then
                raise (ArgumentOutOfRangeException("count"))
            writePos <- writePos + count

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                let old = buf
                buf <- Array.empty<byte>
                readPos <- 0
                writePos <- 0
                if old.Length > 0 then
                    ArrayPool<byte>.Shared.Return(old)
