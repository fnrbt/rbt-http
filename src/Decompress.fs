namespace Rbt.Http

open System
open System.Buffers
open System.IO
open System.IO.Compression
open System.Threading
open System.Threading.Tasks

/// Pull-based, zero-copy response body reader.
/// Each ReadAsync yields a non-owning ReadOnlyMemory<byte> slice valid until
/// the next ReadAsync call or Dispose. An empty memory signals clean EOF.
type IBodyReader =
    inherit IDisposable
    abstract DeclaredLength: int64 voption
    abstract ReadAsync: CancellationToken -> ValueTask<ReadOnlyMemory<byte>>

/// Pure Span-native Brotli streaming decompressor backed by pooled output slab.
type internal BrotliBodyReader(inner: IBodyReader) =
    let mutable decoder = new BrotliDecoder()
    let mutable outBuf = ArrayPool<byte>.Shared.Rent(32768)
    let mutable pendingInput = ReadOnlyMemory<byte>.Empty
    let mutable inputEof = false
    let mutable finished = false
    let mutable disposed = false

    let decompressOnce () =
        let mutable consumed = 0
        let mutable written = 0
        let status =
            decoder.Decompress(pendingInput.Span, Span<byte>(outBuf), &consumed, &written)
        if consumed > 0 then
            pendingInput <- pendingInput.Slice(consumed)
        struct (status, written)

    interface IBodyReader with
        member _.DeclaredLength = ValueNone

        member _.ReadAsync(ct) =
            ValueTask<ReadOnlyMemory<byte>>(task {
                if disposed || finished then return ReadOnlyMemory<byte>.Empty
                else
                    let mutable result = ReadOnlyMemory<byte>.Empty
                    let mutable keepGoing = true
                    while keepGoing do
                        ct.ThrowIfCancellationRequested()
                        if not pendingInput.IsEmpty || inputEof then
                            let struct (status, written) = decompressOnce ()
                            match status with
                            | OperationStatus.Done ->
                                finished <- true
                                keepGoing <- false
                                if written > 0 then
                                    result <- ReadOnlyMemory<byte>(outBuf, 0, written)
                            | OperationStatus.DestinationTooSmall ->
                                if written > 0 then
                                    result <- ReadOnlyMemory<byte>(outBuf, 0, written)
                                    keepGoing <- false
                                else
                                    raise (InvalidDataException("Brotli output buffer could not make progress"))
                            | OperationStatus.NeedMoreData ->
                                if written > 0 then
                                    result <- ReadOnlyMemory<byte>(outBuf, 0, written)
                                    keepGoing <- false
                                elif inputEof then
                                    raise (InvalidDataException("Truncated Brotli response stream"))
                                else
                                    let! chunk = inner.ReadAsync(ct).ConfigureAwait(false)
                                    if chunk.IsEmpty then
                                        inputEof <- true
                                    else
                                        pendingInput <- chunk
                            | _ ->
                                raise (InvalidDataException("Malformed Brotli response stream"))
                        else
                            let! chunk = inner.ReadAsync(ct).ConfigureAwait(false)
                            if chunk.IsEmpty then
                                inputEof <- true
                            else
                                pendingInput <- chunk
                    return result
            })

        member _.Dispose() =
            if not disposed then
                disposed <- true
                decoder.Dispose()
                let old = outBuf
                outBuf <- Array.empty<byte>
                if old.Length > 0 then
                    ArrayPool<byte>.Shared.Return(old)
                inner.Dispose()

/// Minimal zero-copy Stream adapter over IBodyReader for GZipStream / ZLibStream / DeflateStream.
type private BodyReaderInputStream(inner: IBodyReader) =
    inherit Stream()
    let mutable pushedBack = ReadOnlyMemory<byte>.Empty
    let mutable current = ReadOnlyMemory<byte>.Empty
    let mutable eof = false

    member _.PushBack(prefix: ReadOnlyMemory<byte>) =
        pushedBack <- prefix

    override _.CanRead = true
    override _.CanSeek = false
    override _.CanWrite = false
    override _.Length = raise (NotSupportedException())
    override _.Position
        with get () = raise (NotSupportedException())
        and set _ = raise (NotSupportedException())
    override _.Flush() = ()
    override _.Seek(_, _) = raise (NotSupportedException())
    override _.SetLength _ = raise (NotSupportedException())
    override _.Write(_, _, _) = raise (NotSupportedException())

    override this.Read(buffer, offset, count) =
        this.ReadAsync(Memory<byte>(buffer, offset, count), CancellationToken.None).AsTask().GetAwaiter().GetResult()

    override _.ReadAsync(buffer: Memory<byte>, ct) =
        ValueTask<int>(task {
            if buffer.IsEmpty then return 0
            elif not pushedBack.IsEmpty then
                let n = min buffer.Length pushedBack.Length
                pushedBack.Span.Slice(0, n).CopyTo(buffer.Span)
                pushedBack <- pushedBack.Slice(n)
                return n
            elif eof then return 0
            else
                if current.IsEmpty then
                    let! next = inner.ReadAsync(ct).ConfigureAwait(false)
                    if next.IsEmpty then
                        eof <- true
                        return 0
                    else
                        current <- next
                        let n = min buffer.Length current.Length
                        current.Span.Slice(0, n).CopyTo(buffer.Span)
                        current <- current.Slice(n)
                        return n
                else
                    let n = min buffer.Length current.Length
                    current.Span.Slice(0, n).CopyTo(buffer.Span)
                    current <- current.Slice(n)
                    return n
        })

    override this.ReadAsync(buffer, offset, count, ct) =
        this.ReadAsync(Memory<byte>(buffer, offset, count), ct).AsTask()

type internal InflateMode =
    | Gzip
    | DeflateAuto

/// Streaming gzip / zlib-deflate / raw-deflate decompressor backed by a single pooled output slab.
type internal InflateBodyReader(inner: IBodyReader, mode: InflateMode) =
    let inputStream = new BodyReaderInputStream(inner)
    let mutable codecStream : Stream = null
    let mutable outBuf = ArrayPool<byte>.Shared.Rent(32768)
    let mutable finished = false
    let mutable disposed = false

    let ensureCodecAsync (ct: CancellationToken) : Task<bool> =
        task {
            if not (isNull codecStream) then return true
            else
                match mode with
                | Gzip ->
                    codecStream <- new GZipStream(inputStream, CompressionMode.Decompress, leaveOpen = true)
                    return true
                | DeflateAuto ->
                    // Peek up to 2 bytes to detect RFC 1950 zlib header vs raw RFC 1951 deflate.
                    let probe = Array.zeroCreate<byte> 2
                    let mutable got = 0
                    let mutable eof = false
                    while got < 2 && not eof do
                        let! n = inputStream.ReadAsync(Memory<byte>(probe, got, 2 - got), ct).ConfigureAwait(false)
                        if n = 0 then eof <- true
                        else got <- got + n
                    if got = 0 then
                        finished <- true
                        return false
                    else
                        inputStream.PushBack(ReadOnlyMemory<byte>(probe, 0, got))
                        let isZlib =
                            got = 2
                            && (probe.[0] &&& 0x0Fuy) = 8uy
                            && (probe.[0] >>> 4) <= 7uy
                            && (((int probe.[0] <<< 8) ||| int probe.[1]) % 31 = 0)
                        if isZlib then
                            codecStream <- new ZLibStream(inputStream, CompressionMode.Decompress, leaveOpen = true)
                        else
                            codecStream <- new DeflateStream(inputStream, CompressionMode.Decompress, leaveOpen = true)
                        return true
        }

    interface IBodyReader with
        member _.DeclaredLength = ValueNone

        member _.ReadAsync(ct) =
            ValueTask<ReadOnlyMemory<byte>>(task {
                if disposed || finished then return ReadOnlyMemory<byte>.Empty
                else
                    let! ready = ensureCodecAsync ct
                    if not ready then return ReadOnlyMemory<byte>.Empty
                    else
                        let! read = codecStream.ReadAsync(Memory<byte>(outBuf), ct).ConfigureAwait(false)
                        if read <= 0 then
                            finished <- true
                            return ReadOnlyMemory<byte>.Empty
                        else
                            return ReadOnlyMemory<byte>(outBuf, 0, read)
            })

        member _.Dispose() =
            if not disposed then
                disposed <- true
                if not (isNull codecStream) then
                    try codecStream.Dispose() with _ -> ()
                    codecStream <- null
                try inputStream.Dispose() with _ -> ()
                let old = outBuf
                outBuf <- Array.empty<byte>
                if old.Length > 0 then
                    ArrayPool<byte>.Shared.Return(old)
                inner.Dispose()

module internal Decompress =
    /// Wrap `inner` according to Content-Encoding header (supports chained encodings).
    let wrap (encodingHeader: ByteView voption) (inner: IBodyReader) : Result<IBodyReader, string> =
        match encodingHeader with
        | ValueNone -> Ok inner
        | ValueSome raw ->
            let tokens = ResizeArray<ByteView>()
            let mutable rem = raw
            let mutable keep = true
            while keep do
                let comma = rem.IndexOf(byte ',')
                let part = (if comma >= 0 then rem.Slice(0, comma) else rem).TrimOws()
                if not part.IsEmpty then
                    tokens.Add(part)
                if comma >= 0 then
                    rem <- rem.Slice(comma + 1)
                else
                    keep <- false
            // Content-Encoding lists encodings in the order applied; decode in reverse.
            let mutable current = inner
            let mutable err : string option = None
            let mutable i = tokens.Count - 1
            while err.IsNone && i >= 0 do
                let tok = tokens.[i]
                if tok.EqualsAsciiIgnoreCase("identity"B) then
                    ()
                elif tok.EqualsAsciiIgnoreCase("br"B) then
                    current <- new BrotliBodyReader(current) :> IBodyReader
                elif tok.EqualsAsciiIgnoreCase("gzip"B) || tok.EqualsAsciiIgnoreCase("x-gzip"B) then
                    current <- new InflateBodyReader(current, Gzip) :> IBodyReader
                elif tok.EqualsAsciiIgnoreCase("deflate"B) then
                    current <- new InflateBodyReader(current, DeflateAuto) :> IBodyReader
                else
                    err <- Some $"Unsupported Content-Encoding: {tok.ToAsciiString()}"
                i <- i - 1
            match err with
            | None -> Ok current
            | Some msg ->
                current.Dispose()
                Error msg
