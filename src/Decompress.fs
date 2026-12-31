namespace Rbt.Http

open System
open System.Buffers
open System.IO
open System.Threading
open System.Threading.Tasks
open Rbt.Stdlib.Compression

/// Pull-based, zero-copy response body reader.
/// Each ReadAsync yields a non-owning ReadOnlyMemory<byte> slice valid until
/// the next ReadAsync call or Dispose. An empty memory signals clean EOF.
type IBodyReader =
    inherit IDisposable
    abstract DeclaredLength: int64 voption
    abstract ReadAsync: CancellationToken -> ValueTask<ReadOnlyMemory<byte>>

type internal DecompressMode =
    | Brotli
    | Gzip
    | DeflateAuto

type private ActiveDecoder =
    | DecNone
    | DecBrotli of BrotliDecoder
    | DecGzip of GzipDecoder
    | DecZlib of ZlibDecoder
    | DecDeflate of DeflateDecoder

/// True zero-copy streaming decompressor backed by Rbt.Stdlib.Compression stateful
/// ReadOnlySpan<byte>/Span<byte> decoders and a single pooled output slab.
/// Zero intermediate Stream adapters and zero System.IO.Compression dependencies.
type internal StreamingDecompressReader(inner: IBodyReader, mode: DecompressMode, maxOutputBytes: int64) =
    let outSlabSize = 32768
    let memberCap =
        if maxOutputBytes <= 0L then 1
        elif maxOutputBytes >= int64 Int32.MaxValue then Int32.MaxValue
        else int maxOutputBytes

    let mutable decoder =
        match mode with
        | Brotli -> DecBrotli (BrotliDecoder(memberCap))
        | Gzip -> DecGzip (GzipDecoder(memberCap))
        | DeflateAuto -> DecNone

    let mutable outBuf = ArrayPool<byte>.Shared.Rent(outSlabSize)
    let mutable pendingInput = ReadOnlyMemory<byte>.Empty
    let probe = Array.zeroCreate<byte> 2
    let mutable probeLen = 0
    let mutable seenAnyInput = false
    let mutable inputEof = false
    let mutable awaitingNextMember = false
    let mutable finished = false
    let mutable disposed = false
    let mutable globalOutput = 0L

    let codecLabel () =
        match decoder with
        | DecBrotli _ -> "Brotli"
        | DecGzip _ -> "gzip"
        | DecZlib _ -> "zlib"
        | DecDeflate _ -> "deflate"
        | DecNone -> "deflate"

    let isZlibHeader (b0: byte) (b1: byte) =
        (b0 &&& 0x0Fuy) = 8uy
        && (b0 >>> 4) <= 7uy
        && (((int b0 <<< 8) ||| int b1) % 31 = 0)

    let decoderLastError () =
        match decoder with
        | DecBrotli d -> d.LastError
        | DecGzip d -> d.LastError
        | DecZlib d -> d.LastError
        | DecDeflate d -> d.LastError
        | DecNone -> ""

    let resetGzip () =
        match decoder with
        | DecGzip d -> d.Reset()
        | _ -> ()

    let callDecompress (input: ReadOnlySpan<byte>) (output: Span<byte>) : struct (DecodeStatus * int * int) =
        match decoder with
        | DecBrotli d -> d.Decompress(input, output)
        | DecGzip d -> d.Decompress(input, output)
        | DecZlib d -> d.Decompress(input, output)
        | DecDeflate d -> d.Decompress(input, output)
        | DecNone -> struct (DecodeStatus.InvalidData, 0, 0)

    let ensureOutputBudget (written: int) =
        if written > 0 then
            let nextTotal = globalOutput + int64 written
            if nextTotal > maxOutputBytes then
                raise (InvalidDataException($"Decompressed {codecLabel ()} response exceeds output budget of {maxOutputBytes} bytes"))
            globalOutput <- nextTotal

    let decompressOnce () : struct (DecodeStatus * int * int) =
        let remaining = maxOutputBytes - globalOutput
        if remaining < 0L then
            raise (InvalidDataException($"Decompressed {codecLabel ()} response exceeds output budget of {maxOutputBytes} bytes"))
        let outCap =
            if remaining >= int64 outBuf.Length then outBuf.Length
            else int (min (int64 outBuf.Length) (remaining + 1L))
        let dst = Span<byte>(outBuf, 0, max 1 outCap)
        if probeLen > 0 then
            let struct (status, consumed, written) = callDecompress (ReadOnlySpan<byte>(probe, 0, probeLen)) dst
            if consumed > 0 then
                if consumed >= probeLen then
                    probeLen <- 0
                else
                    probe.[0] <- probe.[consumed]
                    probeLen <- probeLen - consumed
            struct (status, consumed, written)
        else
            let struct (status, consumed, written) = callDecompress pendingInput.Span dst
            if consumed > 0 then
                pendingInput <- pendingInput.Slice(consumed)
            struct (status, consumed, written)

    let fetchMoreAsync (ct: CancellationToken) : Task =
        task {
            let! chunk = inner.ReadAsync(ct).ConfigureAwait(false)
            if chunk.IsEmpty then
                inputEof <- true
            else
                seenAnyInput <- true
                pendingInput <- chunk
        }

    interface IBodyReader with
        member _.DeclaredLength = ValueNone

        member _.ReadAsync(ct) =
            ValueTask<ReadOnlyMemory<byte>>(task {
                if disposed || finished then
                    return ReadOnlyMemory<byte>.Empty
                else
                    let mutable result = ReadOnlyMemory<byte>.Empty
                    let mutable keepGoing = true
                    while keepGoing do
                        ct.ThrowIfCancellationRequested()

                        // Handle lazy RFC 1950 zlib vs RFC 1951 raw deflate detection without copying normal chunks.
                        if (match decoder with DecNone -> true | _ -> false) then
                            if probeLen = 0 then
                                if pendingInput.Length >= 2 then
                                    let sp = pendingInput.Span
                                    decoder <-
                                        if isZlibHeader sp.[0] sp.[1] then DecZlib (ZlibDecoder(memberCap))
                                        else DecDeflate (DeflateDecoder(memberCap))
                                elif pendingInput.Length = 1 then
                                    probe.[0] <- pendingInput.Span.[0]
                                    probeLen <- 1
                                    pendingInput <- ReadOnlyMemory<byte>.Empty
                                elif inputEof then
                                    finished <- true
                                    keepGoing <- false
                                else
                                    do! fetchMoreAsync ct
                            else
                                // probeLen = 1: inspect second byte if available.
                                if not pendingInput.IsEmpty then
                                    decoder <-
                                        if isZlibHeader probe.[0] pendingInput.Span.[0] then DecZlib (ZlibDecoder(memberCap))
                                        else DecDeflate (DeflateDecoder(memberCap))
                                elif inputEof then
                                    decoder <- DecDeflate (DeflateDecoder(memberCap))
                                else
                                    do! fetchMoreAsync ct

                        // Handle clean EOF or next member transition for multi-member gzip streams.
                        elif awaitingNextMember then
                            if not pendingInput.IsEmpty then
                                resetGzip ()
                                awaitingNextMember <- false
                            elif inputEof then
                                finished <- true
                                keepGoing <- false
                            else
                                do! fetchMoreAsync ct
                                if not pendingInput.IsEmpty then
                                    resetGzip ()
                                    awaitingNextMember <- false
                                elif inputEof then
                                    finished <- true
                                    keepGoing <- false

                        // Normal decode step.
                        elif probeLen > 0 || not pendingInput.IsEmpty || inputEof then
                            if not seenAnyInput && inputEof && mode = Gzip then
                                finished <- true
                                keepGoing <- false
                            else
                                let struct (status, consumed, written) = decompressOnce ()
                                match status with
                                | DecodeStatus.Done ->
                                    ensureOutputBudget written
                                    if mode = Gzip then
                                        awaitingNextMember <- true
                                        if written > 0 then
                                            result <- ReadOnlyMemory<byte>(outBuf, 0, written)
                                            keepGoing <- false
                                    else
                                        finished <- true
                                        keepGoing <- false
                                        if written > 0 then
                                            result <- ReadOnlyMemory<byte>(outBuf, 0, written)
                                | DecodeStatus.DestinationTooSmall ->
                                    ensureOutputBudget written
                                    if written > 0 then
                                        result <- ReadOnlyMemory<byte>(outBuf, 0, written)
                                        keepGoing <- false
                                    elif consumed = 0 then
                                        raise (InvalidDataException($"{codecLabel ()} output buffer could not make progress"))
                                | DecodeStatus.NeedMoreData ->
                                    ensureOutputBudget written
                                    if written > 0 then
                                        result <- ReadOnlyMemory<byte>(outBuf, 0, written)
                                        keepGoing <- false
                                    elif consumed > 0 && (probeLen > 0 || not pendingInput.IsEmpty) then
                                        ()
                                    elif inputEof then
                                        raise (InvalidDataException($"Truncated {codecLabel ()} response stream"))
                                    else
                                        do! fetchMoreAsync ct
                                | DecodeStatus.InvalidData ->
                                    let detail = decoderLastError ()
                                    if String.IsNullOrEmpty detail then
                                        raise (InvalidDataException($"Malformed {codecLabel ()} response stream"))
                                    else
                                        raise (InvalidDataException($"Malformed {codecLabel ()} response stream: {detail}"))
                        else
                            do! fetchMoreAsync ct
                    return result
            })

        member _.Dispose() =
            if not disposed then
                disposed <- true
                decoder <- DecNone
                RbtBytes.zero probe 0 probe.Length
                let old = outBuf
                outBuf <- Array.empty<byte>
                if old.Length > 0 then
                    RbtBytes.zero old 0 old.Length
                    ArrayPool<byte>.Shared.Return(old, false)
                inner.Dispose()

module internal Decompress =
    /// Default global decompressed output budget enforced per Content-Encoding layer (256 MiB).
    let DefaultMaxOutputBytes = 256L * 1024L * 1024L
    /// Maximum number of non-identity chained Content-Encoding layers accepted.
    [<Literal>]
    let MaxEncodingChainDepth = 3
    [<Literal>]
    let private MaxEncodingTokens = 8

    let private wrapFromValues (maxOutputBytes: int64) (iterValues: (ByteView -> unit) -> unit) (inner: IBodyReader) : Result<IBodyReader, string> =
        let codecs = ResizeArray<DecompressMode>()
        let mutable tokenCount = 0
        let mutable err : string option = None
        iterValues (fun raw ->
            let mutable rem = raw
            let mutable keep = true
            while keep && err.IsNone do
                let comma = rem.IndexOf(byte ',')
                let part = (if comma >= 0 then rem.Slice(0, comma) else rem).TrimOws()
                if not part.IsEmpty then
                    tokenCount <- tokenCount + 1
                    if tokenCount > MaxEncodingTokens then
                        err <- Some "Too many Content-Encoding tokens"
                    elif part.EqualsAsciiIgnoreCase("identity"B) then
                        ()
                    else
                        let codecOpt =
                            if part.EqualsAsciiIgnoreCase("br"B) then ValueSome Brotli
                            elif part.EqualsAsciiIgnoreCase("gzip"B) || part.EqualsAsciiIgnoreCase("x-gzip"B) then ValueSome Gzip
                            elif part.EqualsAsciiIgnoreCase("deflate"B) then ValueSome DeflateAuto
                            else ValueNone
                        match codecOpt with
                        | ValueNone ->
                            err <- Some $"Unsupported Content-Encoding: {part.ToAsciiString()}"
                        | ValueSome codec ->
                            let mutable dup = false
                            for k = 0 to codecs.Count - 1 do
                                if codecs.[k] = codec then dup <- true
                            if dup then
                                err <- Some $"Duplicate Content-Encoding: {part.ToAsciiString()}"
                            elif codecs.Count >= MaxEncodingChainDepth then
                                err <- Some $"Content-Encoding chain depth exceeds maximum ({MaxEncodingChainDepth})"
                            else
                                codecs.Add(codec)
                if comma >= 0 then
                    rem <- rem.Slice(comma + 1)
                else
                    keep <- false)
        match err with
        | Some msg ->
            inner.Dispose()
            Error msg
        | None ->
            // Content-Encoding lists encodings in the order applied; decode in reverse.
            let mutable current = inner
            for i = codecs.Count - 1 downto 0 do
                current <- new StreamingDecompressReader(current, codecs.[i], maxOutputBytes) :> IBodyReader
            Ok current

    /// Wrap `inner` according to Content-Encoding header (supports chained encodings) with an explicit output budget.
    let wrapWithLimit (maxOutputBytes: int64) (encodingHeader: ByteView voption) (inner: IBodyReader) : Result<IBodyReader, string> =
        match encodingHeader with
        | ValueNone -> Ok inner
        | ValueSome raw -> wrapFromValues maxOutputBytes (fun f -> f raw) inner

    /// Wrap `inner` according to all Content-Encoding header lines in `headers`.
    let wrapHeaders (headers: HeaderBlock) (inner: IBodyReader) : Result<IBodyReader, string> =
        wrapFromValues DefaultMaxOutputBytes (fun f -> headers.IterValues(HeaderNames.ContentEncoding(), f)) inner

    /// Wrap `inner` according to Content-Encoding header (supports chained encodings).
    let wrap (encodingHeader: ByteView voption) (inner: IBodyReader) : Result<IBodyReader, string> =
        wrapWithLimit DefaultMaxOutputBytes encodingHeader inner
