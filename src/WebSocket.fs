namespace Rbt.Http.WebSocket

open System
open System.Buffers
open System.IO
open System.Security.Cryptography
open System.Text
open System.Threading
open System.Threading.Tasks
open Fsssl.TlsPipeline
open Rbt.Http

[<Struct>]
type WsOpcode =
    | Text
    | Binary

[<Struct>]
type WsFrame =
    | Data of opcode: WsOpcode * payload: ReadOnlyMemory<byte> * fin: bool
    | Close of code: uint16 * reason: string

type WsConnectOptions =
    { Url: Uri
      Subprotocols: string list
      Headers: (string * string) list
      Timeout: TimeSpan voption }

/// Full-duplex RFC 6455 WebSocket client built directly on Rbt.Http Transport + Rbt.Tls.
/// Reads and writes acquire independent gates so concurrent SendAsync and ReceiveFrameAsync
/// never deadlock. Frame payloads are yielded directly from the pooled SlabBuffer.
type WsClient private (transport: IByteTransport, readBuf: SlabBuffer, subprotocol: string option) =
    let readGate = new SemaphoreSlim(1, 1)
    let writeGate = new SemaphoreSlim(1, 1)
    let writeBuf = new SlabBuffer(4096)
    let utf8Validator = TextEncoding.Utf8StreamValidator()
    let mutable pendingConsume = 0
    let mutable currentDataOpcode : WsOpcode voption = ValueNone
    let mutable receivedClose = false
    let mutable sentClose = false
    let mutable disposed = 0

    let isDisposed () = Volatile.Read(&disposed) <> 0

    let flushConsume () =
        if pendingConsume > 0 then
            readBuf.Consume(pendingConsume)
            pendingConsume <- 0

    let abortInternal () =
        if Interlocked.Exchange(&disposed, 1) = 0 then
            transport.Abort()
            (readBuf :> IDisposable).Dispose()
            (writeBuf :> IDisposable).Dispose()

    let maskInPlace (data: Span<byte>) (maskKey: ReadOnlySpan<byte>) =
        let n = data.Length
        let mutable i = 0
        if n >= 8 then
            let m0 = maskKey.[0]
            let m1 = maskKey.[1]
            let m2 = maskKey.[2]
            let m3 = maskKey.[3]
            let mask64 =
                uint64 m0
                ||| (uint64 m1 <<< 8)
                ||| (uint64 m2 <<< 16)
                ||| (uint64 m3 <<< 24)
                ||| (uint64 m0 <<< 32)
                ||| (uint64 m1 <<< 40)
                ||| (uint64 m2 <<< 48)
                ||| (uint64 m3 <<< 56)
            while i + 8 <= n do
                let slice = data.Slice(i, 8)
                let v = BitConverter.ToUInt64(slice) ^^^ mask64
                BitConverter.TryWriteBytes(slice, v) |> ignore
                i <- i + 8
        while i < n do
            data.[i] <- data.[i] ^^^ maskKey.[i &&& 3]
            i <- i + 1

    let encodeMaskedFrame (rawOpcode: byte) (fin: bool) (payload: ReadOnlySpan<byte>) (dest: SlabBuffer) =
        let len = payload.Length
        let headerSize =
            if len < 126 then 2
            elif len <= 65535 then 4
            else 10
        let total = headerSize + 4 + len
        dest.Clear()
        let dst = dest.GetWritableSpan(total)
        dst.[0] <- (if fin then 0x80uy else 0x00uy) ||| (rawOpcode &&& 0x0Fuy)
        let mutable off = 1
        if len < 126 then
            dst.[off] <- 0x80uy ||| byte len
            off <- off + 1
        elif len <= 65535 then
            dst.[off] <- 0x80uy ||| 126uy
            dst.[off + 1] <- byte (len >>> 8)
            dst.[off + 2] <- byte len
            off <- off + 3
        else
            dst.[off] <- 0x80uy ||| 127uy
            let ulen = uint64 len
            for k in 0 .. 7 do
                dst.[off + 1 + k] <- byte (ulen >>> (8 * (7 - k)))
            off <- off + 9
        let maskSpan = dst.Slice(off, 4)
        RandomNumberGenerator.Fill(maskSpan)
        off <- off + 4
        if len > 0 then
            let payloadSpan = dst.Slice(off, len)
            payload.CopyTo(payloadSpan)
            maskInPlace payloadSpan (Span<byte>.op_Implicit(maskSpan))
        (dest :> IBufferWriter<byte>).Advance(total)

    let sendRawFrameAsync (rawOpcode: byte) (fin: bool) (payload: ReadOnlyMemory<byte>) (ct: CancellationToken) : Task =
        task {
            do! writeGate.WaitAsync(ct).ConfigureAwait(false)
            try
                if isDisposed () then raise (ObjectDisposedException("WsClient"))
                encodeMaskedFrame rawOpcode fin payload.Span writeBuf
                do! transport.WriteAsync(writeBuf.ReadableMemory, ct).ConfigureAwait(false)
                writeBuf.Clear()
            finally
                writeGate.Release() |> ignore
        }

    let ensureBytesAsync (needed: int) (ct: CancellationToken) : Task =
        task {
            while readBuf.ReadableLength < needed do
                let! n = transport.FillAsync(readBuf, ct).ConfigureAwait(false)
                if n <= 0 then
                    raise (IOException("WebSocket closed unexpectedly"))
        }

    let tryPeekFrameHeader () : struct (bool * int * byte * int * uint64) =
        // Returns (ok, headerLen, opcode, rsv, payloadLen). headerLen = 0 means need more bytes.
        let sp = readBuf.ReadableSpan
        if sp.Length < 2 then
            struct (true, 0, 0uy, 0, 0UL)
        else
            let b0 = sp.[0]
            let b1 = sp.[1]
            let fin = (b0 &&& 0x80uy) <> 0uy
            let rsv = int (b0 &&& 0x70uy)
            let opcode = b0 &&& 0x0Fuy
            let masked = (b1 &&& 0x80uy) <> 0uy
            let len7 = int (b1 &&& 0x7Fuy)
            if rsv <> 0 then struct (false, -1, 0uy, rsv, 0UL)
            elif masked then struct (false, -2, 0uy, 0, 0UL) // server must not mask frames
            elif len7 < 126 then struct (fin, 2, opcode, 0, uint64 len7)
            elif len7 = 126 then
                if sp.Length < 4 then struct (true, 0, 0uy, 0, 0UL)
                else
                    let ext = (uint64 sp.[2] <<< 8) ||| uint64 sp.[3]
                    struct (fin, 4, opcode, 0, ext)
            else
                if sp.Length < 10 then struct (true, 0, 0uy, 0, 0UL)
                else
                    let mutable ext = 0UL
                    for k in 0 .. 7 do
                        ext <- (ext <<< 8) ||| uint64 sp.[2 + k]
                    if (ext &&& 0x8000000000000000UL) <> 0UL then
                        struct (false, -3, 0uy, 0, 0UL)
                    else
                        struct (fin, 10, opcode, 0, ext)

    member _.Subprotocol = subprotocol

    /// Receive the next WebSocket data or close frame. Control Ping frames are
    /// answered automatically with Pong; Pong frames are skipped.
    /// Payload memory is valid until the next ReceiveFrameAsync call or Dispose.
    member _.ReceiveFrameAsync(ct: CancellationToken) : ValueTask<Result<WsFrame, FetchError>> =
        ValueTask<Result<WsFrame, FetchError>>(task {
            do! readGate.WaitAsync(ct).ConfigureAwait(false)
            try
                try
                    flushConsume ()
                    if receivedClose then
                        return Ok (Close(1000us, ""))
                    else
                        let mutable result = ValueNone
                        while result.IsNone do
                            let mutable headerReady = false
                            let mutable fin = false
                            let mutable headerLen = 0
                            let mutable opcode = 0uy
                            let mutable payloadLen = 0UL
                            while not headerReady do
                                let struct (f, hl, op, _rsv, pl) = tryPeekFrameHeader ()
                                if hl < 0 then
                                    let reason =
                                        match hl with
                                        | -1 -> "WebSocket frame has non-zero RSV bits"
                                        | -2 -> "Server sent masked WebSocket frame"
                                        | _ -> "Invalid WebSocket 64-bit payload length"
                                    raise (InvalidDataException(reason))
                                elif hl = 0 then
                                    do! ensureBytesAsync (max 2 (readBuf.ReadableLength + 1)) ct
                                else
                                    fin <- f
                                    headerLen <- hl
                                    opcode <- op
                                    payloadLen <- pl
                                    headerReady <- true

                            // Control frames (0x8..0xF) must not be fragmented and <= 125 bytes.
                            if opcode >= 0x08uy then
                                if not fin || payloadLen > 125UL then
                                    raise (InvalidDataException("Invalid WebSocket control frame"))
                                let total = headerLen + int payloadLen
                                do! ensureBytesAsync total ct
                                let payloadCopy =
                                    if payloadLen = 0UL then Array.empty<byte>
                                    else readBuf.ReadableSpan.Slice(headerLen, int payloadLen).ToArray()
                                readBuf.Consume(total)
                                match opcode with
                                | 0x08uy -> // Close
                                    receivedClose <- true
                                    if payloadCopy.Length = 1 then
                                        raise (InvalidDataException("Invalid 1-byte WebSocket close payload"))
                                    let code =
                                        if payloadCopy.Length >= 2 then
                                            (uint16 payloadCopy.[0] <<< 8) ||| uint16 payloadCopy.[1]
                                        else 1005us
                                    let reason =
                                        if payloadCopy.Length > 2 then
                                            let rSpan = ReadOnlySpan<byte>(payloadCopy, 2, payloadCopy.Length - 2)
                                            let v = TextEncoding.Utf8StreamValidator()
                                            if not (v.ValidateFinal rSpan) then
                                                raise (InvalidDataException("Invalid UTF-8 in WebSocket close reason"))
                                            Encoding.UTF8.GetString(rSpan)
                                        else ""
                                    result <- ValueSome (Ok (Close(code, reason)))
                                | 0x09uy -> // Ping -> auto Pong
                                    do! sendRawFrameAsync 0x0Auy true (ReadOnlyMemory<byte>(payloadCopy)) ct
                                | 0x0Auy -> // Pong -> ignore
                                    ()
                                | _ ->
                                    raise (InvalidDataException($"Unknown WebSocket control opcode: {opcode}"))
                            else
                                if payloadLen > uint64 (Int32.MaxValue - 16) then
                                    raise (InvalidDataException("WebSocket frame payload exceeds supported size"))
                                let effectiveOpcode =
                                    match opcode with
                                    | 0x00uy ->
                                        match currentDataOpcode with
                                        | ValueSome op -> op
                                        | ValueNone -> raise (InvalidDataException("Unexpected WebSocket continuation frame"))
                                    | 0x01uy ->
                                        if currentDataOpcode.IsSome then
                                            raise (InvalidDataException("Interleaved WebSocket data frame"))
                                        utf8Validator.Reset()
                                        Text
                                    | 0x02uy ->
                                        if currentDataOpcode.IsSome then
                                            raise (InvalidDataException("Interleaved WebSocket data frame"))
                                        Binary
                                    | _ ->
                                        raise (InvalidDataException($"Unknown WebSocket data opcode: {opcode}"))
                                let total = headerLen + int payloadLen
                                do! ensureBytesAsync total ct
                                let payloadMem = readBuf.ReadableMemory.Slice(headerLen, int payloadLen)
                                if effectiveOpcode = Text then
                                    let valid =
                                        if fin then utf8Validator.ValidateFinal(payloadMem.Span)
                                        else utf8Validator.Validate(payloadMem.Span)
                                    if not valid then
                                        raise (InvalidDataException("Invalid UTF-8 in WebSocket text frame"))
                                currentDataOpcode <- if fin then ValueNone else ValueSome effectiveOpcode
                                pendingConsume <- total
                                result <- ValueSome (Ok (Data(effectiveOpcode, payloadMem, fin)))
                        return result.Value
                with
                | :? OperationCanceledException -> return Error Cancelled
                | :? InvalidDataException as ex -> return Error (ProtocolError ex.Message)
                | :? IOException as ex -> return Error (ConnectFailure("", 0, ex.Message))
                | ex -> return Error (ProtocolError ex.Message)
            finally
                readGate.Release() |> ignore
        })

    member _.SendAsync(opcode: WsOpcode, payload: ReadOnlyMemory<byte>, fin: bool, ct: CancellationToken) : ValueTask<Result<unit, FetchError>> =
        ValueTask<Result<unit, FetchError>>(task {
            try
                let rawOp = match opcode with Text -> 0x01uy | Binary -> 0x02uy
                do! sendRawFrameAsync rawOp fin payload ct
                return Ok ()
            with
            | :? OperationCanceledException -> return Error Cancelled
            | ex -> return Error (ConnectFailure("", 0, ex.Message))
        })

    member _.CloseAsync(code: uint16, reason: string, ct: CancellationToken) : ValueTask =
        ValueTask(task {
            if not (isDisposed ()) && not sentClose then
                sentClose <- true
                try
                    let reasonBytes = if String.IsNullOrEmpty reason then Array.empty<byte> else Encoding.UTF8.GetBytes(reason)
                    let len = min 123 reasonBytes.Length
                    let payload = Array.zeroCreate<byte> (2 + len)
                    payload.[0] <- byte (code >>> 8)
                    payload.[1] <- byte code
                    if len > 0 then
                        Array.Copy(reasonBytes, 0, payload, 2, len)
                    do! sendRawFrameAsync 0x08uy true (ReadOnlyMemory<byte>(payload)) ct
                with _ -> ()
        })

    member _.Abort() = abortInternal ()

    interface IDisposable with
        member _.Dispose() = abortInternal ()

    static member private ComputeAcceptKey(keyBase64: string) : string =
        let combined = Encoding.ASCII.GetBytes(keyBase64 + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")
        let digest = SHA1.HashData(combined)
        Convert.ToBase64String(digest)

    /// Connect and perform RFC 6455 opening handshake over plain TCP or Rbt.Tls.
    static member ConnectAsync(tlsCtx: TlsClientContext, proxyConfig: ProxyConfig, options: WsConnectOptions, ct: CancellationToken) : Task<Result<WsClient, FetchError>> =
        task {
            let uri = options.Url
            if isNull uri || not uri.IsAbsoluteUri then
                return Error (InvalidUrl "WebSocket URL must be absolute")
            else
                let scheme = uri.Scheme.ToLowerInvariant()
                let isTls =
                    match scheme with
                    | "wss" -> true
                    | "ws" -> false
                    | _ -> false
                if scheme <> "ws" && scheme <> "wss" then
                    return Error (InvalidUrl $"Unsupported WebSocket scheme: {scheme}")
                else
                    match ProxyResolution.resolve proxyConfig isTls uri.IdnHost with
                    | Error msg -> return Error (ProxyFailure msg)
                    | Ok proxy ->
                        let mutable linked : CancellationTokenSource = null
                        let effCt =
                            match options.Timeout with
                            | ValueSome t when t > TimeSpan.Zero ->
                                linked <- CancellationTokenSource.CreateLinkedTokenSource(ct)
                                linked.CancelAfter(t)
                                linked.Token
                            | _ -> ct
                        let mutable transport : IByteTransport = null
                        let mutable readBuf : SlabBuffer = null
                        try
                          try
                            let! t = TransportConnector.connectAsync tlsCtx isTls uri.IdnHost uri.Port proxy effCt
                            transport <- t
                            readBuf <- new SlabBuffer(16384)

                            let keyBytes = Array.zeroCreate<byte> 16
                            RandomNumberGenerator.Fill(keyBytes)
                            let secKey = Convert.ToBase64String(keyBytes)
                            let expectedAccept = WsClient.ComputeAcceptKey secKey

                            use reqBuf = new SlabBuffer(1024)
                            let pq = if String.IsNullOrEmpty uri.PathAndQuery then "/" else uri.PathAndQuery
                            let authority =
                                let h = if uri.HostNameType = UriHostNameType.IPv6 then uri.Host else uri.IdnHost
                                if uri.IsDefaultPort then h else $"{h}:{uri.Port}"
                            HeaderWriter.writeRequestLine "GET" pq reqBuf |> Result.defaultWith failwith
                            HeaderWriter.writeHeaderLiteral (HeaderNames.Host()) authority reqBuf |> Result.defaultWith failwith
                            HeaderWriter.writeHeaderPairLiteral (HeaderNames.Upgrade()) "websocket"B reqBuf
                            HeaderWriter.writeHeaderPairLiteral (HeaderNames.Connection()) "Upgrade"B reqBuf
                            HeaderWriter.writeHeaderLiteral (HeaderNames.SecWebSocketKey()) secKey reqBuf |> Result.defaultWith failwith
                            HeaderWriter.writeHeaderPairLiteral (HeaderNames.SecWebSocketVersion()) "13"B reqBuf
                            let cleanProtos =
                                options.Subprotocols
                                |> List.map (fun s -> s.Trim())
                                |> List.filter (fun s -> s <> "")
                            if not cleanProtos.IsEmpty then
                                HeaderWriter.writeHeaderLiteral (HeaderNames.SecWebSocketProtocol()) (String.Join(", ", cleanProtos)) reqBuf
                                |> Result.defaultWith failwith
                            for (name, value) in options.Headers do
                                HeaderWriter.writeHeader name value reqBuf |> Result.defaultWith failwith
                            HeaderWriter.writeEndOfHeaders reqBuf

                            do! transport.WriteAsync(reqBuf.ReadableMemory, effCt).ConfigureAwait(false)

                            let mutable headResult = ValueNone
                            while headResult.IsNone do
                                match HttpParser.tryParseResponseHead readBuf 65536 256 with
                                | Complete(status, reason, _ver, headers, _) ->
                                    headResult <- ValueSome (Ok (status, reason, headers))
                                | Malformed msg ->
                                    headResult <- ValueSome (Error (ProtocolError msg))
                                | NeedMore ->
                                    let! n = transport.FillAsync(readBuf, effCt).ConfigureAwait(false)
                                    if n <= 0 then
                                        headResult <- ValueSome (Error (ProtocolError "WebSocket upgrade closed before response headers"))
                            match headResult.Value with
                            | Error err ->
                                transport.Abort()
                                (readBuf :> IDisposable).Dispose()
                                return Error err
                            | Ok (status, reason, headers) ->
                                use headers = headers
                                if status <> 101 then
                                    transport.Abort()
                                    (readBuf :> IDisposable).Dispose()
                                    return Error (ProtocolError $"WebSocket upgrade rejected: HTTP {status} {reason.ToAsciiString()}")
                                elif not (headers.HasTokenIgnoreCase(HeaderNames.Upgrade(), "websocket"B))
                                     || not (headers.HasTokenIgnoreCase(HeaderNames.Connection(), "upgrade"B)) then
                                    transport.Abort()
                                    (readBuf :> IDisposable).Dispose()
                                    return Error (ProtocolError "WebSocket upgrade response missing Upgrade/Connection headers")
                                else
                                    let acceptOk =
                                        match headers.TryGetFirst(HeaderNames.SecWebSocketAccept()) with
                                        | ValueSome v -> v.ToAsciiString() = expectedAccept
                                        | ValueNone -> false
                                    if not acceptOk then
                                        transport.Abort()
                                        (readBuf :> IDisposable).Dispose()
                                        return Error (ProtocolError "WebSocket Sec-WebSocket-Accept mismatch")
                                    else
                                        let negotiated = headers.TryGetString(HeaderNames.SecWebSocketProtocol())
                                        match negotiated with
                                        | Some p when not (cleanProtos |> List.exists (fun req -> req = p)) ->
                                            transport.Abort()
                                            (readBuf :> IDisposable).Dispose()
                                            return Error (ProtocolError $"Server negotiated unrequested WebSocket subprotocol: {p}")
                                        | _ ->
                                            return Ok (new WsClient(transport, readBuf, negotiated))
                          with ex ->
                            if not (isNull transport) then transport.Abort()
                            if not (isNull readBuf) then (readBuf :> IDisposable).Dispose()
                            if not (isNull linked) && linked.IsCancellationRequested && not ct.IsCancellationRequested then
                                return Error TimedOut
                            else
                                return Error (Http1Framing.mapTransportError uri ex)
                        finally
                            if not (isNull linked) then linked.Dispose()
        }
