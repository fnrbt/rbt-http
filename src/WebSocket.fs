namespace Rbt.Http.WebSocket

open System
open System.Buffers
open System.IO
open System.Security.Cryptography
open System.Threading
open System.Threading.Tasks
open Fsssl.TlsPipeline
open Rbt.Http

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

    let encodeMaskedFrame (rawOpcode: byte) (fin: bool) (payload: ReadOnlySpan<byte>) (dest: SlabBuffer) =
        let maskKey = Array.zeroCreate<byte> 4
        RandomNumberGenerator.Fill(maskKey)
        dest.Clear()
        WebSocketCore.encodeFrame rawOpcode fin (ReadOnlySpan<byte>(maskKey)) payload dest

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
                            let mutable hdr = Unchecked.defaultof<WsFrameHeader>
                            let mutable headerReady = false
                            while not headerReady do
                                match WebSocketCore.tryPeekFrameHeader readBuf.ReadableSpan true with
                                | HeaderError msg -> raise (InvalidDataException(msg))
                                | NeedMoreHeader ->
                                    do! ensureBytesAsync (max 2 (readBuf.ReadableLength + 1)) ct
                                | HeaderOk h ->
                                    hdr <- h
                                    headerReady <- true

                            let fin = hdr.Fin
                            let headerLen = hdr.HeaderLength
                            let opcode = hdr.Opcode
                            let payloadLen = hdr.PayloadLength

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
                                    match WebSocketCore.parseClosePayload (ReadOnlySpan<byte>(payloadCopy)) with
                                    | Error msg -> raise (InvalidDataException(msg))
                                    | Ok (code, reason) -> result <- ValueSome (Ok (Close(code, reason)))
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
                    let payload = WebSocketCore.buildClosePayload code reason
                    do! sendRawFrameAsync 0x08uy true (ReadOnlyMemory<byte>(payload)) ct
                with _ -> ()
        })

    member _.Abort() = abortInternal ()

    interface IDisposable with
        member _.Dispose() = abortInternal ()

    static member private ComputeAcceptKey(keyBase64: string) : string =
        let combined = System.Text.Encoding.ASCII.GetBytes(keyBase64 + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")
        let digest = SHA1.HashData(combined)
        Convert.ToBase64String(digest)

    /// Connect and perform RFC 6455 opening handshake over plain TCP or Rbt.Tls using the default INetCapability.
    static member ConnectAsync(tlsCtx: TlsClientContext, proxyConfig: ProxyConfig, options: WsConnectOptions, ct: CancellationToken) : Task<Result<WsClient, FetchError>> =
        WsClient.ConnectAsync(tlsCtx, proxyConfig, options, DotNetNetCapability.Default, ct)

    /// Connect and perform RFC 6455 opening handshake over plain TCP or Rbt.Tls using an interceptible INetCapability.
    static member ConnectAsync(tlsCtx: TlsClientContext, proxyConfig: ProxyConfig, options: WsConnectOptions, netCap: INetCapability, ct: CancellationToken) : Task<Result<WsClient, FetchError>> =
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
                            let! t = TransportConnector.connectAsync netCap tlsCtx isTls uri.IdnHost uri.Port proxy effCt
                            transport <- t
                            readBuf <- new SlabBuffer(16384)

                            let keyBytes = Array.zeroCreate<byte> 16
                            RandomNumberGenerator.Fill(keyBytes)
                            let secKey = Convert.ToBase64String(keyBytes)
                            let expectedAccept = WsClient.ComputeAcceptKey secKey

                            use reqBuf = new SlabBuffer(1024)
                            let authority = Http1Core.formatHostAuthority uri
                            let cleanProtos =
                                WebSocketCore.writeUpgradeRequest uri.PathAndQuery authority secKey options.Subprotocols options.Headers reqBuf
                                |> Result.defaultWith failwith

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
                                match WebSocketCore.validateUpgradeResponse status reason headers expectedAccept cleanProtos with
                                | Error msg ->
                                    transport.Abort()
                                    (readBuf :> IDisposable).Dispose()
                                    return Error (ProtocolError msg)
                                | Ok negotiated ->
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
