namespace Rbt.Http.WebSocket

open System
open System.Buffers
open System.Text
open Rbt.Http

[<Struct>]
type WsOpcode =
    | Text
    | Binary

[<Struct>]
type WsFrame =
    | Data of opcode: WsOpcode * payload: ReadOnlyMemory<byte> * fin: bool
    | Close of code: uint16 * reason: string

[<Struct>]
type WsFrameHeader =
    { Fin: bool
      Opcode: byte
      Rsv: int
      Masked: bool
      HeaderLength: int
      PayloadLength: uint64
      MaskKeyOffset: int }

[<Struct>]
type WsPeekHeaderResult =
    | NeedMoreHeader
    | HeaderOk of header: WsFrameHeader
    | HeaderError of message: string

/// Pure sans-I/O RFC 6455 WebSocket frame encoding/decoding, masking, and handshake helpers.
/// Contains zero async, socket, TLS, System.IO, or cryptographic RNG calls.
module WebSocketCore =
    /// Apply RFC 6455 4-byte XOR mask in-place with a 64-bit word fast path.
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

    /// Compute the wire size of an RFC 6455 frame header (including 4-byte mask key if masked).
    let frameHeaderSize (payloadLength: int) (masked: bool) =
        let baseLen =
            if payloadLength < 126 then 2
            elif payloadLength <= 65535 then 4
            else 10
        if masked then baseLen + 4 else baseLen

    /// Encode an RFC 6455 frame into `dest`. If `maskKey` is empty, writes an unmasked frame;
    /// if `maskKey.Length = 4`, writes a masked frame and XOR-masks the payload in place.
    let encodeFrame (rawOpcode: byte) (fin: bool) (maskKey: ReadOnlySpan<byte>) (payload: ReadOnlySpan<byte>) (dest: SlabBuffer) =
        let masked = not maskKey.IsEmpty
        if masked && maskKey.Length <> 4 then
            raise (ArgumentException("WebSocket mask key must be empty or 4 bytes", "maskKey"))
        let len = payload.Length
        let headerSize = frameHeaderSize len masked
        let total = headerSize + len
        let dst = dest.GetWritableSpan(total)
        dst.[0] <- (if fin then 0x80uy else 0x00uy) ||| (rawOpcode &&& 0x0Fuy)
        let maskBit = if masked then 0x80uy else 0x00uy
        let mutable off = 1
        if len < 126 then
            dst.[off] <- maskBit ||| byte len
            off <- off + 1
        elif len <= 65535 then
            dst.[off] <- maskBit ||| 126uy
            dst.[off + 1] <- byte (len >>> 8)
            dst.[off + 2] <- byte len
            off <- off + 3
        else
            dst.[off] <- maskBit ||| 127uy
            let ulen = uint64 len
            for k in 0 .. 7 do
                dst.[off + 1 + k] <- byte (ulen >>> (8 * (7 - k)))
            off <- off + 9
        if masked then
            maskKey.CopyTo(dst.Slice(off, 4))
            off <- off + 4
        if len > 0 then
            let payloadSpan = dst.Slice(off, len)
            payload.CopyTo(payloadSpan)
            if masked then
                maskInPlace payloadSpan maskKey
        (dest :> IBufferWriter<byte>).Advance(total)

    /// Inspect the leading bytes of an RFC 6455 frame header without consuming input.
    /// When `expectUnmasked` is true (client receiving from server), rejects masked frames.
    let tryPeekFrameHeader (sp: ReadOnlySpan<byte>) (expectUnmasked: bool) : WsPeekHeaderResult =
        if sp.Length < 2 then
            NeedMoreHeader
        else
            let b0 = sp.[0]
            let b1 = sp.[1]
            let fin = (b0 &&& 0x80uy) <> 0uy
            let rsv = int (b0 &&& 0x70uy)
            let opcode = b0 &&& 0x0Fuy
            let masked = (b1 &&& 0x80uy) <> 0uy
            let len7 = int (b1 &&& 0x7Fuy)
            if rsv <> 0 then
                HeaderError "WebSocket frame has non-zero RSV bits"
            elif expectUnmasked && masked then
                HeaderError "Server sent masked WebSocket frame"
            else
                let maskLen = if masked then 4 else 0
                if len7 < 126 then
                    let totalHdr = 2 + maskLen
                    if sp.Length < totalHdr then NeedMoreHeader
                    else
                        HeaderOk
                            { Fin = fin
                              Opcode = opcode
                              Rsv = 0
                              Masked = masked
                              HeaderLength = totalHdr
                              PayloadLength = uint64 len7
                              MaskKeyOffset = if masked then 2 else -1 }
                elif len7 = 126 then
                    let totalHdr = 4 + maskLen
                    if sp.Length < totalHdr then NeedMoreHeader
                    else
                        let ext = (uint64 sp.[2] <<< 8) ||| uint64 sp.[3]
                        HeaderOk
                            { Fin = fin
                              Opcode = opcode
                              Rsv = 0
                              Masked = masked
                              HeaderLength = totalHdr
                              PayloadLength = ext
                              MaskKeyOffset = if masked then 4 else -1 }
                else
                    let totalHdr = 10 + maskLen
                    if sp.Length < totalHdr then NeedMoreHeader
                    else
                        let mutable ext = 0UL
                        for k in 0 .. 7 do
                            ext <- (ext <<< 8) ||| uint64 sp.[2 + k]
                        if (ext &&& 0x8000000000000000UL) <> 0UL then
                            HeaderError "Invalid WebSocket 64-bit payload length"
                        else
                            HeaderOk
                                { Fin = fin
                                  Opcode = opcode
                                  Rsv = 0
                                  Masked = masked
                                  HeaderLength = totalHdr
                                  PayloadLength = ext
                                  MaskKeyOffset = if masked then 10 else -1 }

    /// Decode an RFC 6455 close frame payload (validating length and UTF-8 reason).
    let parseClosePayload (payload: ReadOnlySpan<byte>) : Result<uint16 * string, string> =
        if payload.Length = 1 then
            Error "Invalid 1-byte WebSocket close payload"
        elif payload.IsEmpty then
            Ok (1005us, "")
        else
            let code = (uint16 payload.[0] <<< 8) ||| uint16 payload.[1]
            if payload.Length = 2 then
                Ok (code, "")
            else
                let rSpan = payload.Slice(2)
                let v = TextEncoding.Utf8StreamValidator()
                if not (v.ValidateFinal rSpan) then
                    Error "Invalid UTF-8 in WebSocket close reason"
                else
                    Ok (code, Encoding.UTF8.GetString(rSpan))

    /// Encode an RFC 6455 close frame payload (truncating UTF-8 reason to <= 123 bytes).
    let buildClosePayload (code: uint16) (reason: string) : byte[] =
        let reasonBytes = if String.IsNullOrEmpty reason then Array.empty<byte> else Encoding.UTF8.GetBytes(reason)
        let len = min 123 reasonBytes.Length
        let payload = Array.zeroCreate<byte> (2 + len)
        payload.[0] <- byte (code >>> 8)
        payload.[1] <- byte code
        if len > 0 then
            Array.Copy(reasonBytes, 0, payload, 2, len)
        payload

    /// Serialize an RFC 6455 HTTP/1.1 opening handshake request into `dest`.
    /// Returns the trimmed non-empty subprotocol list requested.
    let writeUpgradeRequest (pathAndQuery: string) (authority: string) (secKey: string)
                            (subprotocols: string list) (extraHeaders: (string * string) list)
                            (dest: SlabBuffer) : Result<string list, string> =
        let pq = if String.IsNullOrEmpty pathAndQuery then "/" else pathAndQuery
        match HeaderWriter.writeRequestLine "GET" pq dest with
        | Error msg -> Error msg
        | Ok () ->
            match HeaderWriter.writeHeaderLiteral (HeaderNames.Host()) authority dest with
            | Error msg -> Error msg
            | Ok () ->
                HeaderWriter.writeHeaderPairLiteral (HeaderNames.Upgrade()) "websocket"B dest
                HeaderWriter.writeHeaderPairLiteral (HeaderNames.Connection()) "Upgrade"B dest
                match HeaderWriter.writeHeaderLiteral (HeaderNames.SecWebSocketKey()) secKey dest with
                | Error msg -> Error msg
                | Ok () ->
                    HeaderWriter.writeHeaderPairLiteral (HeaderNames.SecWebSocketVersion()) "13"B dest
                    let cleanProtos =
                        subprotocols
                        |> List.map (fun s -> s.Trim())
                        |> List.filter (fun s -> s <> "")
                    let mutable err : string option = None
                    if not cleanProtos.IsEmpty then
                        match HeaderWriter.writeHeaderLiteral (HeaderNames.SecWebSocketProtocol()) (String.Join(", ", cleanProtos)) dest with
                        | Error msg -> err <- Some msg
                        | Ok () -> ()
                    for (name, value) in extraHeaders do
                        if err.IsNone then
                            match HeaderWriter.writeHeader name value dest with
                            | Error msg -> err <- Some msg
                            | Ok () -> ()
                    match err with
                    | Some msg -> Error msg
                    | None ->
                        HeaderWriter.writeEndOfHeaders dest
                        Ok cleanProtos

    /// Validate an RFC 6455 HTTP 101 opening handshake response.
    /// Returns the negotiated subprotocol (if any).
    let validateUpgradeResponse (status: int) (reason: ByteView) (headers: HeaderBlock)
                                (expectedAccept: string) (requestedSubprotocols: string list)
                                : Result<string option, string> =
        if status <> 101 then
            Error $"WebSocket upgrade rejected: HTTP {status} {reason.ToAsciiString()}"
        elif not (headers.HasTokenIgnoreCase(HeaderNames.Upgrade(), "websocket"B))
             || not (headers.HasTokenIgnoreCase(HeaderNames.Connection(), "upgrade"B)) then
            Error "WebSocket upgrade response missing Upgrade/Connection headers"
        else
            let acceptOk =
                match headers.TryGetFirst(HeaderNames.SecWebSocketAccept()) with
                | ValueSome v -> v.ToAsciiString() = expectedAccept
                | ValueNone -> false
            if not acceptOk then
                Error "WebSocket Sec-WebSocket-Accept mismatch"
            else
                let negotiated = headers.TryGetString(HeaderNames.SecWebSocketProtocol())
                match negotiated with
                | Some p when not (requestedSubprotocols |> List.exists (fun req -> req = p)) ->
                    Error $"Server negotiated unrequested WebSocket subprotocol: {p}"
                | _ ->
                    Ok negotiated
