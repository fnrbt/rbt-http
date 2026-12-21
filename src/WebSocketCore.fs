namespace Rbt.Http.WebSocket

open System
#if !RBT
open System.Buffers
open System.Text
#endif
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
    /// Apply RFC 6455 4-byte XOR mask in-place (with a 64-bit word fast path on .NET).
    let maskInPlace (data: Span<byte>) (maskKey: ReadOnlySpan<byte>) =
        let n = data.Length
        let mutable i = 0
#if !RBT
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
#endif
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

    /// Encode an RFC 6455 frame into a newly allocated byte[].
    /// If `maskKey` is empty, writes an unmasked frame; if `maskKey.Length = 4`, masks the payload.
    let encodeFrameBytes (rawOpcode: byte) (fin: bool) (maskKey: byte[]) (payload: byte[]) (off: int) (len: int) : byte[] =
        let masked = maskKey.Length = 4
        let hdrSize = frameHeaderSize len masked
        let out = Array.zeroCreate<byte> (hdrSize + len)
        out.[0] <- (if fin then 0x80uy else 0x00uy) ||| (rawOpcode &&& 0x0Fuy)
        let maskBit = if masked then 0x80uy else 0x00uy
        let mutable p = 1
        if len < 126 then
            out.[p] <- maskBit ||| byte len
            p <- p + 1
        elif len <= 65535 then
            out.[p] <- maskBit ||| 126uy
            out.[p + 1] <- byte (len >>> 8)
            out.[p + 2] <- byte len
            p <- p + 3
        else
            out.[p] <- maskBit ||| 127uy
            let ulen = uint64 len
            for k = 0 to 7 do
                out.[p + 1 + k] <- byte (ulen >>> (8 * (7 - k)))
            p <- p + 9
        if masked then
            out.[p] <- maskKey.[0]
            out.[p + 1] <- maskKey.[1]
            out.[p + 2] <- maskKey.[2]
            out.[p + 3] <- maskKey.[3]
            p <- p + 4
            for i = 0 to len - 1 do
                out.[p + i] <- payload.[off + i] ^^^ maskKey.[i &&& 3]
        elif len > 0 then
            RbtBytes.copy payload off out p len
        out

    /// Encode an RFC 6455 frame into `dest`. If `maskKey` is empty, writes an unmasked frame;
    /// if `maskKey.Length = 4`, writes a masked frame and XOR-masks the payload in place.
    let encodeFrame (rawOpcode: byte) (fin: bool) (maskKey: ReadOnlySpan<byte>) (payload: ReadOnlySpan<byte>) (dest: SlabBuffer) =
        let masked = not maskKey.IsEmpty
        if masked && maskKey.Length <> 4 then
            raise (ArgumentException("WebSocket mask key must be empty or 4 bytes", "maskKey"))
        let len = payload.Length
        let headerSize = frameHeaderSize len masked
        let total = headerSize + len
#if RBT
        let dst = dest.GetWritableArray(total)
        let baseOff = dest.WriteOffset
        dst.[baseOff] <- (if fin then 0x80uy else 0x00uy) ||| (rawOpcode &&& 0x0Fuy)
        let maskBit = if masked then 0x80uy else 0x00uy
        let mutable off = baseOff + 1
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
            for k = 0 to 7 do
                dst.[off + 1 + k] <- byte (ulen >>> (8 * (7 - k)))
            off <- off + 9
        if masked then
            dst.[off] <- maskKey.[0]
            dst.[off + 1] <- maskKey.[1]
            dst.[off + 2] <- maskKey.[2]
            dst.[off + 3] <- maskKey.[3]
            off <- off + 4
            for i = 0 to len - 1 do
                dst.[off + i] <- payload.[i] ^^^ maskKey.[i &&& 3]
        elif len > 0 then
            for i = 0 to len - 1 do
                dst.[off + i] <- payload.[i]
        dest.Advance(total)
#else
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
        dest.Advance(total)
#endif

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
#if RBT
                    let arr = Array.zeroCreate<byte> rSpan.Length
                    for i = 0 to rSpan.Length - 1 do
                        arr.[i] <- rSpan.[i]
                    Ok (code, TextEncoding.decodeUtf8Lossy arr 0 arr.Length)
#else
                    Ok (code, Encoding.UTF8.GetString(rSpan))
#endif

    /// Encode an RFC 6455 close frame payload (truncating UTF-8 reason to <= 123 bytes).
    let buildClosePayload (code: uint16) (reason: string) : byte[] =
#if RBT
        let reasonBytes = TextEncoding.encodeUtf8 reason
        let len = min 123 reasonBytes.Length
        let payload = Array.zeroCreate<byte> (2 + len)
        payload.[0] <- byte (code >>> 8)
        payload.[1] <- byte code
        if len > 0 then
            RbtBytes.copy reasonBytes 0 payload 2 len
        payload
#else
        let reasonBytes = if String.IsNullOrEmpty reason then Array.empty<byte> else Encoding.UTF8.GetBytes(reason)
        let len = min 123 reasonBytes.Length
        let payload = Array.zeroCreate<byte> (2 + len)
        payload.[0] <- byte (code >>> 8)
        payload.[1] <- byte code
        if len > 0 then
            Array.Copy(reasonBytes, 0, payload, 2, len)
        payload
#endif

#if RBT
    let private trimWs (s: string) : string =
        if isNull s || s.Length = 0 then ""
        else
            let mutable a = 0
            let mutable b = s.Length
            while a < b && (s.[a] = ' ' || s.[a] = '\t' || s.[a] = '\r' || s.[a] = '\n') do a <- a + 1
            while b > a && (s.[b - 1] = ' ' || s.[b - 1] = '\t' || s.[b - 1] = '\r' || s.[b - 1] = '\n') do b <- b - 1
            if a = 0 && b = s.Length then s
            elif a >= b then ""
            else
                let chars = Array.zeroCreate<char> (b - a)
                for i = 0 to b - a - 1 do chars.[i] <- s.[a + i]
                String(chars)

    let private intToAscii (value: int) : string =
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
#endif

    /// Serialize an RFC 6455 HTTP/1.1 opening handshake request into `dest`.
    /// Returns the trimmed non-empty subprotocol list requested.
    let writeUpgradeRequest (pathAndQuery: string) (authority: string) (secKey: string)
                            (subprotocols: string list) (extraHeaders: (string * string) list)
                            (dest: SlabBuffer) : Result<string list, string> =
        let pq = if isNull pathAndQuery || pathAndQuery.Length = 0 then "/" else pathAndQuery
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
#if RBT
                    let cleanProtos =
                        subprotocols
                        |> List.map trimWs
                        |> List.filter (fun s -> s <> "")
#else
                    let cleanProtos =
                        subprotocols
                        |> List.map (fun s -> s.Trim())
                        |> List.filter (fun s -> s <> "")
#endif
                    let mutable err : string option = None
                    if not cleanProtos.IsEmpty then
#if RBT
                        let mutable joined = ""
                        let mutable first = true
                        for p in cleanProtos do
                            if first then joined <- p; first <- false
                            else joined <- joined + ", " + p
#else
                        let joined = String.Join(", ", cleanProtos)
#endif
                        match HeaderWriter.writeHeaderLiteral (HeaderNames.SecWebSocketProtocol()) joined dest with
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
#if RBT
            Error ("WebSocket upgrade rejected: HTTP " + intToAscii status + " " + reason.ToAsciiString())
#else
            Error ("WebSocket upgrade rejected: HTTP " + string status + " " + reason.ToAsciiString())
#endif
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
                    Error ("Server negotiated unrequested WebSocket subprotocol: " + p)
                | _ ->
                    Ok negotiated
