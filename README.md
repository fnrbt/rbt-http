# Rbt.Http

Zero-copy HTTP/1.1 client, proxy tunneling (`HTTP CONNECT`, `SOCKS5`), streaming
decompression (`br`, `gzip`, `deflate`), streaming character encoding/decoding,
and full-duplex RFC 6455 WebSocket client written in idiomatic F# directly over
`Rbt.Tls` (`Fsssl.TlsPipeline`).

No `System.Net.Http`, no `System.Net.WebSockets`, and no `SslStream`.

## Pipeline Architecture

- `BufferPipe.fs` — `SlabBuffer` (`IBufferWriter<byte>` backed by `ArrayPool<byte>.Shared`) and `[<Struct>] ByteView` slices.
- `Encoding.fs` — zero-copy ASCII/UTF-8 header & body writers, BOM/charset sniffing over spans, `IncrementalTextDecoder`, and RFC 3629 `Utf8StreamValidator`.
- `Headers.fs` — pooled `HeaderBlock` / `[<Struct>] HeaderView`, strict RFC 9112 parser, and zero-alloc `HeaderWriter`.
- `Transport.fs` — `PlainSocketTransport`, `TlsByteTransport` (over `Rbt.Tls` `TlsPipeline`), `ProxyResolution`, and `HTTP CONNECT` / `SOCKS5` tunneling.
- `Decompress.fs` — Span-native `BrotliDecoder` and streaming `gzip`/`deflate` readers with chained encoding support.
- `Http1.fs` — origin-keyed keep-alive `ConnectionPool` (strict cleartext/TLS isolation), zero-copy `Content-Length`, incremental `Chunked`, and EOF body readers, strict smuggling checks.
- `WebSocket.fs` — full-duplex RFC 6455 client with independent read/write gates, 64-bit XOR masking, auto Pong, incremental UTF-8 validation, and zero-copy payload views.
- `Client.fs` — `FetchClient`, redirect policy (no HTTPS→HTTP downgrade), per-hop hooks, and ergonomic `Request.*` / `Body.*` pipeline modules.
