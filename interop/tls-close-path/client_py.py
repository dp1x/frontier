#!/usr/bin/env python3
"""Python ssl receiver driver for the TLS close-path matrix.

Three modes exercise three different API layers, so a difference between them
is attributable to the ssl module rather than to this read loop:

  default  ssl.SSLSocket.recv()        (suppress_ragged_eofs=True, the default)
  strict   ssl.SSLSocket.recv()        (suppress_ragged_eofs=False)
  bioa     ssl.SSLObject.read()        (no suppression machinery at all)

After the TLS read loop ends, the driver writes to the *raw* TCP socket. A
successful write that the server receives proves the transport was only
half-closed (FIN), not reset.
"""

import argparse
import json
import socket
import ssl
import sys
import time

CTX = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
CTX.check_hostname = False
CTX.verify_mode = ssl.CERT_NONE
CTX.minimum_version = ssl.TLSVersion.TLSv1_3

PROBE = b"PROBE-AFTER-EOF"


def describe(exc):
    return {
        "exc_type": type(exc).__name__,
        "exc_module": type(exc).__module__,
        "exc_str": str(exc),
        "errno": getattr(exc, "errno", None),
        "reason": getattr(exc, "reason", None),
    }


def classify(exc, res):
    info = describe(exc)
    res["error"] = info
    if isinstance(exc, ssl.SSLEOFError):
        res["api_result"] = "EOF_ERROR"
    elif isinstance(exc, ssl.SSLZeroReturnError):
        res["api_result"] = "EOF_CLEAN"
    elif isinstance(exc, (ConnectionResetError, ConnectionAbortedError)) or info["errno"] in (
        10054,
        104,
    ):
        res["api_result"] = "RESET"
    elif isinstance(exc, ssl.SSLError):
        res["api_result"] = "SSL_ERROR"
    elif isinstance(exc, (socket.timeout, TimeoutError)):
        res["api_result"] = "TIMEOUT"
    else:
        res["api_result"] = "OTHER_ERROR"


def handshake_failed(exc, res):
    res["handshake"] = "failed"
    classify(exc, res)
    if res["api_result"] not in ("EOF_ERROR", "RESET"):
        res["api_result"] = "HANDSHAKE_" + res["api_result"]
    else:
        res["api_result"] = "HANDSHAKE_EOF" if res["api_result"] == "EOF_ERROR" else "RESET"


def probe(raw, res):
    try:
        raw.settimeout(1.0)
        n = raw.send(PROBE)
        res["post_eof_probe"] = {"ok": True, "sent": n}
    except Exception as exc:  # noqa: BLE001
        res["post_eof_probe"] = {
            "ok": False,
            "exc_type": type(exc).__name__,
            "exc_str": str(exc),
            "errno": getattr(exc, "errno", None),
        }


def linger_close(sock, seconds=0.3):
    """Lets the probe reach the peer, then drains before closing.

    Closing a socket that still has unread received data makes Windows send
    RST, which can discard the probe bytes we just queued.
    """
    time.sleep(0.03)
    sock.settimeout(seconds)
    try:
        while sock.recv(65536):
            pass
    except OSError:
        pass
    try:
        sock.close()
    except OSError:
        pass


def run_socket(args, res):
    raw = socket.create_connection((args.host, args.port), timeout=args.timeout)
    raw.settimeout(args.timeout)
    # wrap_socket detaches `raw`; a dup keeps a handle on the same TCP
    # connection for the post-EOF transport probe.
    probe_sock = raw.dup()
    suppress = args.mode != "strict"
    try:
        sock = CTX.wrap_socket(raw, server_hostname="localhost", suppress_ragged_eofs=suppress)
    except Exception as exc:  # noqa: BLE001
        handshake_failed(exc, res)
        raw.close()
        probe_sock.close()
        return
    res["handshake"] = "ok"
    res["negotiated"] = {
        "version": sock.version(),
        "cipher": sock.cipher()[0] if sock.cipher() else None,
    }
    try:
        while True:
            chunk = sock.recv(65536)
            if not chunk:
                res["chunks"].append({"n": 0, "terminal": "clean-eof"})
                res["api_result"] = "EOF_CLEAN"
                break
            res["chunks"].append({"n": len(chunk), "hex": chunk.hex()})
            res["bytes_delivered"] += len(chunk)
    except Exception as exc:  # noqa: BLE001
        classify(exc, res)
    # Transport liveness probe must run before the ssl object is closed.
    probe(probe_sock, res)
    linger_close(probe_sock)
    try:
        sock.close()
    except Exception:  # noqa: BLE001
        pass


def run_bioa(args, res):
    raw = socket.create_connection((args.host, args.port), timeout=args.timeout)
    raw.settimeout(args.timeout)
    inb, outb = ssl.MemoryBIO(), ssl.MemoryBIO()
    obj = CTX.wrap_bio(inb, outb, server_hostname="localhost")

    def flush():
        data = outb.read()
        if data:
            raw.sendall(data)
        return data

    while True:
        try:
            obj.do_handshake()
            flush()
            break
        except ssl.SSLWantReadError:
            flush()
            data = raw.recv(65536)
            if data:
                inb.write(data)
            else:
                inb.write_eof()
        except Exception as exc:  # noqa: BLE001
            handshake_failed(exc, res)
            try:
                flush()  # emit any alert OpenSSL queued for the peer
            except OSError:
                pass
            raw.close()
            return
    res["handshake"] = "ok"
    res["negotiated"] = {
        "version": obj.version(),
        "cipher": obj.cipher()[0] if obj.cipher() else None,
    }
    try:
        while True:
            try:
                chunk = obj.read(65536)
            except ssl.SSLWantReadError:
                flush()
                data = raw.recv(65536)
                if data:
                    inb.write(data)
                else:
                    inb.write_eof()
                continue
            if not chunk:
                res["chunks"].append({"n": 0, "terminal": "clean-eof"})
                res["api_result"] = "EOF_CLEAN"
                break
            res["chunks"].append({"n": len(chunk), "hex": chunk.hex()})
            res["bytes_delivered"] += len(chunk)
            flush()
    except Exception as exc:  # noqa: BLE001
        classify(exc, res)
    try:
        flush()  # emit any alert OpenSSL queued for the peer
    except OSError:
        pass
    probe(raw, res)
    linger_close(raw)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, required=True)
    ap.add_argument("--mode", choices=["default", "strict", "bioa"], default="default")
    ap.add_argument("--out", required=True)
    ap.add_argument("--keylog", default="")
    ap.add_argument("--timeout", type=float, default=10.0)
    args = ap.parse_args()
    if args.keylog:
        CTX.keylog_filename = args.keylog

    res = {
        "client": f"python-ssl/{args.mode}",
        "python": sys.version.split()[0],
        "openssl": ssl.OPENSSL_VERSION,
        "mode": args.mode,
        "handshake": None,
        "bytes_delivered": 0,
        "chunks": [],
        "api_result": None,
        "error": None,
    }
    t0 = time.time()
    if args.mode == "bioa":
        run_bioa(args, res)
    else:
        run_socket(args, res)
    res["elapsed_s"] = round(time.time() - t0, 3)
    json.dump(res, open(args.out, "w"), indent=1)
    print(json.dumps(res))
    return 0


if __name__ == "__main__":
    sys.exit(main())
