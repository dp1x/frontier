#!/usr/bin/env python3
"""Synthetic TLS 1.3 server with record-level control over the close path.

The point of this server is that it owns every byte it sends after the
handshake, so a case can end the TCP connection at an exact offset (record
boundary, mid-record) and can emit records that a real server API will not
produce (application_data after close_notify). A real server implementation
would put its own close logic between the test and the wire.

Only `cryptography` is used for X25519, ECDSA and AEAD; the TLS 1.3 handshake
and record layer are built here so the scripted fault is the only variable.

Wire trace (JSON) records the exact post-handshake byte stream, the record
boundaries, and the offset at which FIN/RST was issued.
"""

import argparse
import datetime
import hashlib
import hmac
import json
import socket
import struct
import sys
import time

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, x25519
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305
from cryptography.x509.oid import NameOID

# suite_id -> (hashlib ctor, key_len, aead kind)
SUITES = {
    0x1301: (hashlib.sha256, 16, "aes"),   # TLS_AES_128_GCM_SHA256
    0x1302: (hashlib.sha384, 32, "aes"),   # TLS_AES_256_GCM_SHA384
    0x1303: (hashlib.sha256, 32, "chacha"),  # TLS_CHACHA20_POLY1305_SHA256
}
# Server preference: first entry offered by the client wins.
SUITE_PREF = [0x1301, 0x1303, 0x1302]

CT_CHANGE_CIPHER_SPEC = 20
CT_ALERT = 21
CT_HANDSHAKE = 22
CT_APPDATA = 23

HS_CLIENT_HELLO = 1
HS_SERVER_HELLO = 2
HS_ENCRYPTED_EXTENSIONS = 8
HS_CERTIFICATE = 11
HS_CERTIFICATE_VERIFY = 15
HS_FINISHED = 20

EXT_SUPPORTED_VERSIONS = 0x002B
EXT_KEY_SHARE = 0x0033

GROUP_X25519 = 0x001D
SIG_ECDSA_P256_SHA256 = 0x0403

# Distinct, self-describing payloads so "delivered bytes" is unambiguous.
P0 = b"A" * 32
P1 = b"B" * 32


# --------------------------------------------------------------------------
# key schedule (RFC 8446 section 7.1)
# --------------------------------------------------------------------------

def hkdf_extract(salt, ikm, hfun):
    hlen = hfun().digest_size
    if not salt:
        salt = b"\x00" * hlen
    return hmac.new(salt, ikm, hfun).digest()


def hkdf_expand(prk, info, length, hfun):
    out = b""
    t = b""
    i = 1
    while len(out) < length:
        t = hmac.new(prk, t + info + bytes([i]), hfun).digest()
        out += t
        i += 1
    return out[:length]


def expand_label(secret, label, context, length, hfun):
    full = b"tls13 " + label
    hkdf_label = (
        length.to_bytes(2, "big")
        + bytes([len(full)])
        + full
        + bytes([len(context)])
        + context
    )
    return hkdf_expand(secret, hkdf_label, length, hfun)


def derive_secret(secret, label, transcript, hfun):
    return expand_label(secret, label, hfun(transcript).digest(), hfun().digest_size, hfun)


def xor_nonce(iv, seq):
    return bytes(a ^ b for a, b in zip(iv, seq.to_bytes(12, "big"), strict=True))


class RecordProt:
    """TLS 1.3 record protection for one direction/epoch."""

    def __init__(self, secret, suite_id, seq=0):
        hfun, key_len, kind = SUITES[suite_id]
        self.hfun = hfun
        self.key = expand_label(secret, b"key", b"", key_len, hfun)
        self.iv = expand_label(secret, b"iv", b"", 12, hfun)
        self.seq = seq
        self.aead = AESGCM(self.key) if kind == "aes" else ChaCha20Poly1305(self.key)

    def seal(self, content, ctype):
        inner = content + bytes([ctype])
        ct_len = len(inner) + 16
        # All TLS 1.3 protected records use the application_data outer type.
        hdr = bytes([CT_APPDATA, 3, 3]) + ct_len.to_bytes(2, "big")
        nonce = xor_nonce(self.iv, self.seq)
        ct = self.aead.encrypt(nonce, inner, hdr)
        self.seq += 1
        return hdr + ct

    def unseal(self, hdr, ct):
        nonce = xor_nonce(self.iv, self.seq)
        inner = self.aead.decrypt(nonce, ct, hdr)
        self.seq += 1
        return inner[:-1], inner[-1]


def hs_msg(msg_type, body):
    return bytes([msg_type]) + len(body).to_bytes(3, "big") + body


def plain_record(content, ctype=CT_HANDSHAKE):
    return bytes([ctype, 3, 3]) + len(content).to_bytes(2, "big") + content


# --------------------------------------------------------------------------
# certificate (self-signed P-256; clients run with verification disabled)
# --------------------------------------------------------------------------

def make_cert():
    key = ec.generate_private_key(ec.SECP256R1())
    now = datetime.datetime.now(datetime.UTC)
    name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "tls-close-path")])
    cert = (
        x509.CertificateBuilder()
        .subject_name(name)
        .issuer_name(name)
        .public_key(key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(now - datetime.timedelta(days=1))
        .not_valid_after(now + datetime.timedelta(days=1))
        .add_extension(
            x509.SubjectAlternativeName([x509.DNSName("localhost")]), critical=False
        )
        .sign(key, hashes.SHA256())
    )
    return key, cert.public_bytes(serialization.Encoding.DER)


# --------------------------------------------------------------------------
# ClientHello parsing
# --------------------------------------------------------------------------

class ClientHello:
    def __init__(self, body):
        self.body = body
        p = 0
        self.legacy_version = int.from_bytes(body[p:p + 2], "big")
        p += 2
        p += 32  # random
        sid_len = body[p]
        p += 1
        self.session_id = body[p:p + sid_len]
        p += sid_len
        cs_len = int.from_bytes(body[p:p + 2], "big")
        p += 2
        self.cipher_suites = [
            int.from_bytes(body[p + i:p + i + 2], "big") for i in range(0, cs_len, 2)
        ]
        p += cs_len
        comp_len = body[p]
        p += 1 + comp_len
        ext_total = int.from_bytes(body[p:p + 2], "big")
        p += 2
        end = p + ext_total
        self.extensions = {}
        while p + 4 <= end:
            et = int.from_bytes(body[p:p + 2], "big")
            el = int.from_bytes(body[p + 2:p + 4], "big")
            p += 4
            self.extensions[et] = body[p:p + el]
            p += el
        self.key_share = self._key_share()

    def _key_share(self):
        data = self.extensions.get(EXT_KEY_SHARE)
        self.share_groups = []
        if data is None:
            return None
        p = 0
        total = int.from_bytes(data[p:p + 2], "big")
        p += 2
        end = p + total
        while p + 4 <= end:
            group = int.from_bytes(data[p:p + 2], "big")
            klen = int.from_bytes(data[p + 2:p + 4], "big")
            p += 4
            share = data[p:p + klen]
            p += klen
            self.share_groups.append((group, klen))
            if group == GROUP_X25519:
                self.x25519_share = share
        return getattr(self, "x25519_share", None)


# --------------------------------------------------------------------------
# server
# --------------------------------------------------------------------------

class Wire:
    """Sends bytes and records an exact offset trace."""

    def __init__(self, sock):
        self.sock = sock
        self.offset = 0
        self.actions = []
        self.post_handshake = bytearray()
        self.diag = []
        self.secrets = {}

    def send(self, data, label, in_handshake=True):
        self.sock.sendall(data)
        self.actions.append(
            {"label": label, "offset": self.offset, "length": len(data),
             "handshake_phase": in_handshake}
        )
        if not in_handshake:
            self.post_handshake += data
        self.offset += len(data)

    def send_record(self, record, label, in_handshake=True):
        self.send(record, label, in_handshake)


def read_record(sock, buf):
    """Reads one record; returns (type, version, body, raw_header)."""
    while len(buf) < 5:
        chunk = sock.recv(65536)
        if not chunk:
            raise EOFError("peer closed while reading record header")
        buf += chunk
    ctype, ver, length = buf[0], int.from_bytes(buf[1:3], "big"), int.from_bytes(buf[3:5], "big")
    hdr = bytes(buf[:5])
    while len(buf) < 5 + length:
        chunk = sock.recv(65536)
        if not chunk:
            raise EOFError("peer closed mid-record")
        buf += chunk
    body = bytes(buf[5:5 + length])
    del buf[:5 + length]
    return ctype, ver, body, hdr


def read_client_hello(sock, buf):
    """Reads records until a complete ClientHello handshake message arrives."""
    while True:
        ctype, _ver, body, _hdr = read_record(sock, buf)
        if ctype == CT_CHANGE_CIPHER_SPEC:
            continue  # middlebox-compat CCS
        if ctype != CT_HANDSHAKE:
            raise RuntimeError(f"unexpected record type {ctype} before ClientHello")
        if body[0] == HS_CLIENT_HELLO:
            hl = int.from_bytes(body[1:4], "big")
            if len(body) >= 4 + hl:
                return body[4:4 + hl]
        raise RuntimeError("fragmented ClientHello not supported")


def handshake(sock, wire, transcript):
    """Runs the server side of the handshake; returns (suite, app Prot pair, ok)."""
    buf = bytearray()

    # --- ClientHello -----------------------------------------------------
    ch_body = read_client_hello(sock, buf)
    transcript += hs_msg(HS_CLIENT_HELLO, ch_body)
    ch = ClientHello(ch_body)

    suite = next((s for s in SUITE_PREF if s in ch.cipher_suites), None)
    if suite is None:
        raise RuntimeError(f"no supported cipher suite in {ch.cipher_suites}")
    if ch.key_share is None:
        raise RuntimeError("client did not offer an x25519 key_share")
    hfun = SUITES[suite][0]

    # --- ServerHello -----------------------------------------------------
    server_key = x25519.X25519PrivateKey.generate()
    server_pub = server_key.public_key().public_bytes(
        serialization.Encoding.Raw, serialization.PublicFormat.Raw
    )
    shared = server_key.exchange(x25519.X25519PublicKey.from_public_bytes(ch.key_share))

    sv_ext = (
        EXT_SUPPORTED_VERSIONS.to_bytes(2, "big") + (2).to_bytes(2, "big") + b"\x03\x04"
    )
    ks_ext = (
        EXT_KEY_SHARE.to_bytes(2, "big")
        + (4 + len(server_pub)).to_bytes(2, "big")
        + GROUP_X25519.to_bytes(2, "big")
        + len(server_pub).to_bytes(2, "big")
        + server_pub
    )
    exts = sv_ext + ks_ext
    sh_body = (
        b"\x03\x03"
        + hashlib.sha256(b"tls-close-path-server-random").digest()
        + bytes([len(ch.session_id)])
        + ch.session_id
        + suite.to_bytes(2, "big")
        + b"\x00"
        + len(exts).to_bytes(2, "big")
        + exts
    )
    wire.send(plain_record(hs_msg(HS_SERVER_HELLO, sh_body)), "server_hello")
    transcript += hs_msg(HS_SERVER_HELLO, sh_body)

    # --- handshake secrets ----------------------------------------------
    zeros = b"\x00" * hfun().digest_size
    # Derive-Secret(., "derived", "") uses Transcript-Hash(""), not an empty
    # context (RFC 8446 section 7.1).
    empty_hash = hfun(b"").digest()
    early = hkdf_extract(b"", zeros, hfun)
    hs_secret = hkdf_extract(
        expand_label(early, b"derived", empty_hash, hfun().digest_size, hfun), shared, hfun
    )
    s_hs = derive_secret(hs_secret, b"s hs traffic", bytes(transcript), hfun)
    c_hs = derive_secret(hs_secret, b"c hs traffic", bytes(transcript), hfun)
    s_prot = RecordProt(s_hs, suite)
    c_prot = RecordProt(c_hs, suite)
    wire.secrets.update(server_hs=bytes(s_hs).hex(), client_hs=bytes(c_hs).hex(),
                        ch_groups=[f"0x{g:04x}/{n}" for g, n in getattr(ch, "share_groups", [])])

    # --- EncryptedExtensions / Certificate / CertificateVerify / Finished
    ee = hs_msg(HS_ENCRYPTED_EXTENSIONS, b"\x00\x00")
    wire.send_record(s_prot.seal(ee, CT_HANDSHAKE), "encrypted_extensions")
    transcript += ee

    key, der = make_cert()
    entry = len(der).to_bytes(3, "big") + der + b"\x00\x00"
    cert_body = b"\x00" + len(entry).to_bytes(3, "big") + entry
    cert = hs_msg(HS_CERTIFICATE, cert_body)
    wire.send_record(s_prot.seal(cert, CT_HANDSHAKE), "certificate")
    transcript += cert

    cv_context = (
        b"\x20" * 64 + b"TLS 1.3, server CertificateVerify" + b"\x00"
        + hfun(bytes(transcript)).digest()
    )
    sig = key.sign(cv_context, ec.ECDSA(hashes.SHA256()))
    cv = hs_msg(
        HS_CERTIFICATE_VERIFY,
        SIG_ECDSA_P256_SHA256.to_bytes(2, "big") + len(sig).to_bytes(2, "big") + sig,
    )
    wire.send_record(s_prot.seal(cv, CT_HANDSHAKE), "certificate_verify")
    transcript += cv

    finished_key = expand_label(s_hs, b"finished", b"", hfun().digest_size, hfun)
    verify_data = hmac.new(finished_key, hfun(bytes(transcript)).digest(), hfun).digest()
    fin = hs_msg(HS_FINISHED, verify_data)
    wire.send_record(s_prot.seal(fin, CT_HANDSHAKE), "server_finished")
    transcript += fin

    # --- application secrets --------------------------------------------
    master = hkdf_extract(
        expand_label(hs_secret, b"derived", empty_hash, hfun().digest_size, hfun), zeros, hfun
    )
    th = hfun(bytes(transcript)).digest()
    s_ap = expand_label(master, b"s ap traffic", th, hfun().digest_size, hfun)
    c_ap = expand_label(master, b"c ap traffic", th, hfun().digest_size, hfun)
    wire.secrets.update(server_ap=bytes(s_ap).hex(), client_ap=bytes(c_ap).hex())

    # --- client Finished -------------------------------------------------
    diag = getattr(wire, "diag", None)
    client_ok = False
    deadline = time.time() + 5.0
    while time.time() < deadline:
        try:
            sock.settimeout(max(0.1, deadline - time.time()))
            ctype, _ver, body, hdr = read_record(sock, buf)
        except (TimeoutError, EOFError, ConnectionError) as exc:
            if diag is not None:
                diag.append({"phase": "client_flight_read", "err": f"{type(exc).__name__}: {exc}"})
            break
        if ctype == CT_CHANGE_CIPHER_SPEC:
            if diag is not None:
                diag.append({"phase": "client_flight", "record": "ccs_plain"})
            continue
        if ctype != CT_APPDATA:
            if diag is not None:
                diag.append({"phase": "client_flight",
                             "record": f"plain_type_{ctype}", "len": len(body)})
            break
        try:
            plain, inner_type = c_prot.unseal(hdr, body)
        except Exception as exc:  # noqa: BLE001
            if diag is not None:
                diag.append({"phase": "client_flight", "record": "decrypt_failed",
                             "err": f"{type(exc).__name__}: {exc}"})
            break
        if diag is not None:
            diag.append({"phase": "client_flight", "record": f"inner_type_{inner_type}",
                         "len": len(plain), "hex": plain[:16].hex()})
        if inner_type == CT_ALERT:
            break  # client aborted; alert bytes are in diag
        if inner_type == CT_HANDSHAKE and plain[0] == HS_FINISHED:
            client_ok = True
            break
    sock.settimeout(10.0)
    return suite, RecordProt(s_ap, suite), RecordProt(c_ap, suite), client_ok


# --------------------------------------------------------------------------
# close-path scripts
# --------------------------------------------------------------------------

def run_case(case, sock, wire, s_ap):
    """Emits the scripted post-handshake stream. Returns case notes."""
    notes = {"case": case}
    app = lambda payload: s_ap.seal(payload, CT_APPDATA)  # noqa: E731
    alert = lambda desc: s_ap.seal(bytes([1, desc]), CT_ALERT)  # noqa: E731

    if case == "C1_appdata_then_fin":
        wire.send_record(app(P0), "appdata_p0", in_handshake=False)
        notes["fin_at"] = wire.offset
        sock.shutdown(socket.SHUT_WR)

    elif case == "C2_fin_mid_record":
        wire.send_record(app(P0), "appdata_p0", in_handshake=False)
        rec = app(P1)
        cut = 5 + 20  # header + 20 of 49 ciphertext bytes
        wire.send_record(rec[:cut], "appdata_p1_truncated", in_handshake=False)
        notes["truncated_record_full_len"] = len(rec)
        notes["truncated_record_sent_len"] = cut
        notes["fin_at"] = wire.offset
        sock.shutdown(socket.SHUT_WR)

    elif case == "C2b_fin_mid_header":
        wire.send_record(app(P0), "appdata_p0", in_handshake=False)
        rec = app(P1)
        wire.send_record(rec[:3], "appdata_p1_header_prefix", in_handshake=False)
        notes["truncated_record_full_len"] = len(rec)
        notes["truncated_record_sent_len"] = 3
        notes["fin_at"] = wire.offset
        sock.shutdown(socket.SHUT_WR)

    elif case == "C3_close_notify_then_fin":
        wire.send_record(app(P0), "appdata_p0", in_handshake=False)
        wire.send_record(alert(0), "close_notify", in_handshake=False)
        notes["fin_at"] = wire.offset
        sock.shutdown(socket.SHUT_WR)

    elif case == "C4_close_notify_then_appdata":
        wire.send_record(alert(0), "close_notify", in_handshake=False)
        wire.send_record(app(P0), "appdata_after_close", in_handshake=False)
        notes["fin_at"] = wire.offset
        sock.shutdown(socket.SHUT_WR)

    elif case == "C4b_close_notify_then_truncated":
        wire.send_record(alert(0), "close_notify", in_handshake=False)
        rec = app(P0)
        wire.send_record(rec[:5 + 20], "appdata_after_close_truncated", in_handshake=False)
        notes["truncated_record_full_len"] = len(rec)
        notes["truncated_record_sent_len"] = 5 + 20
        notes["fin_at"] = wire.offset
        sock.shutdown(socket.SHUT_WR)

    elif case == "C5_fin_before_server_flight":
        notes["fin_at"] = wire.offset
        sock.shutdown(socket.SHUT_WR)

    elif case == "C6_rst_after_appdata":
        wire.send_record(app(P0), "appdata_p0", in_handshake=False)
        time.sleep(0.05)
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("hh", 1, 0))
        notes["rst_at"] = wire.offset
        sock.close()
        notes["closed_by"] = "RST"
        return notes

    else:
        raise SystemExit(f"unknown case {case}")

    notes["closed_by"] = "FIN"
    return notes


ALERT_NAMES = {
    0: "close_notify",
    10: "unexpected_message",
    20: "bad_record_mac",
    22: "record_overflow",
    40: "handshake_failure",
    42: "bad_certificate",
    47: "illegal_parameter",
    48: "unknown_ca",
    51: "decrypt_error",
    70: "protocol_version",
    71: "insufficient_security",
    80: "internal_error",
    86: "inappropriate_fallback",
    90: "user_canceled",
    109: "missing_extension",
    110: "unsupported_extension",
    112: "unrecognized_name",
    116: "certificate_required",
    120: "no_application_protocol",
}


def decode_tail(prot, data):
    """Decodes whatever the peer sent after our FIN, for the record."""
    out = []
    if data.startswith(b"PROBE-AFTER-EOF"):
        out.append({"record": "transport_probe", "len": len(b"PROBE-AFTER-EOF")})
        data = data[len(b"PROBE-AFTER-EOF"):]
    p = 0
    while p + 5 <= len(data):
        ctype = data[p]
        ver = data[p + 1:p + 3]
        if not (ver[0] == 3 and ver[1] <= 3) or ctype not in (
            CT_CHANGE_CIPHER_SPEC,
            CT_ALERT,
            CT_HANDSHAKE,
            CT_APPDATA,
        ):
            out.append({"record": "non_tls_bytes", "len": len(data) - p})
            p = len(data)
            break
        ln = int.from_bytes(data[p + 3:p + 5], "big")
        if p + 5 + ln > len(data):
            out.append({"outer_type": ctype, "declared_len": ln, "complete": False,
                        "available": len(data) - p - 5})
            break
        body = bytes(data[p + 5:p + 5 + ln])
        hdr = bytes(data[p:p + 5])
        if ctype == CT_APPDATA and prot is not None:
            try:
                plain, inner = prot.unseal(hdr, body)
                entry = {"outer_type": ctype, "inner_type": inner, "complete": True,
                         "content_hex": plain.hex()}
                if inner == CT_ALERT and len(plain) >= 2:
                    entry["alert"] = ALERT_NAMES.get(plain[1], f"alert_{plain[1]}")
                out.append(entry)
            except Exception as exc:  # noqa: BLE001
                out.append({"outer_type": ctype, "decrypt_error": f"{type(exc).__name__}: {exc}"})
        elif ctype == CT_ALERT:
            out.append({"outer_type": ctype, "record_version": ver.hex(),
                        "plaintext_alert": True,
                        "level": body[0] if body else None,
                        "alert": (ALERT_NAMES.get(body[1], f"alert_{body[1]}")
                                  if len(body) > 1 else None)})
        else:
            out.append({"outer_type": ctype, "len": ln})
        p += 5 + ln
    if p != len(data):
        out.append({"trailing_bytes": len(data) - p})
    return out


def drain(sock, seconds=0.75):
    """Absorbs peer data after our FIN so close() cannot emit RST.

    Returns the number of bytes the peer sent after we shut down our write
    side. A non-zero value proves the transport was only half-closed (FIN),
    which a receiver-side application probe can use to rule out a reset.
    """
    sock.settimeout(seconds)
    total = 0
    captured = bytearray()
    try:
        while True:
            chunk = sock.recv(65536)
            if not chunk:
                break
            total += len(chunk)
            if len(captured) < 4096:
                captured += chunk
    except OSError:
        pass
    return total, bytes(captured)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--case", required=True)
    ap.add_argument("--port", type=int, default=0)
    ap.add_argument("--trace", required=True)
    args = ap.parse_args()

    trace = {"case": args.case, "python": sys.version, "handshake_ok": False}
    lsock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    lsock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    lsock.bind(("127.0.0.1", args.port))
    lsock.listen(1)
    trace["port"] = lsock.getsockname()[1]
    print(f"PORT {trace['port']}", flush=True)

    try:
        lsock.settimeout(15.0)
        sock, peer = lsock.accept()
    except TimeoutError:
        trace["error"] = "accept timeout"
        json.dump(trace, open(args.trace, "w"), indent=1)
        return 1
    sock.settimeout(10.0)
    trace["peer"] = f"{peer[0]}:{peer[1]}"

    wire = Wire(sock)
    transcript = bytearray()
    closed = False
    c_ap_prot = None
    try:
        if args.case == "C5_fin_before_server_flight":
            # Produce no server flight at all: FIN while the client is still
            # waiting for ServerHello.
            ch_body = read_client_hello(sock, bytearray())
            trace["client_hello_bytes"] = 4 + len(ch_body)
            trace["fin_at"] = wire.offset
            sock.shutdown(socket.SHUT_WR)
            trace["closed_by"] = "FIN"
        else:
            suite, s_ap, c_ap_prot, client_ok = handshake(sock, wire, transcript)
            trace.update(
                handshake_ok=True,
                suite=f"0x{suite:04x}",
                client_finished_verified=client_ok,
                handshake_bytes=wire.offset,
            )
            trace.update(run_case(args.case, sock, wire, s_ap))
    except Exception as exc:  # noqa: BLE001 - trace, never mask
        trace["error"] = f"{type(exc).__name__}: {exc}"
    finally:
        if trace.get("closed_by") == "RST":
            closed = True
        if not closed:
            nbytes, captured = drain(sock)
            trace["post_fin_bytes_received"] = nbytes
            trace["post_fin_bytes_hex"] = captured[:256].hex()
            trace["post_fin_decoded"] = decode_tail(c_ap_prot, captured)
            try:
                sock.close()
            except OSError:
                pass
        lsock.close()

    trace["total_bytes_sent"] = wire.offset
    trace["actions"] = wire.actions
    trace["diag"] = wire.diag
    trace["secrets"] = wire.secrets
    trace["post_handshake_hex"] = bytes(wire.post_handshake).hex()
    json.dump(trace, open(args.trace, "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
