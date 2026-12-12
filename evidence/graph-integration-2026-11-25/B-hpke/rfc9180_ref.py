"""Minimal RFC 9180 reference transcribed from evidence/hpke/rfc9180.txt.

Only primitives come from `cryptography` (AES-GCM, ChaCha20-Poly1305, ECDH);
HKDF, the labelled KDF framing, the key schedule, DHKEM ExtractAndExpand and
the export function are implemented here directly from the RFC text
(sections 4, 4.1, 5.1, 5.2, 5.3).

Supported: kdf_id 1/3 (HKDF-SHA256/512), aead_id 1/2/3/0xffff,
kem_id 16/18/32/33 (DHKEM P-256/P-521/X25519/X448).
"""

from __future__ import annotations

import hashlib
import hmac

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import ec, x448, x25519
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305

KDFS = {1: (hashlib.sha256, 32), 2: (hashlib.sha384, 48), 3: (hashlib.sha512, 64)}
AEADS = {1: ("aesgcm", 16, 12, 16), 2: ("aesgcm", 32, 12, 16), 3: ("chacha", 32, 12, 16)}
EXPORT_ONLY_AEAD = 0xFFFF
# Table 2: each DHKEM variant fixes its own KDF, independent of the
# ciphersuite KDF used by the HPKE key schedule. 0x647A is X-Wing
# (draft-connolly-cfrg-xwing-kem-11 section 7, Nsecret = 32); it is not a DHKEM
# and never takes the ExtractAndExpand path, but the entry keeps Suite()
# constructible for key-schedule-only work.
KEM_KDFS = {16: 1, 17: 2, 18: 3, 32: 1, 33: 3, 0x647A: 1}
CURVES = {16: ec.SECP256R1, 17: ec.SECP384R1, 18: ec.SECP521R1}


def i2osp(value: int, length: int) -> bytes:
    return value.to_bytes(length, "big")


class Suite:
    def __init__(self, kem_id: int, kdf_id: int, aead_id: int):
        self.kem_id = kem_id
        self.kdf_id = kdf_id
        self.aead_id = aead_id
        self.hash, self.Nh = KDFS[kdf_id]
        self.suite_id = b"HPKE" + i2osp(kem_id, 2) + i2osp(kdf_id, 2) + i2osp(aead_id, 2)
        self.kem_suite_id = b"KEM" + i2osp(kem_id, 2)
        self.kem_hash, self.kem_Nh = KDFS[KEM_KDFS[kem_id]]
        if aead_id != EXPORT_ONLY_AEAD:
            self.aead_name, self.Nk, self.Nn, self.Nt = AEADS[aead_id]
        else:
            self.aead_name, self.Nk, self.Nn, self.Nt = "export-only", None, None, 0

    # -- RFC 9180 section 4 -------------------------------------------------
    def extract(self, salt: bytes, ikm: bytes, hash_fn=None) -> bytes:
        return hmac.new(salt, ikm, hash_fn or self.hash).digest()

    def expand(self, prk: bytes, info: bytes, length: int, hash_fn=None, nh=None) -> bytes:
        hash_fn = hash_fn or self.hash
        nh = nh or self.Nh
        if length == 0:
            return b""
        chunks = []
        previous = b""
        for counter in range(1, (length + nh - 1) // nh + 1):
            previous = hmac.new(prk, previous + info + bytes([counter]), hash_fn).digest()
            chunks.append(previous)
        return b"".join(chunks)[:length]

    def labeled_extract(self, salt: bytes, label: bytes, ikm: bytes, suite_id: bytes | None = None,
                        hash_fn=None) -> bytes:
        return self.extract(salt, b"HPKE-v1" + (suite_id or self.suite_id) + label + ikm, hash_fn)

    def labeled_expand(self, prk: bytes, label: bytes, info: bytes, length: int,
                       suite_id: bytes | None = None, hash_fn=None, nh=None) -> bytes:
        labeled_info = i2osp(length, 2) + b"HPKE-v1" + (suite_id or self.suite_id) + label + info
        return self.expand(prk, labeled_info, length, hash_fn, nh)

    # -- RFC 9180 section 4.1 (DHKEM) ---------------------------------------
    def _dh(self, sk_bytes: bytes, pk_bytes: bytes) -> bytes:
        if self.kem_id == 32:
            sk = x25519.X25519PrivateKey.from_private_bytes(sk_bytes)
            return sk.exchange(x25519.X25519PublicKey.from_public_bytes(pk_bytes))
        if self.kem_id == 33:
            sk = x448.X448PrivateKey.from_private_bytes(sk_bytes)
            return sk.exchange(x448.X448PublicKey.from_public_bytes(pk_bytes))
        curve = CURVES[self.kem_id]()
        sk = ec.derive_private_key(int.from_bytes(sk_bytes, "big"), curve)
        pk = ec.EllipticCurvePublicKey.from_encoded_point(curve, pk_bytes)
        return sk.exchange(ec.ECDH(), pk)

    def serialize_public_key(self, sk_bytes: bytes) -> bytes:
        if self.kem_id == 32:
            return x25519.X25519PrivateKey.from_private_bytes(sk_bytes).public_key().public_bytes(
                serialization.Encoding.Raw, serialization.PublicFormat.Raw)
        if self.kem_id == 33:
            return x448.X448PrivateKey.from_private_bytes(sk_bytes).public_key().public_bytes(
                serialization.Encoding.Raw, serialization.PublicFormat.Raw)
        curve = CURVES[self.kem_id]()
        sk = ec.derive_private_key(int.from_bytes(sk_bytes, "big"), curve)
        return sk.public_key().public_bytes(
            serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint)

    def extract_and_expand(self, dh: bytes, kem_context: bytes) -> bytes:
        eae_prk = self.labeled_extract(b"", b"eae_prk", dh, suite_id=self.kem_suite_id,
                                       hash_fn=self.kem_hash)
        return self.labeled_expand(eae_prk, b"shared_secret", kem_context, self.kem_Nh,
                                   suite_id=self.kem_suite_id, hash_fn=self.kem_hash,
                                   nh=self.kem_Nh)

    def encap_with(self, pk_r: bytes, sk_e: bytes) -> tuple[bytes, bytes]:
        enc = self.serialize_public_key(sk_e)
        dh = self._dh(sk_e, pk_r)
        return self.extract_and_expand(dh, enc + pk_r), enc

    def decap(self, enc: bytes, sk_r: bytes) -> bytes:
        dh = self._dh(sk_r, enc)
        return self.extract_and_expand(dh, enc + self.serialize_public_key(sk_r))

    def auth_encap_with(self, pk_r: bytes, sk_e: bytes, sk_s: bytes) -> tuple[bytes, bytes]:
        enc = self.serialize_public_key(sk_e)
        dh = self._dh(sk_e, pk_r) + self._dh(sk_s, pk_r)
        kem_context = enc + pk_r + self.serialize_public_key(sk_s)
        return self.extract_and_expand(dh, kem_context), enc

    def auth_decap(self, enc: bytes, sk_r: bytes, pk_s: bytes) -> bytes:
        dh = self._dh(sk_r, enc) + self._dh(sk_r, pk_s)
        kem_context = enc + self.serialize_public_key(sk_r) + pk_s
        return self.extract_and_expand(dh, kem_context)

    # -- RFC 9180 section 5.1 -----------------------------------------------
    def key_schedule(self, mode: int, shared_secret: bytes, info: bytes,
                     psk: bytes = b"", psk_id: bytes = b"") -> dict:
        psk_id_hash = self.labeled_extract(b"", b"psk_id_hash", psk_id)
        info_hash = self.labeled_extract(b"", b"info_hash", info)
        ksc = bytes([mode]) + psk_id_hash + info_hash
        secret = self.labeled_extract(shared_secret, b"secret", psk)
        out = {
            "psk_id_hash": psk_id_hash,
            "info_hash": info_hash,
            "key_schedule_context": ksc,
            "secret": secret,
        }
        if self.aead_id != EXPORT_ONLY_AEAD:
            out["key"] = self.labeled_expand(secret, b"key", ksc, self.Nk)
            out["base_nonce"] = self.labeled_expand(secret, b"base_nonce", ksc, self.Nn)
        out["exporter_secret"] = self.labeled_expand(secret, b"exp", ksc, self.Nh)
        return out

    # -- RFC 9180 sections 5.2 and 5.3 --------------------------------------
    def seal(self, key: bytes, base_nonce: bytes, aad: bytes, pt: bytes, seq: int = 0) -> bytes:
        nonce = bytes(a ^ b for a, b in zip(base_nonce, i2osp(seq, len(base_nonce))))
        if self.aead_name == "aesgcm":
            return AESGCM(key).encrypt(nonce, pt, aad)
        if self.aead_name == "chacha":
            return ChaCha20Poly1305(key).encrypt(nonce, pt, aad)
        raise ValueError("export-only AEAD has no Seal")

    def open(self, key: bytes, base_nonce: bytes, aad: bytes, ct: bytes, seq: int = 0) -> bytes:
        nonce = bytes(a ^ b for a, b in zip(base_nonce, i2osp(seq, len(base_nonce))))
        if self.aead_name == "aesgcm":
            return AESGCM(key).decrypt(nonce, ct, aad)
        if self.aead_name == "chacha":
            return ChaCha20Poly1305(key).decrypt(nonce, ct, aad)
        raise ValueError("export-only AEAD has no Open")

    def export(self, exporter_secret: bytes, exporter_context: bytes, length: int) -> bytes:
        return self.labeled_expand(exporter_secret, b"sec", exporter_context, length)
