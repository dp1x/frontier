"""Cross-check evidence/hpke/rfc9180_ref.py against pyca/cryptography 50.0.1's
HPKE implementation (Rust/OpenSSL-backed), which is an independent RFC 9180
implementation.

`cryptography`'s public API exposes no AAD parameter
(`Suite.encrypt(plaintext, public_key, info=None)`), so every comparison here
uses an empty AAD. Ciphertext layout is enc || ct.

Three checks:
  1. RFC 9180 A.1.1 key schedule vs cryptography: build a ciphertext with the
     RFC vector's derived key/nonce (empty AAD) and require cryptography to
     decrypt it with the vector's enc/skRm/info.
  2. cryptography encrypt -> RFC reference decrypt (both X25519 and P-256).
  3. RFC reference encrypt (deterministic skE) -> cryptography decrypt.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.hpke import AEAD, KDF, KEM, Suite as CryptographySuite

sys.path.insert(0, str(Path(__file__).parent))
from rfc9180_ref import Suite as RfcSuite  # noqa: E402

PYCA_KEM = {16: KEM.P256, 32: KEM.X25519}


def A(flag: bool) -> str:
    return "PASS" if flag else "FAIL"


def check_rfc_vector_against_cryptography() -> dict:
    """RFC 9180 A.1.1: does cryptography's key schedule equal the RFC's?"""
    h = bytes.fromhex
    info = h("4f6465206f6e2061204772656369616e2055726e")
    enc = h("37fda3567bdbd628e88668c3c8d7e97d1d1253b6d4ea6d44c150f741f1bf4431")
    sk_rm = h("4612c550263fc8ad58375df3f557aac531d26850903e55a9f23f21d8534e8ac8")
    pt = h("4265617574792069732074727574682c20747275746820626561757479")
    ref = RfcSuite(32, 1, 1)
    ss = ref.decap(enc, sk_rm)
    ks = ref.key_schedule(0, ss, info)
    ct_empty_aad = ref.seal(ks["key"], ks["base_nonce"], b"", pt, 0)
    pyca = CryptographySuite(KEM.X25519, KDF.HKDF_SHA256, AEAD.AES_128_GCM)
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
    sk = X25519PrivateKey.from_private_bytes(sk_rm)
    try:
        pyca_pt = pyca.decrypt(enc + ct_empty_aad, sk, info)
        ok = pyca_pt == pt
    except Exception as exc:  # noqa: BLE001 - recorded, not swallowed silently
        ok = False
        pyca_pt = repr(exc)
    return {
        "check": "rfc_a11_key_schedule_vs_cryptography",
        "rfc_key": ks["key"].hex(),
        "rfc_base_nonce": ks["base_nonce"].hex(),
        "cryptography_decrypted_pt": pyca_pt.hex() if isinstance(pyca_pt, bytes) else pyca_pt,
        "expected_pt": pt.hex(),
        "status": A(ok),
    }


def crosscheck_suite(kem_id: int, n_vectors: int = 16) -> list[dict]:
    ref = RfcSuite(kem_id, 1, 1)
    pyca = CryptographySuite(PYCA_KEM[kem_id], KDF.HKDF_SHA256, AEAD.AES_128_GCM)
    rows = []
    for i in range(n_vectors):
        seed = hashlib.sha256(f"hpke-crosscheck-{kem_id}-{i}".encode()).digest()
        sk_bytes = hashlib.sha256(b"sk" + seed).digest() if kem_id == 32 else \
            (int.from_bytes(hashlib.sha256(b"sk" + seed).digest(), "big") % (2**256 - 2**224) + 1).to_bytes(32, "big")
        ek_bytes = hashlib.sha256(b"ek" + seed).digest() if kem_id == 32 else \
            (int.from_bytes(hashlib.sha256(b"ek" + seed).digest(), "big") % (2**256 - 2**224) + 1).to_bytes(32, "big")
        info = b"crosscheck-info-" + bytes([i])
        pt = b"crosscheck-plaintext-" + bytes([i])

        if kem_id == 32:
            from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
            pyca_sk = X25519PrivateKey.from_private_bytes(sk_bytes)
        else:
            pyca_sk = ec.derive_private_key(int.from_bytes(sk_bytes, "big"), ec.SECP256R1())
        pyca_pk_raw = ref.serialize_public_key(sk_bytes)

        # (a) cryptography encrypts, RFC reference decrypts
        blob = pyca.encrypt(pt, pyca_sk.public_key(), info)
        enc_a, ct_a = blob[:len(pyca_pk_raw)], blob[len(pyca_pk_raw):]
        ss = ref.decap(enc_a, sk_bytes)
        ks = ref.key_schedule(0, ss, info)
        forward_pt = ref.open(ks["key"], ks["base_nonce"], b"", ct_a)
        forward_ct_match = ref.seal(ks["key"], ks["base_nonce"], b"", pt) == ct_a

        # (b) RFC reference encrypts deterministically, cryptography decrypts
        ss_b, enc_b = ref.encap_with(pyca_pk_raw, ek_bytes)
        ks_b = ref.key_schedule(0, ss_b, info)
        ct_b = ref.seal(ks_b["key"], ks_b["base_nonce"], b"", pt)
        pyca_pt = pyca.decrypt(enc_b + ct_b, pyca_sk, info)

        rows.append({
            "kem_id": kem_id,
            "vector": i,
            "cryptography_to_rfc_pt_match": forward_pt == pt,
            "cryptography_to_rfc_ct_byte_exact": forward_ct_match,
            "rfc_to_cryptography_pt_match": pyca_pt == pt,
            "status": A(forward_pt == pt and forward_ct_match and pyca_pt == pt),
        })
    return rows


def main() -> int:
    rows = crosscheck_suite(32) + crosscheck_suite(16)
    a11 = check_rfc_vector_against_cryptography()
    summary = {
        "cryptography_version": __import__("cryptography").__version__,
        "n_vectors": len(rows),
        "n_pass": sum(1 for r in rows if r["status"] == "PASS"),
        "rfc_a11_vs_cryptography": a11,
    }
    print(json.dumps({"summary": summary, "rows": rows}, indent=2))
    ok = summary["n_pass"] == len(rows) and a11["status"] == "PASS"
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
