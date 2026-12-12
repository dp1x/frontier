"""Validate evidence/hpke/rfc9180_ref.py against RFC 9180 Appendix A and the
128-vector RFC 9180 corpus bundled with CIRCL v1.6.5.

Two independent checks per vector:
  1. KEM shared secret recomputed from raw keys (Encap and Decap paths),
     compared with the vector's shared_secret.
  2. Key schedule (ksc, secret, key, base_nonce, exporter_secret), every
     AEAD encryption, and every export recomputed and compared.

Usage: python corpus_check.py [--json OUT]
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from rfc9180_ref import Suite  # noqa: E402

HERE = Path(__file__).parent
CORPUS = HERE / "circl_vectors_rfc9180.json"


def check_vector(v: dict) -> dict:
    s = Suite(v["kem_id"], v["kdf_id"], v["aead_id"])
    h = bytes.fromhex
    mode = v["mode"]
    info = h(v["info"])
    pk_r, sk_r, sk_e = h(v["pkRm"]), h(v["skRm"]), h(v["skEm"])
    enc = h(v["enc"])
    failures: list[str] = []

    # --- KEM half -------------------------------------------------------
    encap_ss, encap_enc = s.encap_with(pk_r, sk_e)
    if encap_enc != enc:
        failures.append("encap_enc_mismatch")
    if mode in (0, 1):
        kss = {encap_ss, s.decap(enc, sk_r)}
    else:
        auth_ss, auth_enc = s.auth_encap_with(pk_r, sk_e, h(v["skSm"]))
        if auth_enc != enc:
            failures.append("auth_encap_enc_mismatch")
        kss = {auth_ss, s.auth_decap(enc, sk_r, h(v["pkSm"]))}
    if len(kss) != 1:
        failures.append("encap_decap_disagree")
    ss = kss.pop()
    if ss != h(v["shared_secret"]):
        failures.append("shared_secret_mismatch")

    # --- key schedule ---------------------------------------------------
    psk = h(v.get("psk", ""))
    psk_id = h(v.get("psk_id", ""))
    ks = s.key_schedule(mode, ss, info, psk, psk_id)
    for field in ("key_schedule_context", "secret", "key", "base_nonce", "exporter_secret"):
        if field in v and field in ks and ks[field] != h(v[field]):
            failures.append(f"{field}_mismatch")

    # --- AEAD -----------------------------------------------------------
    if s.aead_id != 0xFFFF:
        for i, e in enumerate(v["encryptions"]):
            seq = int.from_bytes(bytes(a ^ b for a, b in zip(h(e["nonce"]), ks["base_nonce"])), "big")
            pt = s.open(ks["key"], ks["base_nonce"], h(e["aad"]), h(e["ct"]), seq)
            if pt != h(e["pt"]):
                failures.append(f"pt_mismatch[{i}]")
            if s.seal(ks["key"], ks["base_nonce"], h(e["aad"]), pt, seq) != h(e["ct"]):
                failures.append(f"ct_mismatch[{i}]")

    # --- export ---------------------------------------------------------
    for i, e in enumerate(v["exports"]):
        if s.export(ks["exporter_secret"], h(e["exporter_context"]), e["L"]) != h(e["exported_value"]):
            failures.append(f"export_mismatch[{i}]")

    return {
        "mode": mode, "kem_id": v["kem_id"], "kdf_id": v["kdf_id"], "aead_id": v["aead_id"],
        "n_encryptions": len(v["encryptions"]), "n_exports": len(v["exports"]),
        "reproduced": not failures, "failures": failures,
    }


def check_appendix_a11() -> dict:
    """RFC 9180 A.1.1 (X25519, HKDF-SHA256, AES-128-GCM), transcribed verbatim
    from evidence/hpke/rfc9180.txt lines 2096-2201."""
    s = Suite(32, 1, 1)
    h = bytes.fromhex
    sk_em = h("52c4a758a802cd8b936eceea314432798d5baf2d7e9235dc084ab1b9cfa2f736")
    pk_rm = h("3948cfe0ad1ddb695d780e59077195da6c56506b027329794ab02bca80815c4d")
    sk_rm = h("4612c550263fc8ad58375df3f557aac531d26850903e55a9f23f21d8534e8ac8")
    info = h("4f6465206f6e2061204772656369616e2055726e")
    want = {
        "enc": "37fda3567bdbd628e88668c3c8d7e97d1d1253b6d4ea6d44c150f741f1bf4431",
        "shared_secret": "fe0e18c9f024ce43799ae393c7e8fe8fce9d218875e8227b0187c04e7d2ea1fc",
        "key_schedule_context": "00725611c9d98c07c03f60095cd32d400d8347d45ed67097bbad50fc56da742d"
                               "07cb6cffde367bb0565ba28bb02c90744a20f5ef37f30523526106f637abb05449",
        "secret": "12fff91991e93b48de37e7daddb52981084bd8aa64289c3788471d9a9712f397",
        "key": "4531685d41d65f03dc48f6b8302c05b0",
        "base_nonce": "56d890e5accaaf011cff4b7d",
        "exporter_secret": "45ff1c2e220db587171952c0592d5f5ebe103f1561a2614e38f2ffd47e99e3f8",
    }
    got_enc_ss, enc = s.encap_with(pk_rm, sk_em)
    got_decap = s.decap(enc, sk_rm)
    ks = s.key_schedule(0, got_enc_ss, info)
    got = {"enc": enc.hex(), "shared_secret": got_enc_ss.hex(),
           "key": ks["key"].hex(), "base_nonce": ks["base_nonce"].hex(),
           "exporter_secret": ks["exporter_secret"].hex(),
           "key_schedule_context": ks["key_schedule_context"].hex(),
           "secret": ks["secret"].hex()}
    checks = {k: got[k] == want[k] for k in want}
    checks["decap_equals_encap"] = got_decap == got_enc_ss

    # A.1.1.1 encryptions (first), A.1.1.2 exports
    pt = h("4265617574792069732074727574682c20747275746820626561757479")
    ct0 = h("f938558b5d72f1a23810b4be2ab4f84331acc02fc97babc53a52ae8218a355a9"
            "6d8770ac83d07bea87e13c512a")
    got_ct0 = s.seal(ks["key"], ks["base_nonce"], h("436f756e742d30"), pt, 0)
    checks["ct_seq0"] = got_ct0 == ct0
    exp0 = h("3853fe2b4035195a573ffc53856e77058e15d9ea064de3e59f4961d0095250ee")
    checks["export_empty_ctx"] = s.export(ks["exporter_secret"], b"", 32) == exp0
    return {"vector": "RFC 9180 A.1.1", "checks": checks, "all_pass": all(checks.values())}


def main() -> int:
    corpus = json.loads(CORPUS.read_text())
    results = [check_vector(v) for v in corpus]
    ok = sum(1 for r in results if r["reproduced"])
    export_only = sum(1 for r in results if r["aead_id"] == 0xFFFF)
    a11 = check_appendix_a11()
    out = {
        "corpus_path": str(CORPUS),
        "n_vectors": len(results),
        "n_export_only": export_only,
        "n_supported": len(results) - export_only,
        "n_reproduced": ok,
        "appendix_a11": a11,
        "by_mode": {m: {"total": sum(1 for r in results if r["mode"] == m),
                        "reproduced": sum(1 for r in results if r["mode"] == m and r["reproduced"])}
                    for m in (0, 1, 2, 3)},
        "failures": [r for r in results if not r["reproduced"]],
    }
    print(json.dumps(out, indent=2))
    return 0 if ok == len(results) and a11["all_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
