#!/usr/bin/env python3
"""Bounded differential edge-case matrix for ML-DSA verification (FIPS 204).

Vectors are produced by the Go probe in this directory (crypto/mldsa, Go
1.27.3). Byte-level mutation happens here so that every implementation sees
exactly the same (pk, msg, ctx, sig) bytes. Released APIs only:

  * Go      crypto/mldsa (process boundary: ./main.go)
  * OpenSSL 4.0.2 via pyca cryptography 50.0.1 (MLDSA{44,65,87}{Public,Private}Key)
  * OpenSSL 3.6.5 CLI (pkeyutl, -pkeyopt context-string)

Two outcome notions are recorded per cell:
  acceptance  accept | not_accepted   (what the verifier decides)
  class       accept | invalid | error (how the API reports it; FIPS 204
              distinguishes "return false" from "return ⊥", the Go/pyca APIs
              surface both as errors, so the class is informational only)

Run with: python -B driver.py --go-exe <path-to-probe>
"""

import argparse
import hashlib
import json
import shutil
import subprocess
from functools import partial
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

HERE = Path(__file__).resolve().parent
EV = Path(r"C:\Users\Dhane\Frontier\operations\archive\2026-11-25\evidence\mldsa")

# FIPS 204 Table 1 parameters needed to locate signature regions.
PARAMS = {
    "ML-DSA-44": dict(k=4, l=4, omega=80, lam=128, gamma1=1 << 17, beta=78, sig=2420, pk=1312),
    "ML-DSA-65": dict(k=6, l=5, omega=55, lam=192, gamma1=1 << 19, beta=196, sig=3309, pk=1952),
    "ML-DSA-87": dict(k=8, l=7, omega=75, lam=256, gamma1=1 << 19, beta=120, sig=4627, pk=2592),
}
PUB = {
    "ML-DSA-44": mldsa.MLDSA44PublicKey,
    "ML-DSA-65": mldsa.MLDSA65PublicKey,
    "ML-DSA-87": mldsa.MLDSA87PublicKey,
}
PRIV = {
    "ML-DSA-44": mldsa.MLDSA44PrivateKey,
    "ML-DSA-65": mldsa.MLDSA65PrivateKey,
    "ML-DSA-87": mldsa.MLDSA87PrivateKey,
}
OID = {
    "ML-DSA-44": "608648016503040311",
    "ML-DSA-65": "608648016503040312",
    "ML-DSA-87": "608648016503040313",
}

CMDS = []
OSS_BIN = None


def run(cmd, cwd=None):
    p = subprocess.run([str(c) for c in cmd], cwd=str(cwd) if cwd else None, capture_output=True)
    entry = {
        "argv": [str(c) for c in cmd],
        "cwd": str(cwd) if cwd else None,
        "rc": p.returncode,
        "stdout": p.stdout.decode("utf-8", "backslashreplace")[:2000],
        "stderr": p.stderr.decode("utf-8", "backslashreplace")[:2000],
    }
    CMDS.append(entry)
    return entry


# ---------------------------------------------------------------- bit packing
def coeff_bits(gamma1):
    """bitlen(gamma1-1)+1, the coefficient width of BitPack(z, gamma1-1, gamma1)."""
    return (gamma1 - 1).bit_length() + 1


def pack_coeffs(vals, gamma1):
    """FIPS 204 Algorithm 17 BitPack over a whole polynomial vector."""
    c = coeff_bits(gamma1)
    acc = 0
    nbits = 0
    out = bytearray()
    for v in vals:
        acc |= ((gamma1 - v) & ((1 << c) - 1)) << nbits
        nbits += c
        while nbits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            nbits -= 8
    assert nbits == 0, "coefficient width must divide the byte"
    return bytes(out)


def unpack_coeffs(buf, gamma1, count):
    c = coeff_bits(gamma1)
    acc = 0
    nbits = 0
    it = iter(buf)
    vals = []
    for _ in range(count):
        while nbits < c:
            acc |= next(it) << nbits
            nbits += 8
        vals.append(gamma1 - (acc & ((1 << c) - 1)))
        acc >>= c
        nbits -= c
    return vals


def hint_unpack(y, omega, k):
    """FIPS 204 Algorithm 21 HintBitUnpack; raises ValueError on malformed input."""
    h = [[] for _ in range(k)]
    idx = 0
    for i in range(k):
        limit = y[omega + i]
        if limit < idx or limit > omega:
            raise ValueError(f"count {limit} outside [{idx},{omega}] for polynomial {i}")
        first = idx
        while idx < limit:
            if idx > first and y[idx - 1] >= y[idx]:
                raise ValueError(f"non-increasing hint index at {idx}")
            h[i].append(y[idx])
            idx += 1
    for i in range(idx, omega):
        if y[i] != 0:
            raise ValueError(f"non-zero trailing hint byte at {i}")
    return h


def hint_pack(h, omega, k):
    """FIPS 204 Algorithm 20 HintBitPack."""
    out = bytearray(omega + k)
    idx = 0
    for i in range(k):
        for j in sorted(h[i]):
            out[idx] = j
            idx += 1
        out[omega + i] = idx
    return bytes(out)


def regions(set_name, sig):
    p = PARAMS[set_name]
    ch_len = p["lam"] // 4
    z_len = p["l"] * 32 * coeff_bits(p["gamma1"])
    hint_len = p["omega"] + p["k"]
    assert ch_len + z_len + hint_len == p["sig"], (set_name, len(sig))
    assert len(sig) == p["sig"], (set_name, len(sig))
    return ch_len, z_len, hint_len


def set_z0(set_name, sig, value):
    p = PARAMS[set_name]
    ch_len, z_len, _ = regions(set_name, sig)
    z = unpack_coeffs(sig[ch_len : ch_len + z_len], p["gamma1"], p["l"] * 256)
    z[0] = value
    return sig[:ch_len] + pack_coeffs(z, p["gamma1"]) + sig[ch_len + z_len :]


def set_hint(set_name, sig, hint_bytes):
    ch_len, z_len, hint_len = regions(set_name, sig)
    assert len(hint_bytes) == hint_len
    return sig[: ch_len + z_len] + hint_bytes + sig[ch_len + z_len + hint_len :]


def flip(b, idx, bit=0):
    out = bytearray(b)
    out[idx] ^= 1 << bit
    return bytes(out)


# ---------------------------------------------------------------------- cells
def cell(cid, group, set_name, pk, msg, ctx, sig, expect, note):
    assert expect in ("accept", "invalid", "error_or_invalid"), expect
    return dict(
        id=cid,
        group=group,
        set=set_name,
        pk=pk.hex(),
        msg=msg.hex(),
        ctx=ctx.hex(),
        sig=sig.hex(),
        expect=expect,
        note=note,
    )


def _vec(by_id, set_name, name):
    v = by_id[f"{set_name}/{name}"]
    return (
        bytes.fromhex(v["pk"]),
        bytes.fromhex(v["msg"]),
        bytes.fromhex(v["ctx"]),
        bytes.fromhex(v["sig"]),
    )


def _add(out, set_name, cid, group, mpk, mmsg, mctx, msig, expect, note):
    out.append(cell(f"{set_name}/{cid}", group, set_name, mpk, mmsg, mctx, msig, expect, note))


def build_cases(vectors):
    by_id = {v["id"]: v for v in vectors["vectors"]}
    out = []
    for set_name in PARAMS:
        p = PARAMS[set_name]
        gamma1, beta = p["gamma1"], p["beta"]
        k, omega = p["k"], p["omega"]
        V = partial(_vec, by_id, set_name)
        add = partial(_add, out, set_name)

        pk, msg, ctx, sig = V("base")
        pk2 = V("key2")[0]
        empty_msg, sig_empty = V("msg_empty")[1], V("msg_empty")[3]
        sig_ctx_empty = V("ctx_empty")[3]
        ctx255, sig255 = V("ctx_255")[2], V("ctx_255")[3]
        siga = V("ctx_boundary")[3]
        msg4096, sig4096 = V("msg_4096")[1], V("msg_4096")[3]
        sig_hedged = bytes.fromhex(by_id[f"{set_name}/base"]["sig_alt"])

        # ---- G1 baselines and cross-input controls
        g = "g1-baseline"
        add(
            "g1_base_accept",
            g,
            pk,
            msg,
            ctx,
            sig,
            "accept",
            "deterministic signature over the baseline message",
        )
        add(
            "g1_hedged_accept",
            g,
            pk,
            msg,
            ctx,
            sig_hedged,
            "accept",
            "hedged (randomised) signature",
        )
        add(
            "g1_ctx_empty_accept",
            g,
            pk,
            msg,
            b"",
            sig_ctx_empty,
            "accept",
            "empty context (FIPS 204 default)",
        )
        add(
            "g1_ctx_255_accept",
            g,
            pk,
            msg,
            ctx255,
            sig255,
            "accept",
            "255-byte context containing 0x00/0xff/0x80",
        )
        add("g1_msg_empty_accept", g, pk, empty_msg, ctx, sig_empty, "accept", "empty message")
        add("g1_msg_4096_accept", g, pk, msg4096, ctx, sig4096, "accept", "4096-byte message")
        add(
            "g1_wrong_ctx_reject",
            g,
            pk,
            msg,
            b"mldsa-edge-v2",
            sig,
            "invalid",
            "signature made under a different context",
        )
        add(
            "g1_ctx_nonempty_sig_as_empty_reject",
            g,
            pk,
            msg,
            b"",
            sig,
            "invalid",
            "non-empty-context signature verified with the empty context",
        )
        add(
            "g1_ctx255_as_254_reject",
            g,
            pk,
            msg,
            ctx255[:254],
            sig255,
            "invalid",
            "255-byte context truncated by one byte",
        )
        add(
            "g1_ctx_empty_sig_as_255_reject",
            g,
            pk,
            msg,
            ctx255,
            sig_empty,
            "invalid",
            "empty-context signature verified under a 255-byte context",
        )
        add(
            "g1_cross_message_extend_reject",
            g,
            pk,
            msg + b"!",
            ctx,
            sig,
            "invalid",
            "message extended by one byte",
        )
        add(
            "g1_cross_message_trunc_reject",
            g,
            pk,
            msg[:-1],
            ctx,
            sig,
            "invalid",
            "message truncated by one byte",
        )
        add(
            "g1_cross_key_reject",
            g,
            pk2,
            msg,
            ctx,
            sig,
            "invalid",
            "signature verified under a second key",
        )
        add(
            "g1_ctx_msg_boundary_accept",
            g,
            pk,
            b"bc",
            b"a",
            siga,
            "accept",
            "control: signature over (ctx='a', M='bc')",
        )
        add(
            "g1_ctx_msg_boundary_reject",
            g,
            pk,
            b"c",
            b"ab",
            siga,
            "invalid",
            "same signature read as (ctx='ab', M='c'): exercises the ctx-length byte in M'",
        )

        # ---- G2 signature length
        for tag, mutated in (
            ("sig_len_0", b""),
            ("sig_len_minus1", sig[:-1]),
            ("sig_len_plus1", sig + b"\x00"),
            ("sig_len_double", sig + sig),
            ("sig_len_first_half", sig[: len(sig) // 2]),
        ):
            add(
                f"g2_{tag}",
                "g2-signature-length",
                pk,
                msg,
                ctx,
                mutated,
                "invalid",
                "FIPS 204 Sec. 6.3 prose: a signature length other than the specified "
                "length shall return false",
            )

        # ---- G3 single-bit flips, one per signature region
        ch_len, z_len, hint_len = regions(set_name, sig)
        for tag, idx, bit in (
            ("ch_byte0_bit0", 0, 0),
            ("ch_last_bit7", ch_len - 1, 7),
            ("z_byte0_bit0", ch_len, 0),
            ("z_mid_bit3", ch_len + z_len // 2, 3),
            ("z_last_bit7", ch_len + z_len - 1, 7),
            ("hint_index0_bit0", ch_len + z_len, 0),
            ("hint_count_last_bit2", len(sig) - 1, 2),
            ("sig_last_byte_bit7", len(sig) - 1, 7),
        ):
            add(
                f"g3_{tag}",
                "g3-bitflip",
                pk,
                msg,
                ctx,
                flip(sig, idx, bit),
                "invalid",
                f"single-bit flip at signature byte {idx}",
            )

        # ---- G4 response norm bound ||z||inf < gamma1 - beta (Algorithm 8 step 13).
        # Every cell here changes z, which also changes w1' and therefore c~, so a
        # rejection does not by itself isolate the bound check from the challenge check.
        add(
            "g4_z0_bound_exact",
            "g4-response-bound",
            pk,
            msg,
            ctx,
            set_z0(set_name, sig, gamma1 - beta),
            "invalid",
            "z[0] = gamma1-beta: the bound is strict, so this must be rejected; c~ also "
            "changes, so rejection alone does not isolate the bound check",
        )
        add(
            "g4_z0_bound_minus1",
            "g4-response-bound",
            pk,
            msg,
            ctx,
            set_z0(set_name, sig, gamma1 - beta - 1),
            "invalid",
            "z[0] = gamma1-beta-1 is inside the bound, so this rejection cannot come from "
            "the bound check",
        )
        add(
            "g4_z0_bound_negative_exact",
            "g4-response-bound",
            pk,
            msg,
            ctx,
            set_z0(set_name, sig, -(gamma1 - beta)),
            "invalid",
            "z[0] = -(gamma1-beta); c~ also changes, so rejection alone does not isolate "
            "the bound check",
        )
        add(
            "g4_z0_all_ones",
            "g4-response-bound",
            pk,
            msg,
            ctx,
            set_z0(set_name, sig, gamma1 - ((1 << coeff_bits(gamma1)) - 1)),
            "invalid",
            "all-ones BitPack of z[0] = gamma1-(2^c-1): the most negative representable "
            "coefficient, not the largest magnitude (+gamma1 would be the largest); c~ also "
            "changes, so rejection alone does not isolate the bound check",
        )

        # ---- G5 hint encoding (Algorithm 21, Algorithm 8 steps 2-3)
        ch_len, z_len, hint_len = regions(set_name, sig)
        h_region = sig[ch_len + z_len :]
        h_parsed = hint_unpack(h_region, omega, k)
        add(
            "g5_hint_reencode_control",
            "g5-hint-encoding",
            pk,
            msg,
            ctx,
            set_hint(set_name, sig, hint_pack(h_parsed, omega, k)),
            "accept",
            "hint re-encoded from the parsed layout: control for this driver's HintBitPack",
        )
        # A canonical hint vector that decodes but does not match this signature.
        synth = [[1, 2, 3, 4]] + [[] for _ in range(k - 1)]
        synth_bytes = hint_pack(synth, omega, k)
        add(
            "g5_hint_synthetic_valid_reject",
            "g5-hint-encoding",
            pk,
            msg,
            ctx,
            set_hint(set_name, sig, synth_bytes),
            "invalid",
            "canonical encoding of a different hint vector: decodes, then fails the "
            "challenge check",
        )
        bad = bytearray(synth_bytes)
        bad[omega + k - 1] = omega + 1
        add(
            "g5_hint_count_gt_omega",
            "g5-hint-encoding",
            pk,
            msg,
            ctx,
            set_hint(set_name, sig, bytes(bad)),
            "invalid",
            "last count byte = omega+1 (Algorithm 21 step 4)",
        )
        bad = bytearray(synth_bytes)
        bad[omega + k - 1] = 3
        add(
            "g5_hint_count_nonmonotonic",
            "g5-hint-encoding",
            pk,
            msg,
            ctx,
            set_hint(set_name, sig, bytes(bad)),
            "invalid",
            "last count byte smaller than the running index (Algorithm 21 step 4)",
        )
        bad = bytearray(synth_bytes)
        bad[0] = 7
        bad[1] = 7
        add(
            "g5_hint_index_equal",
            "g5-hint-encoding",
            pk,
            msg,
            ctx,
            set_hint(set_name, sig, bytes(bad)),
            "invalid",
            "two equal hint indices in polynomial 0 (Algorithm 21 step 9)",
        )
        bad = bytearray(synth_bytes)
        bad[4] = 9
        add(
            "g5_hint_trailing_nonzero",
            "g5-hint-encoding",
            pk,
            msg,
            ctx,
            set_hint(set_name, sig, bytes(bad)),
            "invalid",
            "non-zero byte after the last used hint index (Algorithm 21 step 17)",
        )
        add(
            "g5_hint_all_zero",
            "g5-hint-encoding",
            pk,
            msg,
            ctx,
            set_hint(set_name, sig, bytes(hint_len)),
            "invalid",
            "canonical encoding of the empty hint vector: decodes, then fails the challenge check",
        )
        # The only non-canonical hint encoding that leaves the decoded hint
        # unchanged is garbage after the last used index: a decoder that skips
        # Algorithm 21 step 17 would accept this signature (malleability), so
        # this cell discriminates rather than merely exercising the decode path.
        total_hints = h_region[omega + k - 1]
        if total_hints < omega:
            bad = bytearray(h_region)
            bad[total_hints] = 0x05
            add(
                "g5_hint_trailing_garbage_real_sig",
                "g5-hint-encoding",
                pk,
                msg,
                ctx,
                set_hint(set_name, sig, bytes(bad)),
                "invalid",
                "valid signature with a non-zero byte after the last hint index: "
                "the decoded h is unchanged, so only the canonical-encoding check can "
                "reject it",
            )

        # ---- G6 context length at verification time
        add(
            "g6_ctx_256_verify",
            "g6-context-length",
            pk,
            msg,
            b"A" * 256,
            sig,
            "error_or_invalid",
            "FIPS 204 Algorithm 3 steps 1-2: |ctx| > 255 returns an error indication. The "
            "signature was made under a 13-byte context, so a verifier that skipped the "
            "length check would also reject on the mu mismatch: the gate is evidenced by "
            "the error text, not by the rejection alone",
        )
        add(
            "g6_ctx_256_utf8_verify",
            "g6-context-length",
            pk,
            msg,
            b"\xc3\xa9" * 128,
            sig,
            "error_or_invalid",
            "256-byte UTF-8 context (128 runes): the limit counts bytes; overdetermined by "
            "the mu mismatch, like g6_ctx_256_verify",
        )

        # ---- G7 public key length and content
        for tag, mutated in (
            ("pk_len_minus1", pk[:-1]),
            ("pk_len_plus1", pk + b"\x00"),
            ("pk_len_0", b""),
        ):
            add(
                f"g7_{tag}",
                "g7-public-key-length",
                mutated,
                msg,
                ctx,
                sig,
                "invalid",
                "FIPS 204 Sec. 6.3 prose: a public key length other than the specified "
                "length shall return false",
            )
        add(
            "g7_pk_bitflip",
            "g7-public-key-length",
            flip(pk, 0, 0),
            msg,
            ctx,
            sig,
            "invalid",
            "public key rho bit flip",
        )

    # ---- G8 cross parameter set reuse
    v44, v65, v87 = by_id["ML-DSA-44/base"], by_id["ML-DSA-65/base"], by_id["ML-DSA-87/base"]
    for tag, set_name, sigset, pk_from in (
        ("44_sig_under_65", "ML-DSA-65", v44, v65),
        ("65_sig_under_44", "ML-DSA-44", v65, v44),
        ("87_sig_under_44", "ML-DSA-44", v87, v44),
    ):
        out.append(
            cell(
                f"xps/{tag}",
                "g8-cross-paramset",
                set_name,
                bytes.fromhex(pk_from["pk"]),
                bytes.fromhex(sigset["msg"]),
                bytes.fromhex(sigset["ctx"]),
                bytes.fromhex(sigset["sig"]),
                "invalid",
                f"{sigset['set']} signature offered to a {set_name} public key",
            )
        )
    return out


# ------------------------------------------------------- independent mu oracle
def fips204_mu(pk, msg, ctx):
    """FIPS 204 Algorithm 2 step 10 and Algorithm 7 step 6, re-derived in Python."""
    assert len(ctx) <= 255
    tr = hashlib.shake_256(pk).digest(64)
    mprime = b"\x00" + bytes([len(ctx)]) + ctx + msg
    return hashlib.shake_256(tr + mprime).digest(64)


# -------------------------------------------------------------- implementations
def go_mode(exe, mode, payload, in_path, out_path):
    in_path.write_text(json.dumps(payload, indent=1))
    e = run([exe, "-mode", mode, "-in", in_path, "-out", out_path])
    if e["rc"] != 0:
        raise SystemExit(f"go {mode} failed:\n{e['stdout']}\n{e['stderr']}")
    return json.loads(out_path.read_text())


def classify_go(rec):
    if rec["ok"]:
        return "accept"
    if rec["err"] in ("mldsa: invalid signature", "mldsa: invalid signature encoding"):
        return "invalid"
    return "error"


def pyca_verify(case):
    try:
        pk = PUB[case["set"]].from_public_bytes(bytes.fromhex(case["pk"]))
    except Exception as e:  # noqa: BLE001 - exact class is recorded
        return {"class": "error", "stage": "pk_parse", "detail": f"{type(e).__name__}: {e}"}
    try:
        pk.verify(
            bytes.fromhex(case["sig"]), bytes.fromhex(case["msg"]), bytes.fromhex(case["ctx"])
        )
        return {"class": "accept", "stage": "ok", "detail": ""}
    except InvalidSignature as e:
        return {"class": "invalid", "stage": "verify", "detail": f"InvalidSignature: {e}"}
    except Exception as e:  # noqa: BLE001
        return {"class": "error", "stage": "verify", "detail": f"{type(e).__name__}: {e}"}


def der_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def spki_der(pk_bytes, set_name):
    oid = bytes.fromhex(OID[set_name])
    alg = b"\x30" + der_len(len(oid) + 2) + b"\x06" + bytes([len(oid)]) + oid
    bits = b"\x00" + pk_bytes
    bitstr = b"\x03" + der_len(len(bits)) + bits
    body = alg + bitstr
    return b"\x30" + der_len(len(body)) + body


def ossl_cli_verify(case, workdir):
    d = workdir / case["id"].replace("/", "__")
    d.mkdir(parents=True, exist_ok=True)
    (d / "pk.der").write_bytes(spki_der(bytes.fromhex(case["pk"]), case["set"]))
    (d / "msg.bin").write_bytes(bytes.fromhex(case["msg"]))
    (d / "sig.bin").write_bytes(bytes.fromhex(case["sig"]))
    cmd = [
        OSS_BIN,
        "pkeyutl",
        "-verify",
        "-pubin",
        "-keyform",
        "DER",
        "-inkey",
        d / "pk.der",
        "-rawin",
        "-in",
        d / "msg.bin",
        "-sigfile",
        d / "sig.bin",
    ]
    ctx = bytes.fromhex(case["ctx"])
    if ctx:
        cmd += ["-pkeyopt", "context-string:" + ctx.decode("latin-1")]
    e = run(cmd, cwd=d)
    text = e["stdout"] + e["stderr"]
    if e["rc"] == 0 and "Verified Successfully" in text:
        return {"class": "accept", "detail": text.strip()}
    if "Verification Failure" in text:
        return {"class": "invalid", "detail": text.strip().splitlines()[0]}
    return {
        "class": "error",
        "detail": text.strip().splitlines()[0] if text.strip() else f"rc={e['rc']}",
    }


# ------------------------------------------------------------------- main flow
def main():
    global EV, OSS_BIN
    ap = argparse.ArgumentParser()
    ap.add_argument("--go-exe", required=True)
    ap.add_argument("--evidence-dir", default=str(EV))
    args = ap.parse_args()
    EV = Path(args.evidence_dir)
    OSS_BIN = shutil.which("openssl")
    OSS = EV / "ossl"
    OSS.mkdir(parents=True, exist_ok=True)

    vectors_path = EV / "vectors.json"
    e = run([args.go_exe, "-mode", "emit", "-out", vectors_path])
    if e["rc"] != 0:
        raise SystemExit(f"go emit failed:\n{e['stdout']}\n{e['stderr']}")
    vectors = json.loads(vectors_path.read_text())

    cases = build_cases(vectors)

    # Mutation effectiveness: a signature-mutation cell whose bytes equal the
    # base signature would be vacuous (it would "reject" for the wrong reason).
    base_sig = {x["set"]: x["sig"] for x in vectors["vectors"] if x["id"].endswith("/base")}
    vacuous = [
        c["id"]
        for c in cases
        if c["group"]
        in ("g2-signature-length", "g3-bitflip", "g4-response-bound", "g5-hint-encoding")
        and c["expect"] != "accept"
        and c["sig"] == base_sig[c["set"]]
    ]

    # Self-checks of this driver's encoding model against Go-produced bytes.
    selftest = {}
    for set_name in PARAMS:
        v = next(x for x in vectors["vectors"] if x["id"] == f"{set_name}/base")
        sig = bytes.fromhex(v["sig"])
        p = PARAMS[set_name]
        ch_len, z_len, hint_len = regions(set_name, sig)
        z = unpack_coeffs(sig[ch_len : ch_len + z_len], p["gamma1"], p["l"] * 256)
        selftest[set_name] = {
            "z_repack_identical": pack_coeffs(z, p["gamma1"]) == sig[ch_len : ch_len + z_len],
            "hint_repack_identical": hint_pack(
                hint_unpack(sig[ch_len + z_len :], p["omega"], p["k"]), p["omega"], p["k"]
            )
            == sig[ch_len + z_len :],
            "z_max_abs": max(abs(c) for c in z),
            "z_bound": p["gamma1"] - p["beta"],
        }

    # ---- G9: external-mu extension. mu is re-derived from the FIPS 204 formula.
    base44 = next(x for x in vectors["vectors"] if x["id"] == "ML-DSA-44/base")
    pk44, msg44, ctx44 = (
        bytes.fromhex(base44["pk"]),
        bytes.fromhex(base44["msg"]),
        bytes.fromhex(base44["ctx"]),
    )
    mu44 = fips204_mu(pk44, msg44, ctx44)
    smu = go_mode(
        args.go_exe,
        "signmu",
        [{"id": "44_mu", "set": "ML-DSA-44", "seed": base44["seed"], "mu": mu44.hex()}],
        EV / "signmu_in.json",
        EV / "signmu_out.json",
    )[0]
    extmu = {"mu_hex": mu44.hex(), "go_sign_mu_err": smu.get("err", "")}
    if smu.get("sig"):
        extmu_sig = bytes.fromhex(smu["sig"])
        cases.append(
            cell(
                "extmu/go_sigmu_verify_accept",
                "g9-external-mu",
                "ML-DSA-44",
                pk44,
                msg44,
                ctx44,
                extmu_sig,
                "accept",
                "Go SignExternalMu(mu) then the normal Verify(pk, M, sig, ctx)",
            )
        )
        cases.append(
            cell(
                "extmu/go_sigmu_wrong_ctx_reject",
                "g9-external-mu",
                "ML-DSA-44",
                pk44,
                msg44,
                b"other",
                extmu_sig,
                "invalid",
                "the same external-mu signature under a different context",
            )
        )
        sk44 = PRIV["ML-DSA-44"].from_seed_bytes(bytes.fromhex(base44["seed"]))
        if sk44.public_key().public_bytes_raw() != pk44:
            raise SystemExit("pyca and Go disagree on the key derived from the same seed")
        pyca_sig = sk44.sign_mu(mu44)
        cases.append(
            cell(
                "extmu/pyca_sigmu_verify_accept",
                "g9-external-mu",
                "ML-DSA-44",
                pk44,
                msg44,
                ctx44,
                pyca_sig,
                "accept",
                "pyca sign_mu(mu) then the normal verify path",
            )
        )
        extmu.update(
            {
                "pyca_sign_mu_len": len(pyca_sig),
                "pyca_sign_mu_deterministic": sk44.sign_mu(mu44) == pyca_sig,
                "pyca_verify_mu_accepts_go_sig": _try(
                    lambda: PUB["ML-DSA-44"].from_public_bytes(pk44).verify_mu(extmu_sig, mu44)
                ),
                "pyca_verify_mu_accepts_pyca_sig": _try(
                    lambda: PUB["ML-DSA-44"].from_public_bytes(pk44).verify_mu(pyca_sig, mu44)
                ),
            }
        )
    (EV / "extmu.json").write_text(json.dumps(extmu, indent=1))

    # ---- interoperability signatures from pyca over the same seed-derived keys
    interop = {}
    for set_name in PARAMS:
        v = next(x for x in vectors["vectors"] if x["id"] == f"{set_name}/base")
        sk = PRIV[set_name].from_seed_bytes(bytes.fromhex(v["seed"]))
        pk, msg, ctx = bytes.fromhex(v["pk"]), bytes.fromhex(v["msg"]), bytes.fromhex(v["ctx"])
        interop[set_name] = {
            "keygen_from_seed_matches_go": sk.public_key().public_bytes_raw() == pk
        }
        if not interop[set_name]["keygen_from_seed_matches_go"]:
            raise SystemExit(f"keygen mismatch between Go and pyca for {set_name}")
        sig = sk.sign(msg, ctx)
        cases.append(
            cell(
                f"interop/{set_name}/pyca_sig_accept",
                "g1-baseline",
                set_name,
                pk,
                msg,
                ctx,
                sig,
                "accept",
                "signature produced by pyca/OpenSSL over the same key, message and context",
            )
        )
        cases.append(
            cell(
                f"interop/{set_name}/pyca_sig_wrong_ctx",
                "g1-baseline",
                set_name,
                pk,
                msg,
                b"mldsa-edge-v2",
                sig,
                "invalid",
                "pyca signature verified under a different context",
            )
        )
        interop[set_name]["pyca_sig_len"] = len(sig)

    # ---- pyca-side API cells mirroring the Go api_cells (sign side, seed, mu).
    pyca_api = []

    def pcell(cid, fn, note):
        try:
            fn()
            pyca_api.append({"id": cid, "ok": True, "err": "", "note": note})
        except Exception as e:  # noqa: BLE001
            pyca_api.append(
                {"id": cid, "ok": False, "err": f"{type(e).__name__}: {e}", "note": note}
            )

    sk44 = PRIV["ML-DSA-44"].from_seed_bytes(bytes.fromhex(base44["seed"]))
    pcell(
        "sign_ctx_255_bytes_accept",
        lambda: sk44.sign(msg44, ctx44[:0] + b"x" * 255),
        "255-byte context",
    )
    pcell(
        "sign_ctx_255_bytes_utf8_accept",
        lambda: sk44.sign(msg44, b"a" + b"\xc3\xa9" * 127),
        "127 x U+00E9 + 'a' = 255 bytes",
    )
    pcell(
        "sign_ctx_256_bytes_error",
        lambda: sk44.sign(msg44, b"x" * 256),
        "FIPS 204 Algorithm 2 step 1",
    )
    pcell(
        "sign_ctx_256_bytes_utf8_error",
        lambda: sk44.sign(msg44, b"\xc3\xa9" * 128),
        "256 bytes / 128 runes",
    )
    pcell(
        "keygen_seed_31_error",
        lambda: PRIV["ML-DSA-44"].from_seed_bytes(b"\x00" * 31),
        "seed must be 32 bytes",
    )
    pcell(
        "keygen_seed_33_error",
        lambda: PRIV["ML-DSA-44"].from_seed_bytes(b"\x00" * 33),
        "seed must be 32 bytes",
    )
    pcell("sign_mu_63_error", lambda: sk44.sign_mu(b"\x00" * 63), "mu must be 64 bytes")
    pcell("sign_mu_65_error", lambda: sk44.sign_mu(b"\x00" * 65), "mu must be 64 bytes")

    def hedged_check():
        a = sk44.sign(msg44, ctx44)
        b = sk44.sign(msg44, ctx44)
        assert a != b, "pyca sign produced two identical signatures"
        pk = PUB["ML-DSA-44"].from_public_bytes(sk44.public_key().public_bytes_raw())
        pk.verify(a, msg44, ctx44)
        pk.verify(b, msg44, ctx44)

    pcell(
        "sign_hedged_non_deterministic",
        hedged_check,
        "two signatures over the same input differ and both verify (hedged signing)",
    )
    (EV / "pyca_api_cells.json").write_text(json.dumps(pyca_api, indent=1))

    go_results = {
        r["id"]: r
        for r in go_mode(args.go_exe, "verify", cases, EV / "cases.json", EV / "go_verify.json")
    }
    pyca_results = {c["id"]: pyca_verify(c) for c in cases}

    # ---- OpenSSL CLI: full matrix for ML-DSA-44, baselines elsewhere.
    ossl_results = {}
    if OSS_BIN:
        for c in cases:
            ctx = bytes.fromhex(c["ctx"])
            if c["set"] != "ML-DSA-44" and c["id"] != f"{c['set']}/g1_base_accept":
                ossl_results[c["id"]] = {
                    "class": "not_tested",
                    "detail": "CLI matrix restricted to ML-DSA-44 (baselines only elsewhere)",
                }
            elif not all(0x20 <= b < 0x7F for b in ctx):
                ossl_results[c["id"]] = {
                    "class": "not_tested",
                    "detail": "context bytes cannot be expressed as -pkeyopt text",
                }
            elif not c["msg"]:
                ossl_results[c["id"]] = {
                    "class": "not_tested",
                    "detail": "OpenSSL 3.6.5 pkeyutl rejects a zero-length message file "
                    "('Could not allocate 0 bytes for oneshot sign/verify buffer')",
                }
            else:
                ossl_results[c["id"]] = ossl_cli_verify(c, OSS / "cells")
    else:
        for c in cases:
            ossl_results[c["id"]] = {"class": "not_tested", "detail": "openssl CLI not found"}
    (EV / "ossl_cli.json").write_text(json.dumps(ossl_results, indent=1))

    # ---- deterministic-signature agreement with the OpenSSL CLI.
    det = {"sets": [], "spki_builder_matches_openssl": None}
    if OSS_BIN:
        for set_name in PARAMS:
            v = next(x for x in vectors["vectors"] if x["id"] == f"{set_name}/base")
            d = OSS / "det" / set_name
            d.mkdir(parents=True, exist_ok=True)
            key = d / "key.pem"
            e = run([OSS_BIN, "genpkey", "-algorithm", set_name, "-out", key])
            if e["rc"] != 0:
                det["sets"].append({"set": set_name, "error": e["stderr"].strip()})
                continue
            seed, pk_raw = parse_openssl_key(key, d)
            msg, ctx = bytes.fromhex(v["msg"]), bytes.fromhex(v["ctx"])
            rec = {
                "set": set_name,
                "openssl_seed": seed.hex(),
                "openssl_pk": pk_raw.hex(),
                "openssl_pk_len": len(pk_raw),
            }
            # Go must derive the identical public key from the OpenSSL seed.
            der = go_mode(
                args.go_exe,
                "derive",
                [{"id": "d", "set": set_name, "seed": seed.hex()}],
                d / "derive_in.json",
                d / "derive_out.json",
            )[0]
            rec["keygen_from_seed_matches_openssl"] = der.get("pk") == pk_raw.hex()
            rec["derive_err"] = der.get("err", "")
            gorec = go_mode(
                args.go_exe,
                "signdet",
                [
                    {
                        "id": "s",
                        "set": set_name,
                        "seed": seed.hex(),
                        "msg": msg.hex(),
                        "ctx": ctx.hex(),
                    }
                ],
                d / "sign_in.json",
                d / "sign_out.json",
            )[0]
            rec["go_sign_err"] = gorec.get("err", "")
            (d / "msg.bin").write_bytes(msg)
            sigfile = d / "sig_ossl_det.bin"
            e = run(
                [
                    OSS_BIN,
                    "pkeyutl",
                    "-sign",
                    "-inkey",
                    key,
                    "-rawin",
                    "-in",
                    d / "msg.bin",
                    "-out",
                    sigfile,
                    "-pkeyopt",
                    "context-string:" + ctx.decode("latin-1"),
                    "-pkeyopt",
                    "deterministic:1",
                ],
                cwd=d,
            )
            rec["openssl_sign_rc"] = e["rc"]
            rec["openssl_sign_err"] = e["stderr"].strip()[:300]
            if e["rc"] == 0 and gorec.get("sig"):
                ossl_sig = sigfile.read_bytes()
                rec["ossl_sig_len"] = len(ossl_sig)
                rec["byte_identical_to_go_deterministic"] = ossl_sig.hex() == gorec["sig"]
                rec["go_verifies_ossl_sig"] = go_mode(
                    args.go_exe,
                    "verify",
                    [
                        {
                            "id": "v",
                            "set": set_name,
                            "pk": pk_raw.hex(),
                            "msg": msg.hex(),
                            "ctx": ctx.hex(),
                            "sig": ossl_sig.hex(),
                        }
                    ],
                    d / "v_in.json",
                    d / "v_out.json",
                )[0]
                rec["pyca_verifies_ossl_sig"] = _try(
                    partial(_verify_with, PUB[set_name], pk_raw, ossl_sig, msg, ctx)
                )
                pder = d / "gopk.der"
                pder.write_bytes(spki_der(pk_raw, set_name))
                (d / "sig_go.bin").write_bytes(bytes.fromhex(gorec["sig"]))
                e = run(
                    [
                        OSS_BIN,
                        "pkeyutl",
                        "-verify",
                        "-pubin",
                        "-keyform",
                        "DER",
                        "-inkey",
                        pder,
                        "-rawin",
                        "-in",
                        d / "msg.bin",
                        "-sigfile",
                        d / "sig_go.bin",
                        "-pkeyopt",
                        "context-string:" + ctx.decode("latin-1"),
                    ],
                    cwd=d,
                )
                rec["openssl_verifies_go_sig"] = e["rc"] == 0 and "Verified Successfully" in (
                    e["stdout"] + e["stderr"]
                )
                rec["openssl_verify_go_detail"] = (
                    (e["stdout"] + e["stderr"]).strip().splitlines()[0]
                )
            det["sets"].append(rec)
        # Validate the hand-built SPKI encoder against OpenSSL's own encoder.
        d = OSS / "spki_check"
        d.mkdir(parents=True, exist_ok=True)
        run([OSS_BIN, "genpkey", "-algorithm", "ML-DSA-44", "-out", d / "key.pem"])
        run(
            [
                OSS_BIN,
                "pkey",
                "-in",
                d / "key.pem",
                "-pubout",
                "-outform",
                "DER",
                "-out",
                d / "pub.der",
            ]
        )
        _, pk_raw = parse_openssl_key(d / "key.pem", d)
        det["spki_builder_matches_openssl"] = (
            spki_der(pk_raw, "ML-DSA-44") == (d / "pub.der").read_bytes()
        )
        # Context-length gate on the CLI sign path: 255 accepted, 256 rejected.
        d2 = OSS / "ctx256"
        d2.mkdir(parents=True, exist_ok=True)
        run([OSS_BIN, "genpkey", "-algorithm", "ML-DSA-44", "-out", d2 / "key.pem"])
        (d2 / "msg.bin").write_bytes(msg44)
        e255 = run(
            [
                OSS_BIN,
                "pkeyutl",
                "-sign",
                "-inkey",
                d2 / "key.pem",
                "-rawin",
                "-in",
                d2 / "msg.bin",
                "-out",
                d2 / "sig255.bin",
                "-pkeyopt",
                "context-string:" + "x" * 255,
            ],
            cwd=d2,
        )
        e256 = run(
            [
                OSS_BIN,
                "pkeyutl",
                "-sign",
                "-inkey",
                d2 / "key.pem",
                "-rawin",
                "-in",
                d2 / "msg.bin",
                "-out",
                d2 / "sig256.bin",
                "-pkeyopt",
                "context-string:" + "x" * 256,
            ],
            cwd=d2,
        )
        det["cli_sign_ctx_255_rc"] = e255["rc"]
        det["cli_sign_ctx_256_rc"] = e256["rc"]
        det["cli_sign_ctx_256_stderr"] = e256["stderr"].strip().splitlines()[:2]
    (EV / "deterministic_agreement.json").write_text(json.dumps(det, indent=1))

    # ---- exhaustive single-byte minimum-bit sweep over one signature per set
    sweep = {}
    for set_name in PARAMS:
        v = next(x for x in vectors["vectors"] if x["id"] == f"{set_name}/base")
        pk, msg, ctx, sig = (bytes.fromhex(v[k]) for k in ("pk", "msg", "ctx", "sig"))
        batch = [
            {
                "id": f"flip/{set_name}/-1",
                "set": set_name,
                "pk": pk.hex(),
                "msg": msg.hex(),
                "ctx": ctx.hex(),
                "sig": sig.hex(),
            }
        ]
        for i in range(len(sig)):
            batch.append(
                {
                    "id": f"flip/{set_name}/{i}",
                    "set": set_name,
                    "pk": pk.hex(),
                    "msg": msg.hex(),
                    "ctx": ctx.hex(),
                    "sig": flip(sig, i, 0).hex(),
                }
            )
        gres = {
            r["id"]: r
            for r in go_mode(
                args.go_exe,
                "verify",
                batch,
                EV / f"sweep_in_{set_name}.json",
                EV / f"sweep_out_{set_name}.json",
            )
        }
        (EV / f"sweep_in_{set_name}.json").unlink()  # bulk input, regenerable, 40+ MB per set
        go_accept = [b["id"] for b in batch if classify_go(gres[b["id"]]) == "accept"]
        pyca_accept = [b["id"] for b in batch if pyca_verify(b)["class"] == "accept"]
        sweep[set_name] = {
            "positions": len(sig),
            "control_unmutated_accepted_by_go": gres[f"flip/{set_name}/-1"]["ok"],
            "control_unmutated_accepted_by_pyca": pyca_verify(batch[0])["class"] == "accept",
            "go_accepted": go_accept,
            "pyca_accepted": pyca_accept,
            "go_accepted_count": len(go_accept),
            "pyca_accepted_count": len(pyca_accept),
        }
    (EV / "flip_sweep.json").write_text(json.dumps(sweep, indent=1))

    # ------------------------------------------------------------------ matrix
    rows = []
    for c in cases:
        g = go_results[c["id"]]
        go_cls = classify_go(g)
        p = pyca_results[c["id"]]
        o = ossl_results[c["id"]]
        classes = {"go": go_cls, "pyca": p["class"], "ossl_cli": o["class"]}
        tested = {k: v for k, v in classes.items() if v != "not_tested"}
        acceptance = {k: ("accept" if v == "accept" else "not_accepted") for k, v in tested.items()}
        agree_accept = len(set(acceptance.values())) == 1
        accepted = all(v == "accept" for v in acceptance.values())
        want_accept = c["expect"] == "accept"
        if not agree_accept:
            status = "DIVERGENT"
        elif accepted == want_accept:
            status = "PASS"
        else:
            status = "FAIL"
        classes_differ = len(set(tested.values())) > 1
        rows.append(
            {
                "id": c["id"],
                "group": c["group"],
                "set": c["set"],
                "expect": c["expect"],
                "note": c["note"],
                "go_class": go_cls,
                "go_stage": g["stage"],
                "go_err": g.get("err", ""),
                "pyca_class": p["class"],
                "pyca_stage": p["stage"],
                "pyca_detail": p["detail"],
                "ossl_cli_class": o["class"],
                "ossl_cli_detail": o["detail"],
                "agree_accept": agree_accept,
                "class_differs": classes_differ,
                "status": status,
            }
        )

    header = [
        "id",
        "group",
        "set",
        "expect",
        "go_class",
        "pyca_class",
        "ossl_cli_class",
        "agree_accept",
        "class_differs",
        "status",
        "go_err",
        "pyca_detail",
        "note",
    ]
    with open(EV / "matrix.tsv", "w", encoding="utf-8", newline="") as f:
        f.write("\t".join(header) + "\n")
        for r in rows:
            f.write(
                "\t".join(str(r[h]).replace("\t", " ").replace("\n", " ") for h in header) + "\n"
            )
    (EV / "rows.json").write_text(json.dumps(rows, indent=1))

    summary = {
        "go": {
            "version": vectors["go_version"],
            "goos": vectors["goos"],
            "goarch": vectors["goarch"],
            "api_cells": vectors["api_cells"],
        },
        "pyca": {
            "version": _pkg_version("cryptography"),
            "openssl": _openssl_version(),
            "api_cells": pyca_api,
        },
        "ossl_cli": _cli_version(),
        "cells": len(rows),
        "by_status": {
            s: sum(1 for r in rows if r["status"] == s) for s in ("PASS", "FAIL", "DIVERGENT")
        },
        "by_group": {
            g: sum(1 for r in rows if r["group"] == g) for g in sorted({r["group"] for r in rows})
        },
        "class_differs": [r["id"] for r in rows if r["class_differs"] and r["status"] == "PASS"],
        "selftest": selftest,
        "vacuous_mutation_cells": vacuous,
        "flip_sweep": sweep,
        "interop": interop,
        "non_pass": [r["id"] for r in rows if r["status"] != "PASS"],
        "divergent": [r["id"] for r in rows if r["status"] == "DIVERGENT"],
    }
    (EV / "summary.json").write_text(json.dumps(summary, indent=1))
    (EV / "commands.json").write_text(json.dumps(CMDS, indent=1))

    print(
        json.dumps(
            {k: summary[k] for k in ("cells", "by_status", "by_group", "non_pass", "divergent")},
            indent=1,
        )
    )
    for r in rows:
        if r["status"] != "PASS" or r["class_differs"]:
            print(
                f"{r['status']:9s} {r['id']:52s} expect={r['expect']:16s} go={r['go_class']:8s} "
                f"pyca={r['pyca_class']:8s} cli={r['ossl_cli_class']:10s} {r['note'][:60]}"
            )


def _try(fn):
    try:
        return {"ok": True, "detail": str(fn())}
    except Exception as e:  # noqa: BLE001
        return {"ok": False, "detail": f"{type(e).__name__}: {e}"}


def _verify_with(pub_cls, pk_bytes, sig, msg, ctx):
    pub_cls.from_public_bytes(pk_bytes).verify(sig, msg, ctx)


def _pkg_version(name):
    import importlib.metadata as md

    return md.version(name)


def _openssl_version():
    from cryptography.hazmat.backends.openssl.backend import backend

    return backend.openssl_version_text()


def _cli_version():
    if not shutil.which("openssl"):
        return None
    e = run([shutil.which("openssl"), "version"])
    return (e["stdout"] + e["stderr"]).strip()


def parse_openssl_key(pem_path, workdir):
    """Extract (seed, raw public key) from an OpenSSL ML-DSA key pair.

    OpenSSL encodes PrivateKeyInfo.privateKey as
        SEQUENCE { OCTET STRING seed(32), OCTET STRING expanded-sk }
    which pyca cannot deserialize, so the DER is walked by hand.
    """
    der = workdir / "key.der"
    e = run([OSS_BIN, "pkey", "-in", pem_path, "-outform", "DER", "-out", der])
    if e["rc"] != 0:
        raise SystemExit(f"pkey DER failed: {e['stderr']}")
    b = der.read_bytes()

    def read_tlv(buf, off, want=None):
        tag = buf[off]
        ln = buf[off + 1]
        off += 2
        if ln & 0x80:
            n = ln & 0x7F
            ln = int.from_bytes(buf[off : off + n], "big")
            off += n
        if want is not None:
            assert tag == want, (hex(tag), hex(want))
        return tag, off, ln

    _, off, _ = read_tlv(b, 0, 0x30)  # PrivateKeyInfo; children start at content
    _, off, ln = read_tlv(b, off, 0x02)  # version
    off += ln
    _, off, ln = read_tlv(b, off, 0x30)  # AlgorithmIdentifier
    off += ln
    _, off, _ = read_tlv(
        b, off, 0x04
    )  # privateKey OCTET STRING; its content is the nested SEQUENCE
    _, off, _ = read_tlv(b, off, 0x30)  # SEQUENCE; children start at content
    _, off, ln = read_tlv(b, off, 0x04)  # seed
    seed = b[off : off + ln]
    pub = workdir / "key_pub.der"
    run([OSS_BIN, "pkey", "-in", pem_path, "-pubout", "-outform", "DER", "-out", pub])
    spki = pub.read_bytes()
    _, off, _ = read_tlv(spki, 0, 0x30)
    _, off, ln = read_tlv(spki, off, 0x30)
    off += ln
    _, off, ln = read_tlv(spki, off, 0x03)
    assert spki[off] == 0, "unused-bits byte must be zero"
    return seed, spki[off + 1 : off + ln]


if __name__ == "__main__":
    main()
