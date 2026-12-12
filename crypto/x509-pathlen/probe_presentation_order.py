"""Does any core's verdict depend on the order of the supplied intermediates?

Why this probe exists, and the error it first made
--------------------------------------------------
On every self-issued cell of both corpora, pyca/cryptography rejects with reason
class ``signature`` ("candidates exhausted: signature does not match").  A
self-issued certificate has, by definition, the same DN in subject and issuer, so
its predecessor shares its subject DN and every certificate issued by the
re-issued key names a DN that both satisfy.  A path builder that resolves an
issuer by DN alone has two candidates and only one holds the signing key.

The first version of this probe reversed the intermediate list for all four
cores and reported that certvalidator changed verdict.  That reading was WRONG,
and an independent review caught it.  ``certvalidator.validate_path`` does not
build paths: it walks the ``ValidationPath`` the caller hands it, in order, and
checks each certificate's signature against the previous one
(``validate.py:299-301``).  Reversing the intermediates produces
``[anchor, reversed intermediates, target]``, which is not a certification path
at all, so the signature rejection is the expected response to an invalid input
-- not evidence about certvalidator.  The low-level call is kept in this probe
under an explicit name so the mistake stays visible and cannot be re-derived.

The component an order-sensitivity claim is about is the PATH BUILDER, so this
probe drives certvalidator twice:

  certvalidator-builder       ``CertificateValidator``, unordered intermediates
  certvalidator-validate_path ``validate_path``, caller-ordered path

For pyca, ``ServerVerifier.verify(target, intermediates)`` takes an unordered
intermediate list and builds paths itself, so the same probe is valid for it.
OpenSSL and Go are invoked with the same unordered set in both orders.

Reading the output: a verdict change between forward and reversed orders is only
interpretable for a core that builds paths.  For the caller-ordered driver a
change is expected and means nothing.

Usage::

    python crypto/x509-pathlen/probe_presentation_order.py --out <dir>
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import impl_drivers as drv  # noqa: E402
from minimal_chain import build as build_minimal  # noqa: E402

VERIFY_TIME = dt.datetime(2025, 6, 1, 12, 0, 0, tzinfo=dt.UTC)

T_CASES = {
    "T3": ("R", ["C0", "S_none", "EE_T3"]),
    "T4": ("R", ["C2", "S0", "IS0", "EE_T4"]),
    "T5": ("R", ["C2", "S1", "IS1", "EE_T5"]),
}

#: The first four build paths from an unordered intermediate set; the last walks
#: the caller's path in order and is kept only to keep revision 1's mistake
#: visible.
CORES = ("cryptography", "certvalidator-builder", "certvalidator-validate_path",
         "openssl", "go")


def load_t() -> dict[str, bytes]:
    base = HERE / "selfissued"
    manifest = json.loads((base / "manifest.json").read_text(encoding="utf-8"))
    out = {}
    for path, expected in manifest["files"].items():
        if not path.endswith(".der"):
            continue
        data = (base / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit(f"committed DER hash mismatch for {path}")
        out[Path(path).stem] = data
    return out


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=str(HERE / "_presentation_order"))
    args = parser.parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    _, certs, min_cases = build_minimal()
    t_der = load_t()

    cases = []
    for case in min_cases:
        if any(certs[label].self_issued for label in case.path):
            cases.append({
                "id": case.case_id,
                "anchor_der": certs[case.anchor].der,
                "intermediates": [certs[label].der for label in case.path[:-1]],
                "target_der": certs[case.path[-1]].der,
                "note": case.isolates,
            })
    for case_id, (anchor, path) in T_CASES.items():
        cases.append({
            "id": case_id,
            "anchor_der": t_der[anchor],
            "intermediates": [t_der[label] for label in path[:-1]],
            "target_der": t_der[path[-1]],
            "note": "committed selfissued DER",
        })

    def ordered(case: dict, order: str) -> list[bytes]:
        inter = list(case["intermediates"])
        if order == "reversed":
            inter = list(reversed(inter))
        return inter + [case["target_der"]]

    go_cases = [{"id": f"{case['id']}_{order}", "anchor_der": case["anchor_der"],
                 "chain_ders": ordered(case, order)}
                for case in cases for order in ("forward", "reversed")]
    go_results, _ = drv.run_go_batch(go_cases, HERE / "go_verify.go", VERIFY_TIME)

    rows = []
    for case in cases:
        for order in ("forward", "reversed"):
            chain = ordered(case, order)
            for impl in CORES:
                if impl == "cryptography":
                    verdict, detail = drv.run_cryptography(case["anchor_der"], chain,
                                                           VERIFY_TIME)
                    cls = drv.classify_pyca
                elif impl == "certvalidator-builder":
                    verdict, detail = drv.run_certvalidator_builder(case["anchor_der"],
                                                                    chain, VERIFY_TIME)
                    cls = drv.classify_certvalidator
                elif impl == "certvalidator-validate_path":
                    verdict, detail = drv.run_certvalidator(case["anchor_der"], chain,
                                                            VERIFY_TIME)
                    cls = drv.classify_certvalidator
                elif impl == "openssl":
                    verdict, detail, _cmd = drv.run_openssl(
                        out / "openssl_work" / f"{case['id']}_{order}",
                        case["anchor_der"], chain, VERIFY_TIME)
                    cls = drv.classify_openssl
                else:
                    verdict, detail = go_results[f"{case['id']}_{order}"]
                    cls = drv.classify_go
                rows.append({
                    "id": case["id"], "impl": impl, "order": order,
                    "verdict": verdict,
                    "class": cls(detail) if verdict == "REJECT" else "-",
                    "detail": detail,
                })

    slim = [{k: r[k] for k in ("id", "impl", "order", "verdict", "class", "detail")}
            for r in rows]
    (out / "presentation_order.json").write_text(json.dumps({
        "verify_time": VERIFY_TIME.isoformat(),
        "env": drv.env_fingerprint(),
        "note": (
            "Order is only interpretable for cores that build paths: "
            "cryptography, certvalidator-builder, OpenSSL and Go. "
            "certvalidator-validate_path takes a caller-ordered path; a reversed "
            "input is not a certification path and its rejection is expected."
        ),
        "rows": slim,
    }, indent=2), encoding="utf-8")
    (out / "presentation_order.tsv").write_text(
        "case\timpl\torder\tverdict\tclass\tdetail\n"
        + "\n".join("\t".join([r["id"], r["impl"], r["order"], r["verdict"],
                               r["class"], r["detail"].replace("\t", " ")])
                    for r in slim) + "\n",
        encoding="utf-8")

    print(f"{'case':<12} {'impl':<30} {'forward':<18} {'reversed':<18} changed")
    print("-" * 92)
    for case in cases:
        for impl in CORES:
            fwd = next(r for r in rows if r["id"] == case["id"] and r["impl"] == impl
                       and r["order"] == "forward")
            rev = next(r for r in rows if r["id"] == case["id"] and r["impl"] == impl
                       and r["order"] == "reversed")
            def cell(r):
                return "ACCEPT" if r["verdict"] == "ACCEPT" else f"{r['verdict']}({r['class']})"
            print(f"{case['id']:<12} {impl:<30} {cell(fwd):<18} {cell(rev):<18} "
                  f"{'YES' if cell(fwd) != cell(rev) else '.'}")
        print()
    print(f"written to {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
