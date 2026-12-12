"""Run the 20-case corpus through OpenSSL and Go, alongside the two cores.

Why this adapter exists
-----------------------
`fnd-2026-0016` is scoped to the two cores that had been executed
(pyca/cryptography and certvalidator) and states explicitly that OpenSSL and Go
were NOT measured.  A scope statement that says "unmeasured" is honest but it
leaves the classification resting on two cores, so the cheap remaining step is
to measure the two most widely deployed cores that are available offline.

Two OpenSSL configurations are recorded separately, because they are different
code paths and a configuration effect must not be reported as an implementation
difference:

  openssl-default   ``openssl verify`` with its default policy
  openssl-strict    the same plus ``-x509_strict``

The oracle column is the Frontier oracle's verdict for the same case, read from
``oracle.json``.  It is a comparison column, never an input to the verdict.

Usage::

    python crypto/x509-pathlen/adapter_external.py <corpus-dir>
"""

from __future__ import annotations

import json
import sys
from datetime import datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import impl_drivers as drv  # noqa: E402


def main() -> int:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    if root is None or not (root / "manifest.json").is_file():
        print("usage: adapter_external.py <corpus-dir>  (needs manifest.json)",
              file=sys.stderr)
        return 2

    manifest = json.loads((root / "manifest.json").read_text(encoding="utf-8"))
    oracle = {c["id"]: c for c in
              json.loads((root / "oracle.json").read_text(encoding="utf-8"))}
    at_time = datetime.fromisoformat(manifest["verify_time"])
    certs = {p.stem: p.read_bytes() for p in (root / "certs").glob("*.der")}

    go_cases = [{"id": c["id"], "anchor_der": certs[c["anchor"]],
                 "chain_ders": [certs[label] for label in c["path"]]}
                for c in manifest["cases"]]
    go_results, go_cmd = drv.run_go_batch(go_cases, HERE / "go_verify.go", at_time)

    rows = ["case_id\timpl\tconfig\tverdict\treason_class\tdetail\toracle"]
    commands = [f"go: {go_cmd}"]
    for case in manifest["cases"]:
        cid = case["id"]
        anchor_der = certs[case["anchor"]]
        chain_ders = [certs[label] for label in case["path"]]
        expected = "ACCEPT" if oracle[cid]["accepted"] else "REJECT"

        for strict in (False, True):
            verdict, detail, cmd = drv.run_openssl(
                root / "openssl_work" / cid, anchor_der, chain_ders, at_time,
                strict=strict)
            commands.append(f"{cid} {'strict' if strict else 'default'}: {cmd}")
            cls = drv.classify_openssl(detail) if verdict == "REJECT" else "-"
            rows.append("\t".join([cid, "openssl", "strict" if strict else "default",
                                   verdict, cls, detail.replace("\t", " "),
                                   expected]))

        verdict, detail = go_results[cid]
        cls = drv.classify_go(detail) if verdict == "REJECT" else "-"
        rows.append("\t".join([cid, "go", "ExtKeyUsageAny", verdict, cls,
                               detail.replace("\t", " "), expected]))

    (root / "results_external.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    (root / "results_external.commands.txt").write_text(
        "\n".join(commands) + "\n", encoding="utf-8")
    (root / "results_external.env.json").write_text(
        json.dumps(drv.env_fingerprint(), indent=2), encoding="utf-8")

    cells: dict[tuple[str, str], tuple[str, str, str]] = {}
    for line in rows[1:]:
        cid, impl, config, verdict, cls, _detail, expected = line.split("\t")
        key = "openssl-strict" if (impl == "openssl" and config == "strict") else (
            "openssl-default" if impl == "openssl" else "go")
        cells[(cid, key)] = (verdict, cls, expected)

    print(f"{'case':<30} {'oracle':<7} {'openssl':<8} {'class':<10} "
          f"{'ossl-str':<9} {'class':<10} {'go':<8} {'class':<10}")
    print("-" * 94)
    for case in manifest["cases"]:
        cid = case["id"]
        d = cells[(cid, "openssl-default")]
        s = cells[(cid, "openssl-strict")]
        g = cells[(cid, "go")]
        print(f"{cid:<30} {d[2]:<7} {d[0]:<8} {d[1]:<10} {s[0]:<9} {s[1]:<10} "
              f"{g[0]:<8} {g[1]:<10}")

    total = len(manifest["cases"])
    print()
    for key in ("openssl-default", "openssl-strict", "go"):
        count = sum(int(cells[(case["id"], key)][0] == cells[(case["id"], key)][2])
                    for case in manifest["cases"])
        print(f"{key:<16} {count}/{total} agree with the Frontier oracle")
        pathlen = [case["id"] for case in manifest["cases"]
                   if cells[(case["id"], key)][1] == drv.PATH_LEN]
        print(f"{'':<16} path_len rejections {len(pathlen)} {pathlen}")
    print("\nfull per-cell record: results_external.tsv")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
