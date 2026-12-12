#!/usr/bin/env python3
"""Summarises a stored evidence matrix (matrix.json) into text tables.

Kept separate from run_matrix.py so every table in the report can be
regenerated from stored evidence without re-running the experiment.
"""

import json
import os
import sys
from collections import Counter


def summary(m):
    cells = m["cells"]
    print("rows", len(m["rows"]), "cells", len(cells), Counter(c["status"] for c in cells.values()))
    print()
    print(f"{'case':34s}{'client':12s}{'status':8s}{'api':16s}{'bytes':6s}{'client tail'}")
    for c in cells.values():
        r = c["runs"][0]
        tail = ",".join(
            str(e.get("alert") or e.get("record") or e.get("inner_type") or e.get("outer_type"))
            for e in (r.get("post_fin_decoded") or [])
        )
        print(
            f"{c['case']:34s}{c['client']:12s}{c['status']:8s}"
            f"{','.join(c['observed_api']):16s}{str(r['bytes_delivered']):6s}{tail}"
        )
    print()
    for d in m["divergence"]:
        print(d["case"], "->", d["by_client"])


def detail(m):
    print("== exact client-visible results (repeat 0) ==")
    for c in m["cells"].values():
        r = c["runs"][0]
        print(
            f"{c['case']:34s} {c['client']:11s} api={r['api_norm']:14s} "
            f"type={str(r['error_type']):22s} err={r['error']}"
        )

    print()
    print("== wire position (repeat 0) ==")
    for c in m["cells"].values():
        r = c["runs"][0]
        tr = json.load(open(os.path.join(r["run_dir"], "server.json")))
        acts = [(a["label"], a["offset"], a["length"]) for a in tr.get("actions", [])]
        print(
            f"{c['case']:34s} {c['client']:11s} suite={tr.get('suite')} "
            f"hs_bytes={tr.get('handshake_bytes')} fin_at={tr.get('fin_at')} "
            f"total={tr.get('total_bytes_sent')} "
            f"trunc={tr.get('truncated_record_sent_len')}/{tr.get('truncated_record_full_len')} "
            f"last={[(a[0], a[1]) for a in acts[-2:]]}"
        )

    print()
    print("== per-cell invariants ==")
    for c in m["cells"].values():
        print(c["case"], c["client"], c["invariants"])

    print()
    print("== repeat stability (api result, delivered bytes) ==")
    for c in m["cells"].values():
        print(
            c["case"],
            c["client"],
            [(r["api_norm"], r["bytes_delivered"]) for r in c["runs"]],
        )


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    path = args[0] if args else "matrix.json"
    m = json.load(open(path))
    if "--detail" in sys.argv:
        detail(m)
    else:
        summary(m)


if __name__ == "__main__":
    main()
