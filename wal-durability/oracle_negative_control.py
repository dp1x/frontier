#!/usr/bin/env python3
"""Negative control for the completeness oracle.

Builds a database with two acknowledged 5-row transactions, verifies it PASSes, then
deletes three rows of one acknowledged transaction and verifies that:

  * the completeness oracle (runner.inspect_db + the run_cell verdict rule) FAILs, and
  * a presence-only check (does every acknowledged seq still exist?) still says PASS,

which is the blind spot the independent review demonstrated. Run with an output directory.
"""

import json
import os
import sqlite3
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from runner import inspect_db  # noqa: E402

RUN_ID = "oracle-control"
SIZE = 64
BLOCK = 1000
TXNS = {0: 5, 1: 5}


def payload(seq):
    prefix = f"{RUN_ID}|{seq}|".encode()
    return prefix + b"." * (SIZE - len(prefix))


def build(db):
    conn = sqlite3.connect(db, isolation_level=None)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, seq INTEGER NOT NULL,"
                 " payload BLOB NOT NULL)")
    for seq, n in TXNS.items():
        conn.execute("BEGIN IMMEDIATE")
        conn.executemany("INSERT INTO t (id, seq, payload) VALUES (?, ?, ?)",
                         [(seq * BLOCK + i, seq, payload(seq)) for i in range(n)])
        conn.execute("COMMIT")
    conn.close()


def completeness_verdict(obs):
    comp = obs["completeness"]
    ok = (obs["integrity_check"] == ["ok"] and obs["bad_payload_rows"] == 0
          and comp["missing_ids"] == 0 and comp["short_seq_count"] == 0
          and comp["unexpected_rows"] == 0 and comp["allowed_extra_ok"])
    return ("PASS" if ok else "FAIL"), comp


def presence_verdict(obs, acked):
    """The pre-review rule: only whole-transaction disappearance was checked."""
    return "PASS" if not (set(acked) - set(obs["seqs"])) else "FAIL"


def main(out):
    os.makedirs(out, exist_ok=True)
    db = os.path.join(out, "oracle.db")
    for suffix in ("", "-wal", "-shm"):
        if os.path.exists(db + suffix):
            os.remove(db + suffix)
    build(db)
    sizes = {"default": SIZE}
    expected = dict(TXNS)
    before = inspect_db(db, RUN_ID, sizes, BLOCK, expected, {})
    v_before, comp_before = completeness_verdict(before)

    conn = sqlite3.connect(db, isolation_level=None)
    conn.execute("DELETE FROM t WHERE seq = 1 AND id > 1001")   # 5 rows -> 2 rows
    conn.close()
    after = inspect_db(db, RUN_ID, sizes, BLOCK, expected, {})
    v_after, comp_after = completeness_verdict(after)

    result = {
        "db": db,
        "transactions": {str(k): v for k, v in TXNS.items()},
        "before_delete": {"rows": before["row_count"], "seqs": before["seqs"],
                          "completeness": comp_before, "completeness_verdict": v_before,
                          "presence_verdict": presence_verdict(before, expected)},
        "after_delete": {"rows": after["row_count"], "seqs": after["seqs"],
                         "completeness": comp_after, "completeness_verdict": v_after,
                         "presence_verdict": presence_verdict(after, expected)},
        "expected_outcome": {
            "completeness_verdict_after_delete": "FAIL",
            "presence_verdict_after_delete": "PASS",
        },
        "result": ("PASS" if v_before == "PASS" and v_after == "FAIL"
                   and presence_verdict(after, expected) == "PASS" else "FAIL"),
    }
    with open(os.path.join(out, "oracle_control.json"), "w", encoding="utf-8") as f:
        json.dump(result, f, indent=1, sort_keys=True)
    print(json.dumps(result, indent=1, sort_keys=True))
    return 0 if result["result"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
