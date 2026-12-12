#!/usr/bin/env python3
"""Standalone reproduction of the WAL post-commit and during-checkpoint kills.

Deliberately shares no code with writer.py / runner.py: the child is an inline
script, the acknowledgement log is a text file, and the checks are separate. It
is a repeat on a different code path, not operator-independent reproduction.

    python repro_min.py <out-dir>
"""

import json
import os
import shutil
import sqlite3
import subprocess
import sys
import time

CHILD = r"""
import os, sqlite3, sys, time
db, sync, ac, mode = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
n, pay = int(sys.argv[5]), int(sys.argv[6])
conn = sqlite3.connect(db, isolation_level=None)
conn.execute("PRAGMA journal_mode=WAL")
conn.execute("PRAGMA synchronous=%s" % sync)
conn.execute("PRAGMA wal_autocheckpoint=%d" % ac)
conn.execute("CREATE TABLE IF NOT EXISTS r (id INTEGER PRIMARY KEY, v TEXT NOT NULL)")
conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
blob = "z" * pay
ack = open(os.environ["ACK"], "a", buffering=1)
for i in range(n):
    conn.execute("BEGIN")
    conn.execute("INSERT INTO r (id, v) VALUES (?, ?)", (i, blob))
    conn.execute("COMMIT")
    ack.write("%d\n" % i)
    ack.flush()
    os.fsync(ack.fileno())
    print("ACK %d" % i, flush=True)
if mode == "hold":
    print("STAGE hold", flush=True)
    time.sleep(30)
else:
    print("STAGE checkpoint_start", flush=True)
    got = conn.execute("PRAGMA wal_checkpoint(PASSIVE)").fetchone()
    print("STAGE checkpoint_result %r" % (got,), flush=True)
"""

CASES = [
    # name, sync, autocheckpoint, mode, txns, payload, kill. One row per transaction,
    # id == transaction index, so a completeness check is a set comparison on 0..n-1.
    ("R1-full-postkill", "FULL", 1000, "hold", 300, 256, ("ack", 299, 0)),
    ("R2-normal-postkill", "NORMAL", 1000, "hold", 300, 256, ("ack", 299, 0)),
    ("R3-full-checkpoint-kill", "FULL", 0, "passive", 400, 4096,
     ("stage", "STAGE checkpoint_start", 5)),
    ("R4-full-control", "FULL", 0, "passive", 400, 4096, ("done", None, 0)),
]


def read_acks(path):
    if not os.path.exists(path):
        return []
    with open(path, encoding="utf-8") as f:
        return [int(x) for x in f.read().split()]


def check(db, expect_max, payload):
    conn = sqlite3.connect(db, isolation_level=None)
    out = {}
    try:
        out["integrity"] = [r[0] for r in conn.execute("PRAGMA integrity_check")]
        out["quick"] = [r[0] for r in conn.execute("PRAGMA quick_check")]
        n, lo, hi, total = conn.execute(
            "SELECT count(*), min(id), max(id), total(length(v)) FROM r").fetchone()
        out.update(rows=n, id_min=lo, id_max=hi, total_payload=total,
                   payload_ok=(total == n * payload))
        out["ids"] = [r[0] for r in conn.execute("SELECT id FROM r ORDER BY id")]
        out["tail_ok"] = (hi == expect_max) if expect_max is not None else None
    finally:
        conn.close()
    return out


def main(out):
    os.makedirs(out, exist_ok=True)
    acks_dir = os.path.join(out, "ack")
    os.makedirs(acks_dir, exist_ok=True)
    results = []
    for name, sync, ac, mode, n, pay, kill in CASES:
        cell = os.path.join(out, name)
        os.makedirs(cell, exist_ok=True)
        db = os.path.join(cell, "r.db")
        ack_path = os.path.join(acks_dir, name + ".txt")
        for p in (db, db + "-wal", db + "-shm", ack_path):
            if os.path.exists(p):
                os.remove(p)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", ACK=ack_path)
        cmd = [sys.executable, "-B", "-c", CHILD, db, sync, str(ac), mode, str(n), str(pay)]
        proc = subprocess.Popen(cmd, cwd=cell, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True, bufsize=1)
        seen = []
        killed = False
        if kill[0] == "ack":
            for line in proc.stdout:
                seen.append(line.strip())
                if line.strip() == f"ACK {kill[1]}":
                    if kill[2]:
                        time.sleep(kill[2] / 1000)
                    proc.kill()
                    killed = True
                    break
        elif kill[0] == "stage":
            for line in proc.stdout:
                seen.append(line.strip())
                if line.strip() == kill[1]:
                    if kill[2]:
                        time.sleep(kill[2] / 1000)
                    proc.kill()
                    killed = True
                    break
        rc = proc.wait(timeout=120)
        rest = proc.stdout.read()
        if rest:
            seen.extend([x.strip() for x in rest.splitlines()])
        err = proc.stderr.read()

        acks = read_acks(ack_path) if os.path.exists(ack_path) else []
        snap = os.path.join(cell, "postkill")
        if os.path.exists(snap):
            shutil.rmtree(snap)
        os.makedirs(snap)
        for suffix in ("", "-wal", "-shm"):
            if os.path.exists(db + suffix):
                shutil.copy2(db + suffix, os.path.join(snap, "r.db" + suffix))
        files = {}
        for suffix in ("", "-wal", "-shm"):
            path = db + suffix
            files[("db" if suffix == "" else suffix[1:])] = (
                os.path.getsize(path) if os.path.exists(path) else None)
        # Verify a copy: opening the snapshot in place would checkpoint it and delete its WAL.
        verify = os.path.join(cell, "verify")
        if os.path.exists(verify):
            shutil.rmtree(verify)
        os.makedirs(verify)
        for suffix in ("", "-wal", "-shm"):
            if os.path.exists(os.path.join(snap, "r.db" + suffix)):
                shutil.copy2(os.path.join(snap, "r.db" + suffix),
                             os.path.join(verify, "r.db" + suffix))
        chk = check(os.path.join(verify, "r.db"), None, pay)
        shutil.rmtree(verify, ignore_errors=True)
        missing = sorted(set(acks) - set(chk["ids"]))
        extra = sorted(set(chk["ids"]) - set(acks))
        # Completeness: every acknowledged transaction is exactly one row, id == seq.
        expected_ids = set(range(len(acks)))
        missing_ids = sorted(expected_ids - set(chk["ids"]))
        unexpected_ids = sorted(set(chk["ids"]) - expected_ids)
        res = {
            "case": name,
            "config": {"sync": sync, "autocheckpoint": ac, "mode": mode, "txn": n,
                       "rows_per_txn": 1, "payload": pay, "kill": kill[0]},
            "killed": killed, "returncode": rc,
            "reached": [s for s in seen if s.startswith("STAGE")],
            "acks": len(acks), "rows": chk["rows"],
            "missing_acked": missing, "extra_unacked": extra,
            "missing_ids": missing_ids, "unexpected_ids": unexpected_ids[:20],
            "integrity": chk["integrity"], "payload_ok": chk["payload_ok"],
            "files": files,
            "checkpoint_result": [s for s in seen if "checkpoint_result" in s],
            "stderr": err.strip()[:500],
            "verdict": "PASS" if not missing and not missing_ids and not unexpected_ids
                       and chk["integrity"] == ["ok"] and chk["payload_ok"] else "FAIL",
        }
        results.append(res)
        print(json.dumps({k: res[k] for k in ("case", "acks", "rows", "missing_acked",
                                             "missing_ids", "extra_unacked", "integrity",
                                             "verdict")}),
              flush=True)
    with open(os.path.join(out, "results.json"), "w", encoding="utf-8") as f:
        json.dump(results, f, indent=1, sort_keys=True)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
