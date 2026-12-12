#!/usr/bin/env python3
"""Child writer for SQLite WAL acknowledged-commit durability experiments.

Line protocol on stdout (flushed per line, used only for orchestration):
    STAGE <name>     stage boundary reached
    ACK <seq>        transaction <seq> committed and its ack record fsynced
    DONE <code>      writer finished on its own (it was not killed)

Durable records (unbuffered writes + fsync, append-only JSONL):
    --stage-log   stage boundaries with file sizes at that instant
    --ack-log     one record per acknowledged transaction

An "acknowledged" commit means COMMIT returned and the ack record was fsynced
to a different file before the ACK line was printed. The ack log therefore
survives the kill of this process and is the record of what the caller was told.
"""

import argparse
import json
import os
import sqlite3
import sys
import time

BLOCK = 1000
RACE_SEQ = 900000001


def _sizes(db_path):
    out = {}
    for key, suffix in (("db_bytes", ""), ("wal_bytes", "-wal"), ("shm_bytes", "-shm")):
        try:
            out[key] = os.path.getsize(db_path + suffix)
        except FileNotFoundError:
            out[key] = None
    return out


class Log:
    def __init__(self, stage_path, ack_path):
        self.stage = open(stage_path, "ab", buffering=0)
        self.ack = open(ack_path, "ab", buffering=0)

    def _write(self, handle, obj):
        handle.write((json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode())
        os.fsync(handle.fileno())

    def emit(self, kind, **kw):
        rec = {"kind": kind, "t_ns": time.time_ns()}
        rec.update(kw)
        self._write(self.stage, rec)

    def ack_commit(self, seq, rows, commit_ns, **kw):
        rec = {"kind": "ack", "seq": seq, "rows": rows, "commit_ns": commit_ns,
               "t_ns": time.time_ns()}
        rec.update(kw)
        self._write(self.ack, rec)


def payload_for(run_id, seq, size):
    prefix = f"{run_id}|{seq}|".encode()
    if size < len(prefix) + 1:
        raise SystemExit("payload_bytes too small for prefix")
    return prefix + b"." * (size - len(prefix))


def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument("--db", required=True)
    p.add_argument("--sync", required=True, choices=["FULL", "NORMAL", "OFF", "EXTRA"])
    p.add_argument("--autocheckpoint", type=int, required=True)
    p.add_argument("--mode", required=True,
                   choices=["post_commit", "mid_txn", "checkpoint", "checkpoint_mid",
                            "commit_race", "stream", "clean"])
    p.add_argument("--txn", type=int, default=200, help="acknowledged transactions")
    p.add_argument("--txn-rows", type=int, default=1, help="rows per transaction")
    p.add_argument("--payload-bytes", type=int, default=512)
    p.add_argument("--race-rows", type=int, default=2000, help="rows in the commit_race txn")
    p.add_argument("--race-payload", type=int, default=4096)
    p.add_argument("--run-id", required=True)
    p.add_argument("--stage-log", required=True)
    p.add_argument("--ack-log", required=True)
    p.add_argument("--hold-ms", type=int, default=4000)
    p.add_argument("--duration-ms", type=int, default=1000)
    p.add_argument("--close", action="store_true", help="close the connection before exiting")
    args = p.parse_args(argv)

    log = Log(args.stage_log, args.ack_log)
    conn = sqlite3.connect(args.db, isolation_level=None, timeout=10.0)
    conn.execute("PRAGMA busy_timeout=10000")
    mode = conn.execute("PRAGMA journal_mode=WAL").fetchone()[0]
    conn.execute(f"PRAGMA synchronous={args.sync}")
    conn.execute(f"PRAGMA wal_autocheckpoint={args.autocheckpoint}")
    conn.execute("CREATE TABLE IF NOT EXISTS t (id INTEGER PRIMARY KEY, seq INTEGER NOT NULL,"
                 " payload BLOB NOT NULL)")
    conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    actual = {
        "journal_mode": mode,
        "synchronous": conn.execute("PRAGMA synchronous").fetchone()[0],
        "wal_autocheckpoint": conn.execute("PRAGMA wal_autocheckpoint").fetchone()[0],
        "page_size": conn.execute("PRAGMA page_size").fetchone()[0],
        "journal_size_limit": conn.execute("PRAGMA journal_size_limit").fetchone()[0],
    }
    log.emit("baseline", **actual, **_sizes(args.db))
    print("STAGE ready", flush=True)

    seq = 0

    def one_txn(seq_value):
        ids = range(seq_value * BLOCK, seq_value * BLOCK + args.txn_rows)
        rows = [(i, seq_value, payload_for(args.run_id, seq_value, args.payload_bytes))
                for i in ids]
        t0 = time.perf_counter_ns()
        conn.execute("BEGIN IMMEDIATE")
        conn.executemany("INSERT INTO t (id, seq, payload) VALUES (?, ?, ?)", rows)
        conn.execute("COMMIT")
        dt = time.perf_counter_ns() - t0
        log.ack_commit(seq_value, len(rows), dt, **_sizes(args.db))
        print(f"ACK {seq_value}", flush=True)

    if args.mode in ("post_commit", "mid_txn", "checkpoint", "checkpoint_mid", "commit_race",
                     "clean"):
        half = args.txn // 2
        for seq in range(half if args.mode == "checkpoint_mid" else args.txn):
            one_txn(seq)
        if args.mode == "checkpoint_mid":
            print("STAGE checkpoint_start", flush=True)
            log.emit("checkpoint_start", **_sizes(args.db))
            t0 = time.perf_counter_ns()
            result = conn.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()
            log.emit("checkpoint_end", checkpoint_ns=time.perf_counter_ns() - t0,
                     result=list(result), **_sizes(args.db))
            print("STAGE checkpoint_end", flush=True)
            for seq in range(half, args.txn):
                one_txn(seq)
        if args.mode == "clean":
            log.emit("closing", **_sizes(args.db))
            print("STAGE closing", flush=True)
            if args.close:
                conn.close()
                log.emit("closed", **_sizes(args.db))
                print("STAGE closed", flush=True)
            print("DONE 0", flush=True)
            return 0
        if args.mode == "checkpoint":
            print("STAGE checkpoint_start", flush=True)
            log.emit("checkpoint_start", **_sizes(args.db))
            t0 = time.perf_counter_ns()
            result = conn.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()
            dt = time.perf_counter_ns() - t0
            log.emit("checkpoint_end", checkpoint_ns=dt, result=list(result),
                     **_sizes(args.db))
            print("STAGE checkpoint_end", flush=True)
            print("DONE 0", flush=True)
            return 0
        if args.mode == "mid_txn":
            log.emit("txn_open_begin", **_sizes(args.db))
            conn.execute("BEGIN IMMEDIATE")
            rows = [(RACE_SEQ * BLOCK + i, RACE_SEQ,
                     payload_for(args.run_id, RACE_SEQ, args.payload_bytes))
                    for i in range(args.txn_rows)]
            conn.executemany("INSERT INTO t (id, seq, payload) VALUES (?, ?, ?)", rows)
            log.emit("txn_open", rows=len(rows), **_sizes(args.db))
            print("STAGE txn_open", flush=True)
            time.sleep(args.hold_ms / 1000.0)
            conn.execute("COMMIT")
            log.emit("txn_committed", **_sizes(args.db))
            print("DONE 0", flush=True)
            return 0
        if args.mode == "commit_race":
            # The pre-commit marker is emitted immediately before COMMIT, after the rows are
            # inserted, so its timestamp is the one the kill delay is measured against. The
            # earlier race_begin record bounds the row-build/insert phase.
            log.emit("race_begin", **_sizes(args.db))
            conn.execute("BEGIN IMMEDIATE")
            rows = [(RACE_SEQ * BLOCK + i, RACE_SEQ,
                     payload_for(args.run_id, RACE_SEQ, args.race_payload))
                    for i in range(args.race_rows)]
            conn.executemany("INSERT INTO t (id, seq, payload) VALUES (?, ?, ?)", rows)
            log.emit("race_ready_to_commit", rows=len(rows), **_sizes(args.db))
            print("STAGE pre_commit", flush=True)
            t0 = time.perf_counter_ns()
            conn.execute("COMMIT")
            dt = time.perf_counter_ns() - t0
            log.emit("race_committed", commit_ns=dt, **_sizes(args.db))
            print("STAGE committed", flush=True)
            log.ack_commit(RACE_SEQ, len(rows), dt, **_sizes(args.db))
            print(f"ACK {RACE_SEQ}", flush=True)
            log.emit("idle", **_sizes(args.db))
            print("STAGE idle", flush=True)
            time.sleep(args.hold_ms / 1000.0)
            print("DONE 0", flush=True)
            return 0
        # post_commit: stay alive with no database activity so the kill point is
        # unambiguously after the last acknowledged commit.
        log.emit("idle", **_sizes(args.db))
        print("STAGE idle", flush=True)
        time.sleep(args.hold_ms / 1000.0)
        print("DONE 0", flush=True)
        return 0

    if args.mode == "stream":
        deadline = time.monotonic() + args.duration_ms / 1000.0
        while time.monotonic() < deadline:
            one_txn(seq)
            seq += 1
        log.emit("stream_end", txn=seq, **_sizes(args.db))
        print("DONE 0", flush=True)
        return 0

    raise SystemExit("unreachable")


if __name__ == "__main__":
    sys.exit(main())
