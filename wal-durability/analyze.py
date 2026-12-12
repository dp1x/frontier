#!/usr/bin/env python3
"""Summarise a WAL durability run: per-cell matrix, model results, WAL scan.

    python analyze.py <run-dir>

Reads <run-dir>/results.jsonl and the per-cell files, writes matrix.tsv,
models.tsv, wal_scan.jsonl and summary.json into <run-dir>.
"""

import json
import os
import sys

FRAME_HDR = 24


def wal_checksum(data, word_order, s0=0, s1=0):
    """SQLite file format 4.2: s0 += x(i) + s1; s1 += x(i+1) + s0."""
    n = len(data) - (len(data) % 8)
    for i in range(0, n, 8):
        x0 = int.from_bytes(data[i:i + 4], word_order)
        x1 = int.from_bytes(data[i + 4:i + 8], word_order)
        s0 = (s0 + x0 + s1) & 0xFFFFFFFF
        s1 = (s1 + x1 + s0) & 0xFFFFFFFF
    return s0, s1


def scan_wal(path):
    out = {"path": path}
    if not os.path.exists(path):
        out["exists"] = False
        return out
    size = os.path.getsize(path)
    out.update(exists=True, bytes=size)
    if size == 0:
        out.update(header_ok=None, reason="empty wal (checkpointed)", frames_total=0,
                   frames_valid=0, trailing_bytes=0)
        return out
    with open(path, "rb") as f:
        header = f.read(32)
        if len(header) < 32:
            out.update(header_ok=False, reason="short header")
            return out
        magic = header[:4]
        page_size = int.from_bytes(header[8:12], "big")
        if page_size == 1:
            page_size = 65536
        salt = header[16:24]
        # fileformat2.html 4.2: 0x377f0683 -> big-endian words, 0x377f0682 -> little-endian
        word_order = "big" if magic == b"\x37\x7f\x06\x83" else "little"
        s0, s1 = wal_checksum(header[:24], word_order)
        stored = (int.from_bytes(header[24:28], "big"), int.from_bytes(header[28:32], "big"))
        out.update(magic=magic.hex(), page_size=page_size, word_order=word_order,
                   header_checksum_ok=(s0, s1) == stored,
                   checkpoint_seq=int.from_bytes(header[12:16], "big"),
                   salt=salt.hex())
        frame_size = FRAME_HDR + page_size
        frames = (size - 32) // frame_size
        out["trailing_bytes"] = (size - 32) % frame_size
        out["frames_total"] = frames
        good = 0
        last_commit = None
        reason = None
        for k in range(frames):
            f.seek(32 + k * frame_size)
            fh = f.read(FRAME_HDR)
            page = f.read(page_size)
            if len(fh) < FRAME_HDR or len(page) < page_size:
                reason = "short frame"
                break
            if fh[8:16] != salt:
                reason = f"salt mismatch at frame {k}"
                break
            s0, s1 = wal_checksum(fh[:8] + page, word_order, s0, s1)
            ck = (int.from_bytes(fh[16:20], "big"), int.from_bytes(fh[20:24], "big"))
            if (s0, s1) != ck:
                reason = f"checksum mismatch at frame {k}"
                break
            good += 1
            dbsize = int.from_bytes(fh[4:8], "big")
            if dbsize:
                last_commit = {"frame": k, "pgno": int.from_bytes(fh[0:4], "big"),
                               "db_pages": dbsize}
        out.update(frames_valid=good, first_invalid=reason, last_commit=last_commit)
    return out


def load_results(run_dir):
    path = os.path.join(run_dir, "results.jsonl")
    with open(path, encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def main(run_dir):
    results = load_results(run_dir)
    rows = []
    models = []
    scans = []
    for r in results:
        cfg = r["config"]
        obs = r["observed"]
        files = r.get("postkill_files", {})
        wal = scan_wal(os.path.join(run_dir, r["cell"], "t.db-wal"))
        wal["cell"] = r["cell"]
        scans.append(wal)
        kill = r["kill"]
        rows.append({
            "cell": r["cell"],
            "sync": cfg["sync"],
            "wal_autocheckpoint": cfg["wal_autocheckpoint"],
            "mode": cfg["mode"],
            "txn": cfg["txn"],
            "txn_rows": cfg["txn_rows"],
            "kill_kind": kill["kind"],
            "kill_arg": kill["arg"],
            "kill_delay_ms": (r.get("timing") or {}).get("configured_delay_ms", kill["delay_ms"]),
            "measured_kill_ms": (r.get("timing") or {}).get("measured_trigger_to_kill_ms"),
            "insert_span_ms": (r.get("timing") or {}).get("insert_span_ms"),
            "commit_ns": (r.get("timing") or {}).get("commit_ns"),
            "returncode": kill.get("returncode"),
            "stages": "|".join(r["stages"]),
            "checkpoint_completed": any(s == "checkpoint_end" for s in r["stages"]),
            "acks": r["acks"],
            "rows": obs["row_count"],
            "missing_acked": len(r["missing_acked"]),
            "extra_unacked": len(r["extra_unacked"]),
            "expected_rows": obs["completeness"]["expected_rows"],
            "missing_ids": obs["completeness"]["missing_ids"],
            "short_seqs": obs["completeness"]["short_seq_count"],
            "unexpected_rows": obs["completeness"]["unexpected_rows"],
            "allowed_extra_ok": obs["completeness"]["allowed_extra_ok"],
            "integrity": ";".join(obs["integrity_check"]),
            "cold_integrity": ";".join(
                (r.get("observed_cold_open") or {}).get("integrity_check", [])),
            "cold_missing_ids": ((r.get("observed_cold_open") or {}).get("completeness")
                                 or {}).get("missing_ids"),
            "bad_payload": obs["bad_payload_rows"],
            "db_bytes_kill": (files.get("db") or {}).get("bytes"),
            "wal_bytes_kill": (files.get("wal") or {}).get("bytes"),
            "wal_frames_valid": wal.get("frames_valid"),
            "wal_trailing_bytes": wal.get("trailing_bytes"),
            "wal_last_commit_frame": (wal.get("last_commit") or {}).get("frame"),
            "wal_scan_error": wal.get("first_invalid"),
            "unacked_rows_present": (r.get("unacked_txn") or {}).get("rows_present"),
            "unacked_partial": (r.get("unacked_txn") or {}).get("partial"),
            "verdict": r["verdict"],
        })
        for name, m in (r.get("models") or {}).items():
            comp = m.get("completeness") or {}
            models.append({
                "cell": r["cell"], "model": name,
                "wal_from": m["truncate"].get("from"), "wal_to": m["truncate"].get("to"),
                "rows": m["row_count"], "missing_acked": len(m["missing_acked"]),
                "missing_ids": comp.get("missing_ids"),
                "short_seqs": comp.get("short_seq_count"),
                "integrity": ";".join(m["integrity_check"]),
            })

    def write_tsv(path, data):
        if not data:
            open(path, "w", encoding="utf-8").close()
            return
        cols = list(data[0].keys())
        with open(path, "w", encoding="utf-8") as f:
            f.write("\t".join(cols) + "\n")
            for d in data:
                f.write("\t".join("" if d[c] is None else str(d[c]) for c in cols) + "\n")

    write_tsv(os.path.join(run_dir, "matrix.tsv"), rows)
    write_tsv(os.path.join(run_dir, "models.tsv"), models)
    with open(os.path.join(run_dir, "wal_scan.jsonl"), "w", encoding="utf-8") as f:
        for s in scans:
            f.write(json.dumps(s, sort_keys=True) + "\n")
    summary = {
        "cells": len(rows),
        "verdict_pass": sum(1 for x in rows if x["verdict"] == "PASS"),
        "missing_acked_total": sum(x["missing_acked"] for x in rows),
        "missing_ids_total": sum(x["missing_ids"] or 0 for x in rows),
        "short_seq_total": sum(x["short_seqs"] or 0 for x in rows),
        "extra_unacked_total": sum(x["extra_unacked"] for x in rows),
        "integrity_not_ok": [x["cell"] for x in rows if x["integrity"] != "ok"],
        "cold_integrity_not_ok": [x["cell"] for x in rows if x["cold_integrity"] != "ok"],
        "partial_unacked_txn": [x["cell"] for x in rows if x["unacked_partial"]],
        "wal_scan_errors": [x["cell"] for x in scans if x.get("first_invalid")],
        "model_cells": len({m["cell"] for m in models}),
    }
    with open(os.path.join(run_dir, "summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=1, sort_keys=True)
    print(json.dumps(summary, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
