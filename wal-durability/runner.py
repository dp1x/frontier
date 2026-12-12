#!/usr/bin/env python3
"""Orchestrator for SQLite WAL acknowledged-commit durability experiments.

For each cell: start writer.py as a child, kill it at a controlled point with
TerminateProcess, snapshot the database files immediately, then reopen a copy and
compare the rows that survive against the acknowledgements the writer had
fsynced before it died.

Process termination only. Nothing here removes power or injects I/O errors, so
no result here is evidence about fsync/xSync behaviour; see the report.
"""

import argparse
import hashlib
import json
import os
import queue
import shutil
import sqlite3
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
WRITER = os.path.join(HERE, "writer.py")
FRAME = 4096 + 24
WAL_HEADER = 32
RACE_SEQ = 900000001
RACE_ROWS = 2000
RACE_PAYLOAD = 4096


# ---------------------------------------------------------------- child control
class Child:
    def __init__(self, cmd, cwd, env):
        self.proc = subprocess.Popen(
            cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, bufsize=1)
        self.lines = []
        self.q = queue.Queue()
        self.t = threading.Thread(target=self._pump, daemon=True)
        self.t.start()

    def _pump(self):
        for line in self.proc.stdout:
            line = line.rstrip("\n")
            self.lines.append(line)
            self.q.put(line)
        self.q.put(None)

    def wait_for(self, prefix, timeout):
        deadline = time.monotonic() + timeout
        while True:
            left = deadline - time.monotonic()
            if left <= 0:
                return None
            try:
                line = self.q.get(timeout=left)
            except queue.Empty:
                return None
            if line is None:
                return None
            if line.startswith(prefix):
                return line

    def wait_for_ack(self, seq, timeout):
        return self.wait_for(f"ACK {seq}", timeout)

    def kill(self):
        self.proc.kill()
        try:
            return self.proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            return None

    def finish(self, timeout=60):
        try:
            return self.proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            return None

    def stderr_text(self):
        try:
            return self.proc.stderr.read()
        except Exception:
            return ""


# ------------------------------------------------------------------- file tools
def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def file_info(path):
    if not os.path.exists(path):
        return {"exists": False}
    return {"exists": True, "bytes": os.path.getsize(path), "sha256": sha256(path)}


def snapshot(src_db, dst_dir):
    os.makedirs(dst_dir, exist_ok=True)
    info = {}
    for suffix, key in (("", "db"), ("-wal", "wal"), ("-shm", "shm")):
        src = src_db + suffix
        if os.path.exists(src):
            dst = os.path.join(dst_dir, os.path.basename(src))
            shutil.copy2(src, dst)
            info[key] = file_info(dst)
        else:
            info[key] = {"exists": False}
    return info


def copy_db(src_db, dst_dir):
    os.makedirs(dst_dir, exist_ok=True)
    base = os.path.basename(src_db)
    for suffix in ("", "-wal", "-shm"):
        src = src_db + suffix
        if os.path.exists(src):
            shutil.copy2(src, os.path.join(dst_dir, base + suffix))
    return os.path.join(dst_dir, base)


# ------------------------------------------------------------------ verification
def inspect_db(db_path, run_id, payload_sizes, block, expected=None, allowed_extra=None):
    """Verify integrity, payload bytes, and per-transaction primary-key completeness.

    payload_sizes maps seq -> expected payload length; 'default' is the fallback.
    expected maps an acknowledged seq -> its row count, so every expected primary key
    (seq*block .. seq*block+n-1) must be present. allowed_extra maps the seq of an
    in-flight transaction -> its full row count; it must be absent or complete.
    A present seq with a short row count is a partial loss and is reported, not ignored.
    """
    expected = expected or {}
    allowed_extra = allowed_extra or {}
    conn = sqlite3.connect(db_path, isolation_level=None)
    out = {}
    default_size = payload_sizes["default"]
    try:
        out["journal_mode_after_open"] = conn.execute("PRAGMA journal_mode").fetchone()[0]
        out["integrity_check"] = [r[0] for r in conn.execute("PRAGMA integrity_check")]
        out["foreign_key_check_rows"] = len(conn.execute("PRAGMA foreign_key_check").fetchall())
        try:
            rows = conn.execute("SELECT id, seq, payload FROM t ORDER BY id").fetchall()
        except sqlite3.DatabaseError as exc:
            out["row_read_error"] = f"{type(exc).__name__}: {exc}"
            rows = []
        out["row_count"] = len(rows)
        out["seqs"] = sorted({r[1] for r in rows})
        bad_payload = 0
        counts = {}
        present_expected = 0
        unexpected = []
        for rid, seq, payload in rows:
            size = payload_sizes.get(seq, default_size)
            prefix = f"{run_id}|{seq}|".encode()
            if len(payload) != size or not payload.startswith(prefix) \
                    or payload[len(prefix):] != b"." * (size - len(prefix)):
                bad_payload += 1
            counts[seq] = counts.get(seq, 0) + 1
            low = seq * block
            if seq in expected:
                if low <= rid < low + expected[seq]:
                    present_expected += 1
                else:
                    unexpected.append(rid)
            elif low <= rid < low + allowed_extra.get(seq, 0):
                continue
            else:
                unexpected.append(rid)
        expected_total = sum(expected.values())
        short = sorted(s for s, n in expected.items() if counts.get(s, 0) != n)
        extra_counts = {str(s): counts.get(s, 0) for s in allowed_extra}
        extra_ok = all(c in (0, allowed_extra[int(s)]) for s, c in extra_counts.items())
        out["completeness"] = {
            "expected_rows": expected_total,
            "present_expected_rows": present_expected,
            "missing_ids": expected_total - present_expected,
            "short_seq_count": len(short),
            "short_seq_sample": short[:20],
            "unexpected_rows": len(unexpected),
            "unexpected_sample": unexpected[:20],
            "allowed_extra_counts": extra_counts,
            "allowed_extra_ok": extra_ok,
        }
        out["bad_payload_rows"] = bad_payload
        out["id_min"] = rows[0][0] if rows else None
        out["id_max"] = rows[-1][0] if rows else None
        special = {}
        for _rid, seq, _payload in rows:
            if seq >= 900000000:
                special[seq] = special.get(seq, 0) + 1
        out["unacked_seq_row_counts"] = special
    finally:
        conn.close()
    return out


def wal_state(path):
    if not os.path.exists(path):
        return {"exists": False}
    size = os.path.getsize(path)
    info = {"exists": True, "bytes": size}
    with open(path, "rb") as f:
        head = f.read(WAL_HEADER)
    if size >= WAL_HEADER:
        info["magic"] = head[:4].hex()
        info["page_size"] = int.from_bytes(head[8:12], "big")
        info["checkpoint_seq"] = int.from_bytes(head[12:16], "big")
        info["salt1"] = head[16:20].hex()
        info["salt2"] = head[20:24].hex()
        body = size - WAL_HEADER
        info["frames"] = body // FRAME
        info["frame_aligned"] = (body % FRAME == 0)
    return info


# ------------------------------------------------------------------------ models
def truncate_wal(db_copy, nbytes):
    wal = db_copy + "-wal"
    if not os.path.exists(wal):
        return {"truncated": False, "reason": "no wal file"}
    cur = os.path.getsize(wal)
    if nbytes > cur:
        return {"truncated": False, "reason": f"requested {nbytes} > current {cur}"}
    with open(wal, "r+b") as f:
        f.truncate(nbytes)
    return {"truncated": True, "from": cur, "to": nbytes}


def model_eval(postkill_db, workdir, name, truncate_to, run_id, payload_sizes, block,
               expected, allowed_extra):
    dst = os.path.join(workdir, f"model_{name}")
    if os.path.exists(dst):
        shutil.rmtree(dst)
    db = copy_db(postkill_db, dst)
    act = truncate_wal(db, truncate_to)
    res = inspect_db(db, run_id, payload_sizes, block, expected, allowed_extra)
    res["truncate"] = act
    shutil.rmtree(dst, ignore_errors=True)
    return res


# ------------------------------------------------------------------------- cells
def mk(name, sync, ac, mode, txn=200, txn_rows=1, payload=512, kill=None):
    return (name, sync, ac, mode, txn, txn_rows, payload, kill)


IDLE_KILL = ("stage", "STAGE idle", 0)
CKPT_KILL = ("stage", "STAGE checkpoint_start", 2)
CLEAN = ("done", None, 0)

CELLS = [
    # sync x autocheckpoint, killed after the last acknowledged commit, process idle
    mk("C1-full-ac1000-postkill", "FULL", 1000, "post_commit", kill=IDLE_KILL),
    mk("C2-normal-ac1000-postkill", "NORMAL", 1000, "post_commit", kill=IDLE_KILL),
    mk("C3-off-ac1000-postkill", "OFF", 1000, "post_commit", kill=IDLE_KILL),
    mk("C4-full-ac0-postkill", "FULL", 0, "post_commit", kill=IDLE_KILL),
    mk("C5-normal-ac0-postkill", "NORMAL", 0, "post_commit", kill=IDLE_KILL),
    mk("C6-off-ac0-postkill", "OFF", 0, "post_commit", kill=IDLE_KILL),
    # killed on the last ACK line instead of the idle marker
    mk("C7-full-ac1000-immediate", "FULL", 1000, "post_commit", kill=("ack", 199, 0)),
    mk("C8-normal-ac1000-immediate", "NORMAL", 1000, "post_commit", kill=("ack", 199, 0)),
    # killed 2 ms into an explicit TRUNCATE checkpoint of a 13 MB WAL
    mk("C9-full-ac0-checkpoint-kill", "FULL", 0, "checkpoint", 400, 5, 4096, CKPT_KILL),
    mk("C10-normal-ac0-checkpoint-kill", "NORMAL", 0, "checkpoint", 400, 5, 4096, CKPT_KILL),
    mk("C11-full-ac0-checkpoint-clean", "FULL", 0, "checkpoint", 400, 5, 4096, CLEAN),
    # clean shutdown, no failure
    mk("C12-full-ac1000-clean", "FULL", 1000, "clean", kill=CLEAN),
    # killed with a 500-row transaction open and uncommitted
    mk("C13-full-ac1000-midtxn-kill", "FULL", 1000, "mid_txn", 200, 500, 512,
       ("stage", "STAGE txn_open", 0)),
    mk("C14-normal-ac0-midtxn-kill", "NORMAL", 0, "mid_txn", 200, 500, 512,
       ("stage", "STAGE txn_open", 0)),
    # killed 250 ms into a commit stream that autocheckpoints every ~5 commits
    mk("C15-full-ac20-stream-kill", "FULL", 20, "stream", 0, 2, 8192, ("delay", 250, 0)),
    mk("C16-normal-ac20-stream-kill", "NORMAL", 20, "stream", 0, 2, 8192, ("delay", 250, 0)),
    mk("C17-off-ac20-stream-kill", "OFF", 20, "stream", 0, 2, 8192, ("delay", 250, 0)),
    # checkpoint completes mid-stream, then 100 more commits, then idle kill
    mk("C18-full-ac0-cpmid-kill", "FULL", 0, "checkpoint_mid", kill=IDLE_KILL),
    mk("C19-normal-ac0-cpmid-kill", "NORMAL", 0, "checkpoint_mid", kill=IDLE_KILL),
    mk("C20-off-ac0-cpmid-kill", "OFF", 0, "checkpoint_mid", kill=IDLE_KILL),
    # killed 0-2 ms after announcing an 8 MB transaction's pre-commit point
    mk("C21-full-ac0-commit-race-2ms", "FULL", 0, "commit_race", 20, 1, 512,
       ("stage", "STAGE pre_commit", 2)),
    mk("C22-normal-ac0-commit-race-2ms", "NORMAL", 0, "commit_race", 20, 1, 512,
       ("stage", "STAGE pre_commit", 2)),
    mk("C23-off-ac0-commit-race-2ms", "OFF", 0, "commit_race", 20, 1, 512,
       ("stage", "STAGE pre_commit", 2)),
    mk("C24-full-ac0-commit-race-now", "FULL", 0, "commit_race", 20, 1, 512,
       ("stage", "STAGE pre_commit", 0)),
    mk("C25-full-ac0-commit-race-10ms", "FULL", 0, "commit_race", 20, 1, 512,
       ("stage", "STAGE pre_commit", 10)),
    # same transaction, long delay: completes, so it measures the COMMIT duration
    mk("C26-full-ac0-commit-race-nokill", "FULL", 0, "commit_race", 20, 1, 512,
       ("stage", "STAGE pre_commit", 400)),
]

MODEL_CELLS = {"C4-full-ac0-postkill", "C5-normal-ac0-postkill", "C6-off-ac0-postkill",
               "C18-full-ac0-cpmid-kill", "C19-normal-ac0-cpmid-kill",
               "C20-off-ac0-cpmid-kill"}

# Post-kill snapshots kept regardless of size so the evidence survives pruning.
RETAIN_CELLS = {"C1-full-ac1000-postkill", "C9-full-ac0-checkpoint-kill",
                "C18-full-ac0-cpmid-kill", "C24-full-ac0-commit-race-now",
                "C25-full-ac0-commit-race-10ms"}


def read_jsonl(path):
    recs = []
    if not os.path.exists(path):
        return recs
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                recs.append(json.loads(line))
            except json.JSONDecodeError:
                recs.append({"kind": "partial_line", "raw": line[:200]})
    return recs


STAGE_KIND = {"STAGE idle": "idle", "STAGE checkpoint_start": "checkpoint_start",
              "STAGE txn_open": "txn_open", "STAGE pre_commit": "race_ready_to_commit",
              "STAGE ready": "baseline"}


def trigger_record(stage_recs, ack_recs, kill_kind, kill_arg):
    """The durable record written immediately before the trigger line the parent waits for."""
    if kill_kind == "stage":
        kind = STAGE_KIND.get(kill_arg)
        recs = [r for r in stage_recs if r.get("kind") == kind]
        return (recs[-1] if recs else None), kind
    if kill_kind == "ack":
        recs = [a for a in ack_recs if a.get("seq") == kill_arg]
        return (recs[-1] if recs else None), "ack"
    if kill_kind == "delay":
        recs = [r for r in stage_recs if r.get("kind") == "baseline"]
        return (recs[-1] if recs else None), "baseline"
    return None, None


def run_cell(cell, out_root, run_id):
    name, sync, ac, mode, txn, txn_rows, payload, kill = cell
    cell_dir = os.path.join(out_root, name)
    os.makedirs(cell_dir, exist_ok=True)
    db = os.path.join(cell_dir, "t.db")
    for suffix in ("", "-wal", "-shm"):
        if os.path.exists(db + suffix):
            os.remove(db + suffix)
    stage_log = os.path.join(cell_dir, "stage.jsonl")
    ack_log = os.path.join(cell_dir, "ack.jsonl")
    for p in (stage_log, ack_log):
        if os.path.exists(p):
            os.remove(p)

    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONHASHSEED"] = "0"
    cmd = [sys.executable, "-B", WRITER, "--db", db, "--sync", sync,
           "--autocheckpoint", str(ac), "--mode", mode, "--txn", str(txn),
           "--txn-rows", str(txn_rows), "--payload-bytes", str(payload),
           "--race-rows", str(RACE_ROWS), "--race-payload", str(RACE_PAYLOAD),
           "--run-id", run_id, "--stage-log", stage_log, "--ack-log", ack_log,
           "--hold-ms", "4000", "--duration-ms", "1000"]
    if mode == "clean":
        cmd.append("--close")

    started = time.time()
    child = Child(cmd, cell_dir, env)
    kill_kind, kill_arg, kill_delay = kill
    configured_ms = kill_arg if kill_kind == "delay" else kill_delay
    kill_record = {"requested": kill_kind != "done", "kind": kill_kind,
                   "arg": kill_arg, "delay_ms": kill_delay,
                   "configured_delay_ms": configured_ms}
    if kill_kind == "stage":
        seen = child.wait_for(kill_arg, timeout=120)
        kill_record["trigger_seen"] = seen is not None
        if seen is None:
            kill_record["error"] = "trigger stage not reached"
            rc = child.finish()
        else:
            if kill_delay:
                time.sleep(kill_delay / 1000.0)
            kill_record["killed_at"] = time.time()
            rc = child.kill()
            kill_record["returncode"] = rc
    elif kill_kind == "ack":
        seen = child.wait_for_ack(kill_arg, timeout=120)
        kill_record["trigger_seen"] = seen is not None
        if seen is None:
            kill_record["error"] = "trigger ack not reached"
            rc = child.finish()
        else:
            if kill_delay:
                time.sleep(kill_delay / 1000.0)
            kill_record["killed_at"] = time.time()
            rc = child.kill()
            kill_record["returncode"] = rc
    elif kill_kind == "delay":
        seen = child.wait_for("STAGE ready", timeout=60)
        kill_record["trigger_seen"] = seen is not None
        if seen is None:
            kill_record["error"] = "ready stage not reached"
            rc = child.finish()
        else:
            time.sleep(kill_arg / 1000.0)
            kill_record["killed_at"] = time.time()
            rc = child.kill()
            kill_record["returncode"] = rc
    else:
        rc = child.finish(timeout=300)
        kill_record["returncode"] = rc
    elapsed = time.time() - started
    child.t.join(timeout=5)

    with open(os.path.join(cell_dir, "child_stdout.log"), "w", encoding="utf-8") as f:
        f.write("\n".join(child.lines) + "\n")
    err = child.stderr_text()
    if err:
        with open(os.path.join(cell_dir, "child_stderr.log"), "w", encoding="utf-8") as f:
            f.write(err)

    stage_recs = read_jsonl(stage_log)
    stages = [s["kind"] for s in stage_recs]
    acks = read_jsonl(ack_log)
    acked_seqs = [a["seq"] for a in acks if a.get("kind") == "ack"]
    last_ack = acks[-1] if acks else None
    ckpts = [s for s in stage_recs if s["kind"] == "checkpoint_end"]
    last_ckpt = ckpts[-1] if ckpts else None

    # Snapshot immediately after the kill, before anything reopens the files.
    postkill = os.path.join(cell_dir, "postkill")
    if os.path.exists(postkill):
        shutil.rmtree(postkill)
    snap = snapshot(db, postkill)
    wal_info = wal_state(os.path.join(postkill, os.path.basename(db) + "-wal"))

    verify_dir = os.path.join(cell_dir, "verify")
    if os.path.exists(verify_dir):
        shutil.rmtree(verify_dir)
    vdb = copy_db(os.path.join(postkill, os.path.basename(db)), verify_dir)
    payload_sizes = {"default": payload, RACE_SEQ: RACE_PAYLOAD}
    acked = set(acked_seqs)
    unacked_expected = RACE_ROWS if mode == "commit_race" else txn_rows
    # A committed-but-unacknowledged transaction can only be the next seq after the last ack
    # (stream mode) or the dedicated race seq. Both must be absent or complete.
    expected = {s: (RACE_ROWS if s == RACE_SEQ else txn_rows) for s in acked}
    allowed_extra = {RACE_SEQ: unacked_expected}
    if acked:
        allowed_extra.setdefault(max(acked) + 1, txn_rows)
    observed = inspect_db(vdb, run_id, payload_sizes, 1000, expected, allowed_extra)
    shutil.rmtree(verify_dir, ignore_errors=True)

    # Cold open: database and WAL only, no -shm, so recovery cannot use a copied wal-index.
    cold_dir = os.path.join(cell_dir, "verify_cold")
    if os.path.exists(cold_dir):
        shutil.rmtree(cold_dir)
    os.makedirs(cold_dir)
    base = os.path.basename(db)
    for suffix in ("", "-wal"):
        src = os.path.join(postkill, base + suffix)
        if os.path.exists(src):
            shutil.copy2(src, os.path.join(cold_dir, base + suffix))
    cold = inspect_db(os.path.join(cold_dir, base), run_id, payload_sizes, 1000,
                      expected, allowed_extra)
    shutil.rmtree(cold_dir, ignore_errors=True)

    present = set(observed["seqs"])
    missing = sorted(acked - present)
    extra = sorted(present - acked)
    unacked_rows = observed["unacked_seq_row_counts"].get(RACE_SEQ, 0)
    unacked = {"seq": RACE_SEQ, "rows_present": unacked_rows,
               "allowed_row_counts": [0, unacked_expected],
               "partial": unacked_rows not in (0, unacked_expected)}

    # Measured interval from the child's trigger record to the parent's kill timestamp.
    trigger_rec, trigger_kind = trigger_record(stage_recs, acks, kill_kind, kill_arg)
    measured_ms = None
    if trigger_rec and kill_record.get("killed_at"):
        measured_ms = round((kill_record["killed_at"] - trigger_rec["t_ns"] / 1e9) * 1000.0, 3)
    race_begin = next((s for s in stage_recs if s.get("kind") == "race_begin"), None)
    race_ready = next((s for s in stage_recs if s.get("kind") == "race_ready_to_commit"), None)
    committed = next((s for s in stage_recs if s.get("kind") == "race_committed"), None)
    timing = {
        "configured_delay_ms": configured_ms,
        "trigger_kind": trigger_kind,
        "trigger_t_ns": (trigger_rec or {}).get("t_ns"),
        "measured_trigger_to_kill_ms": measured_ms,
        "insert_span_ms": (round((race_ready["t_ns"] - race_begin["t_ns"]) / 1e6, 3)
                           if race_begin and race_ready else None),
        "race_begin_to_kill_ms": (
            round((kill_record["killed_at"] - race_begin["t_ns"] / 1e9) * 1000.0, 3)
            if race_begin and kill_record.get("killed_at") else None),
        "commit_ns": (committed or {}).get("commit_ns"),
    }
    comp = observed["completeness"]
    cold_comp = cold["completeness"]
    verdict_pass = (not missing and observed["integrity_check"] == ["ok"]
                    and observed["bad_payload_rows"] == 0
                    and comp["missing_ids"] == 0 and comp["short_seq_count"] == 0
                    and comp["unexpected_rows"] == 0 and comp["allowed_extra_ok"]
                    and cold["integrity_check"] == ["ok"] and cold_comp["missing_ids"] == 0)
    result = {
        "cell": name,
        "run_id": run_id,
        "config": {"sync": sync, "wal_autocheckpoint": ac, "mode": mode,
                   "txn": txn, "txn_rows": txn_rows, "payload_bytes": payload,
                   "race_rows": RACE_ROWS, "race_payload": RACE_PAYLOAD},
        "kill": kill_record,
        "timing": timing,
        "elapsed_s": round(elapsed, 3),
        "stages": stages,
        "acks": len(acked_seqs),
        "last_ack": last_ack,
        "checkpoints": [{"t_ns": c["t_ns"], "checkpoint_ns": c.get("checkpoint_ns"),
                         "result": c.get("result"), "wal_bytes": c.get("wal_bytes")}
                        for c in ckpts],
        "postkill_files": snap,
        "wal_at_kill": wal_info,
        "oracle": {"expected_seq_count": len(expected),
                   "expected_rows": sum(expected.values()),
                   "allowed_extra": {str(k): v for k, v in allowed_extra.items()},
                   "rule": "every expected primary key present; extra seq absent or complete"},
        "observed": observed,
        "observed_cold_open": cold,
        "unacked_txn": unacked,
        "missing_acked": missing,
        "extra_unacked": extra,
        "verdict": "PASS" if verdict_pass else "FAIL",
    }

    # Model evaluations: conditional consequences of the documented sync policy.
    models = {}
    if name in MODEL_CELLS:
        base = os.path.join(postkill, os.path.basename(db))
        last_ack_wal = (last_ack or {}).get("wal_bytes")
        last_ckpt_wal = (last_ckpt or {}).get("wal_bytes")
        if last_ckpt_wal is None:
            last_ckpt_wal = 0
        points = {"full_last_ack_boundary": last_ack_wal,
                  "normal_last_checkpoint_boundary": last_ckpt_wal,
                  "off_zero": 0}
        for model_name, trunc_to in points.items():
            if trunc_to is None:
                continue
            m = model_eval(base, cell_dir, model_name, trunc_to, run_id, payload_sizes, 1000,
                           expected, allowed_extra)
            mp = set(m["seqs"])
            m["missing_acked"] = sorted(acked - mp)
            m["extra_unacked"] = sorted(mp - acked)
            m["integrity_ok"] = m["integrity_check"] == ["ok"]
            models[model_name] = m
        result["models"] = models

    # Keep small snapshots; drop large WAL copies but keep the manifest.
    total = sum(v.get("bytes", 0) for v in snap.values() if isinstance(v, dict))
    if total > 4 * 1024 * 1024 and name not in RETAIN_CELLS:
        shutil.rmtree(postkill, ignore_errors=True)
        result["postkill_pruned"] = True

    with open(os.path.join(cell_dir, "result.json"), "w", encoding="utf-8") as f:
        json.dump(result, f, indent=1, sort_keys=True)
    return result


def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument("--out", required=True)
    p.add_argument("--run-id", required=True)
    p.add_argument("--only", default=None, help="comma separated cell names")
    p.add_argument("--cells", default=None, help="path to a JSON cell list")
    args = p.parse_args(argv)
    cells = CELLS
    if args.cells:
        with open(args.cells, encoding="utf-8") as f:
            cells = [tuple(c) for c in json.load(f)]
    if args.only:
        keep = set(args.only.split(","))
        cells = [c for c in cells if c[0] in keep]
    os.makedirs(args.out, exist_ok=True)
    results = []
    for cell in cells:
        r = run_cell(cell, args.out, args.run_id)
        results.append(r)
        print(json.dumps({"cell": r["cell"], "acks": r["acks"],
                          "missing": len(r["missing_acked"]),
                          "extra": len(r["extra_unacked"]),
                          "missing_ids": r["observed"]["completeness"]["missing_ids"],
                          "measured_ms": r["timing"]["measured_trigger_to_kill_ms"],
                          "integrity": r["observed"]["integrity_check"][:1],
                          "verdict": r["verdict"]}), flush=True)
    with open(os.path.join(args.out, "results.jsonl"), "w", encoding="utf-8") as f:
        for r in results:
            f.write(json.dumps(r, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
