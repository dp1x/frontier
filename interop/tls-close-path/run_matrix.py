#!/usr/bin/env python3
"""Runs the TLS 1.3 close-path matrix: cases x receivers x repeats.

Pre-registered expectations live in EXPECT; a cell is PASS only when the
observed API result matches the expectation for every repeat, and BLOCKED when
a harness invariant fails (handshake completed, key schedule agrees with the
client's keylog, transport was half-closed in the FIN cases, byte accounting).
"""

import argparse
import datetime
import hashlib
import json
import platform
import socket
import ssl
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
P0_LEN = 32

CASES = [
    "C1_appdata_then_fin",
    "C2_fin_mid_record",
    "C2b_fin_mid_header",
    "C3_close_notify_then_fin",
    "C4_close_notify_then_appdata",
    "C4b_close_notify_then_truncated",
    "C5_fin_before_server_flight",
    "C6_rst_after_appdata",
]
CLIENTS = ["py-default", "py-strict", "py-bioa", "go"]
FIN_CASES = {
    "C1_appdata_then_fin",
    "C2_fin_mid_record",
    "C2b_fin_mid_header",
    "C3_close_notify_then_fin",
    "C4_close_notify_then_appdata",
    "C4b_close_notify_then_truncated",
}

# Expected application-visible result per (case, client). py-default suppresses
# ragged EOF (CPython ssl.py:1157-1176); py-strict disables the suppression;
# py-bioa uses SSLObject, which has no suppression machinery.
EXPECT = {
    ("C1_appdata_then_fin", "py-default"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C1_appdata_then_fin", "py-strict"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C1_appdata_then_fin", "py-bioa"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C1_appdata_then_fin", "go"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C2_fin_mid_record", "py-default"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C2_fin_mid_record", "py-strict"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C2_fin_mid_record", "py-bioa"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C2_fin_mid_record", "go"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C2b_fin_mid_header", "py-default"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C2b_fin_mid_header", "py-strict"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C2b_fin_mid_header", "py-bioa"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C2b_fin_mid_header", "go"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C3_close_notify_then_fin", "py-default"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C3_close_notify_then_fin", "py-strict"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C3_close_notify_then_fin", "py-bioa"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C3_close_notify_then_fin", "go"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C4_close_notify_then_appdata", "py-default"): {"api": "EOF_CLEAN", "bytes": 0},
    ("C4_close_notify_then_appdata", "py-strict"): {"api": "EOF_CLEAN", "bytes": 0},
    ("C4_close_notify_then_appdata", "py-bioa"): {"api": "EOF_CLEAN", "bytes": 0},
    ("C4_close_notify_then_appdata", "go"): {"api": "EOF_CLEAN", "bytes": 0},
    ("C4b_close_notify_then_truncated", "py-default"): {"api": "EOF_CLEAN", "bytes": 0},
    ("C4b_close_notify_then_truncated", "py-strict"): {"api": "EOF_CLEAN", "bytes": 0},
    ("C4b_close_notify_then_truncated", "py-bioa"): {"api": "EOF_CLEAN", "bytes": 0},
    ("C4b_close_notify_then_truncated", "go"): {"api": "EOF_CLEAN", "bytes": 0},
    ("C5_fin_before_server_flight", "py-default"): {"api": "HANDSHAKE_EOF", "bytes": 0},
    ("C5_fin_before_server_flight", "py-strict"): {"api": "HANDSHAKE_EOF", "bytes": 0},
    ("C5_fin_before_server_flight", "py-bioa"): {"api": "HANDSHAKE_EOF", "bytes": 0},
    ("C5_fin_before_server_flight", "go"): {"api": "HANDSHAKE_EOF", "bytes": 0},
    # C6 is a harness control, not a conformance cell. The SSLSocket paths
    # collapse the reset into their EOF class (OpenSSL reports SSL_ERROR_EOF),
    # so only the raw-socket paths (SSLObject driver, Go) surface ECONNRESET.
    ("C6_rst_after_appdata", "py-default"): {"api": "EOF_CLEAN", "bytes": P0_LEN},
    ("C6_rst_after_appdata", "py-strict"): {"api": "EOF_ERROR", "bytes": P0_LEN},
    ("C6_rst_after_appdata", "py-bioa"): {"api": "RESET", "bytes": P0_LEN},
    ("C6_rst_after_appdata", "go"): {"api": "RESET", "bytes": P0_LEN},
}


def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p


def norm_api(client_res):
    api = client_res.get("api_result")
    if api == "HANDSHAKE_ERROR":
        err = client_res.get("error") or {}
        return "HANDSHAKE_EOF" if err.get("exc_type") == "SSLEOFError" else "HANDSHAKE_OTHER"
    if api and api.startswith("HANDSHAKE_EOF"):
        return "HANDSHAKE_EOF"
    return api


def keylog_check(trace, keylog_path):
    """Compares the server's derived secrets with the client's own keylog.

    If a client and this server agree on all four traffic secrets, the key
    schedule and record layer are a genuine TLS 1.3 peer, so the only variable
    left in a case is the scripted close path.
    """
    if not keylog_path.exists():
        return {"available": False}
    got = {}
    for line in keylog_path.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if len(parts) == 3:
            got[parts[0]] = parts[2].lower()
    srv = trace.get("secrets") or {}
    pairs = {
        "CLIENT_HANDSHAKE_TRAFFIC_SECRET": srv.get("client_hs"),
        "SERVER_HANDSHAKE_TRAFFIC_SECRET": srv.get("server_hs"),
        "CLIENT_TRAFFIC_SECRET_0": srv.get("client_ap"),
        "SERVER_TRAFFIC_SECRET_0": srv.get("server_ap"),
    }
    detail = {k: (got.get(k) == v) for k, v in pairs.items() if v}
    return {"available": True, "match": all(detail.values()) if detail else None,
            "labels": detail, "labels_present": sorted(got)}


def run_once(case, client, python, go_bin, outdir, timeout):
    run_dir = outdir / f"{case}__{client}"
    run_dir.mkdir(parents=True, exist_ok=True)
    trace_path = run_dir / "server.json"
    client_path = run_dir / "client.json"
    port = free_port()

    srv = subprocess.Popen(
        [python, "-B", str(HERE / "synth_server.py"), "--case", case,
         "--port", str(port), "--trace", str(trace_path)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    try:
        line = srv.stdout.readline().strip()
        if not line.startswith("PORT "):
            return {"error": f"server did not start: {line!r}"}
        port = int(line.split()[1])
        if client == "go":
            cmd = [go_bin, "-addr", f"127.0.0.1:{port}", "-out", str(client_path),
                   "-keylog", str(run_dir / "keylog.txt")]
        else:
            cmd = [python, "-B", str(HERE / "client_py.py"), "--port", str(port),
                   "--mode", client.split("-", 1)[1], "--out", str(client_path),
                   "--keylog", str(run_dir / "keylog.txt")]
        cli = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        try:
            srv.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            srv.kill()
            return {"error": "server timeout"}
        if not client_path.exists():
            return {"error": f"client produced no JSON rc={cli.returncode} err={cli.stderr[-400:]}"}
        trace = json.load(open(trace_path))
        cres = json.load(open(client_path))
        return {"trace": trace, "client": cres, "rc": cli.returncode,
                "keylog": keylog_check(trace, run_dir / "keylog.txt"),
                "run_dir": str(run_dir)}
    finally:
        if srv.poll() is None:
            srv.kill()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--repeats", type=int, default=5)
    ap.add_argument("--go-bin", default="")
    ap.add_argument("--cases", default="")
    ap.add_argument("--clients", default="")
    ap.add_argument("--timeout", type=float, default=25.0)
    args = ap.parse_args()

    outdir = Path(args.out)
    outdir.mkdir(parents=True, exist_ok=True)
    python = sys.executable
    go_bin = args.go_bin or str(outdir / "go_client.exe")
    cases = args.cases.split(",") if args.cases else CASES
    clients = args.clients.split(",") if args.clients else CLIENTS

    rows = []
    for case in cases:
        for client in clients:
            for i in range(args.repeats):
                cell = run_once(case, client, python, go_bin, outdir / f"r{i}", args.timeout)
                row = {"case": case, "client": client, "repeat": i}
                if "error" in cell:
                    row.update(harness="FAIL", reason=cell["error"])
                    rows.append(row)
                    print(f"{case:32s} {client:10s} r{i} HARNESS-FAIL {cell['error']}", flush=True)
                    continue
                tr, cr = cell["trace"], cell["client"]
                probe = cr.get("post_eof_probe") or {}
                row.update(
                    harness="OK",
                    closed_by=tr.get("closed_by"),
                    handshake_ok=tr.get("handshake_ok"),
                    client_finished_verified=tr.get("client_finished_verified"),
                    keylog_match=cell["keylog"].get("match"),
                    fin_at=tr.get("fin_at"),
                    truncated_record_sent_len=tr.get("truncated_record_sent_len"),
                    truncated_record_full_len=tr.get("truncated_record_full_len"),
                    post_fin_bytes_received=tr.get("post_fin_bytes_received"),
                    post_fin_decoded=tr.get("post_fin_decoded"),
                    probe_ok=probe.get("ok"),
                    bytes_delivered=cr.get("bytes_delivered"),
                    api_result=cr.get("api_result"),
                    api_norm=norm_api(cr),
                    error=(cr.get("error") or {}).get("exc_str")
                    or (cr.get("error") or {}).get("str"),
                    error_type=(cr.get("error") or {}).get("exc_type")
                    or (cr.get("error") or {}).get("type"),
                    negotiated=cr.get("negotiated"),
                    elapsed_ms=cr.get("elapsed_ms")
                    if "elapsed_ms" in cr
                    else int((cr.get("elapsed_s") or 0) * 1000),
                    server_error=tr.get("error"),
                    run_dir=cell["run_dir"],
                )
                rows.append(row)
                print(
                    f"{case:32s} {client:10s} r{i} {str(row['api_norm']):14s} "
                    f"bytes={row['bytes_delivered']} closed={row['closed_by']} "
                    f"hs={row['handshake_ok']} keylog={row['keylog_match']} "
                    f"probe={row['probe_ok']}/{row['post_fin_bytes_received']} "
                    f"err={row['error_type']}",
                    flush=True,
                )

    cells = {}
    for row in rows:
        key = f"{row['case']}__{row['client']}"
        c = cells.setdefault(key, {"case": row["case"], "client": row["client"], "runs": []})
        c["runs"].append(row)

    for c in cells.values():
        ok_runs = [r for r in c["runs"] if r.get("harness") == "OK"]
        obs = {r.get("api_norm") for r in ok_runs}
        byt = {r.get("bytes_delivered") for r in ok_runs}
        exp = EXPECT.get((c["case"], c["client"]), {})
        harness_fail = any(r.get("harness") != "OK" for r in c["runs"])
        hs_ok = all(r.get("handshake_ok") is True for r in ok_runs) or not ok_runs
        if c["case"] == "C5_fin_before_server_flight":
            hs_ok = all(r.get("handshake_ok") is False for r in ok_runs) or not ok_runs
        keylog_ok = all(
            r.get("keylog_match") is True for r in ok_runs
            if c["case"] != "C5_fin_before_server_flight"
        )
        reset_leak = any(
            r.get("api_norm") == "RESET" for r in ok_runs if c["case"] != "C6_rst_after_appdata"
        )
        half_close_ok = (
            all(
                (r.get("post_fin_bytes_received") or 0) > 0 and r.get("probe_ok") is True
                for r in ok_runs
                if c["case"] in FIN_CASES
            )
            if c["case"] in FIN_CASES
            else True
        )
        # The server cannot read after an abortive close, so the reset control
        # is measured client-side: the post-EOF transport probe must fail on
        # every RST run. (A server-side byte count would be vacuously zero.)
        rst_ok = (
            all(r.get("probe_ok") is False for r in ok_runs)
            if c["case"] == "C6_rst_after_appdata"
            else True
        )

        c["observed_api"] = sorted(x for x in obs if x)
        c["observed_bytes"] = sorted(x for x in byt if x is not None)
        c["expected_api"] = exp.get("api") or exp.get("api_any")
        c["expected_bytes"] = exp.get("bytes")
        c["invariants"] = {
            "harness": not harness_fail,
            "handshake_result_as_required": hs_ok,
            "no_rst_on_fin_cases": not reset_leak,
            "keylog_secrets_match_client": keylog_ok,
            "fin_control_probe_ok": half_close_ok,
            "rst_control_probe_failed": rst_ok,
            "single_api_result_across_repeats": len(obs) == 1,
            "byte_accounting_stable": len(byt) <= 1,
        }
        want = exp.get("api")
        want_any = exp.get("api_any")
        api_ok = (want in obs) if want else bool(want_any and obs and obs <= set(want_any))
        bytes_ok = exp.get("bytes") is None or (
            len(byt) == 1 and next(iter(byt)) == exp["bytes"]
        )
        if (
            harness_fail
            or not hs_ok
            or reset_leak
            or not keylog_ok
            or not half_close_ok
            or not rst_ok
        ):
            c["status"] = "BLOCKED"
        elif not api_ok or not bytes_ok:
            c["status"] = "FAIL"
        elif len(obs) != 1:
            c["status"] = "INCONCLUSIVE"
        else:
            c["status"] = "PASS"

    divergence = []
    for case in sorted({r["case"] for r in rows}):
        res = {
            c["client"]: tuple(c["observed_api"])
            for c in cells.values()
            if c["case"] == case
        }
        if len(set(res.values())) > 1:
            divergence.append({"case": case, "by_client": dict(sorted(res.items()))})

    expect_record = {f"{case}|{client}": exp for (case, client), exp in EXPECT.items()}
    json.dump(
        {
            "generated_at": datetime.datetime.now(datetime.UTC).isoformat(),
            "environment": {
                "python": sys.version.split()[0],
                "openssl": ssl.OPENSSL_VERSION,
                "platform": platform.platform(),
                "machine": platform.machine(),
            },
            "expect": expect_record,
            "expect_sha256": hashlib.sha256(
                json.dumps(expect_record, sort_keys=True).encode()
            ).hexdigest(),
            "rows": rows,
            "cells": cells,
            "divergence": divergence,
        },
        open(outdir / "matrix.json", "w"),
        indent=1,
    )
    with open(outdir / "matrix.tsv", "w", encoding="utf-8") as fh:
        fh.write(
            "case\tclient\trepeat\tapi\tbytes\tclosed_by\thandshake\tclient_finished\t"
            "keylog_match\ttruncated_sent\ttruncated_full\t"
            "post_fin_bytes_received\tprobe_ok\tclient_tail\terror_type\terror\n"
        )
        for r in rows:
            tail = ";".join(
                str(e.get("alert") or e.get("inner_type") or e.get("outer_type"))
                for e in (r.get("post_fin_decoded") or [])
            )
            fh.write(
                f"{r['case']}\t{r['client']}\t{r['repeat']}\t{r.get('api_norm')}\t"
                f"{r.get('bytes_delivered')}\t{r.get('closed_by')}\t{r.get('handshake_ok')}\t"
                f"{r.get('client_finished_verified')}\t{r.get('keylog_match')}\t"
                f"{r.get('truncated_record_sent_len')}\t{r.get('truncated_record_full_len')}\t"
                f"{r.get('post_fin_bytes_received')}\t{r.get('probe_ok')}\t{tail}\t"
                f"{r.get('error_type')}\t{r.get('error')}\n"
            )

    print("\n# cell status")
    for c in cells.values():
        print(
            f"{c['case']:32s} {c['client']:10s} {c['status']:12s} "
            f"observed={c['observed_api']} expected={c['expected_api']} "
            f"bytes={c['observed_bytes']}/{c['expected_bytes']} inv={c['invariants']}"
        )
    print("\n# divergence")
    for d in divergence:
        print(d)
    return 0


if __name__ == "__main__":
    sys.exit(main())
