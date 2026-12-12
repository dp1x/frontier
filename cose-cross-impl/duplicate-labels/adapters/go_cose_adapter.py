"""Adapter: go-cose v1.3.0 (Veraison) decode + verify, via the go-driver binary.

The driver (../go-driver/main.go) reads the same fixtures and reports the
library's own decode decision, its header maps, the protected bytes it feeds
to Sig_structure, and the result of Verify() with the corpus Ed25519 key.

go-cose's CBOR decode mode sets ``DupMapKey: cbor.DupMapKeyEnforcedAPF``
(go-cose@v1.3.0/cbor.go:40-41), so a repeated label is expected to fail at
Unmarshal rather than collapse.  That expectation is not a result: it is
compared against what the binary actually reports.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent))
from gen_fixtures import ED25519_PUB_EXPECTED

NAME = "go-cose"
VERSION = "1.3.0"
CBOR_BACKEND = "fxamacker/cbor v2.5.0"

DEFAULT_DRIVER = Path(
    os.environ.get(
        "COSE_GO_DRIVER",
        r"C:\Users\Dhane\frontier-execution\2026-11-25\evidence\cose\go-driver.exe",
    )
)


def available(driver: Path = DEFAULT_DRIVER) -> bool:
    return driver.exists()


def run_all(fixtures: list[dict], driver: Path = DEFAULT_DRIVER) -> dict[str, dict]:
    """Run the driver once over every fixture; return results keyed by fixture id."""
    if not driver.exists():
        return {}

    public_key_hex = ED25519_PUB_EXPECTED.hex()
    lines = [
        json.dumps(
            {
                "fixture_id": fixture["fixture_id"],
                "message_hex": fixture["message_hex"],
                "public_key_hex": public_key_hex,
            }
        )
        for fixture in fixtures
    ]
    proc = subprocess.run(
        [str(driver)],
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    results: dict[str, dict] = {}
    for line in proc.stdout.splitlines():
        if not line.strip():
            continue
        payload = json.loads(line)
        results[payload["fixture_id"]] = {
            "decode_ok": payload["decode_ok"],
            "decode_error": payload["decode_error"],
            "phdr": payload["protected_rendered"],
            "phdr_len": payload["protected_len"],
            "uhdr": payload["unprotected_rendered"],
            "uhdr_len": payload["unprotected_len"],
            "alg": payload["alg_protected"],
            "alg_error": payload["alg_protected_error"],
            "alg_unprotected": payload["alg_unprotected"],
            "sig_structure_hex": payload["tbs_recomputed_hex"],
            "sig_structure_error": payload["tbs_recomputed_error"],
            "marshal_protected_hex": payload["marshal_protected_hex"],
            "verify_ok": True if payload["verify_ok"] else (
                False if payload["verify_error"] else None
            ),
            "verify_error": payload["verify_error"],
            "duplicate_hint": payload["duplicate_hint"],
        }
    if proc.returncode != 0:
        raise RuntimeError(f"go driver exited {proc.returncode}: {proc.stderr[:400]}")
    return results
