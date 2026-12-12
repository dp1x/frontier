"""Adapter for the pinned Rust `coset` driver (third implementation cell).

The driver receives `<fixture_id><TAB><message_hex>` lines and returns one JSON
object per line. No network access occurs here; the compiled driver path is
`third/bin/coset-driver.exe` by default and may be overridden with
`COSET_DRIVER`.
"""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent

NAME = "coset"
VERSION = "0.4.2"
CBOR_BACKEND = "ciborium 0.2.2"
CRYPTO_BACKEND = "ed25519-dalek 2.1.1"
DRIVER_VERSION = "coset-driver/0.1.0"


def driver_path() -> Path:
    return Path(os.environ.get("COSET_DRIVER", str(HERE / "bin" / "coset-driver.exe")))


def available() -> bool:
    return driver_path().is_file()


def run_all(
    fixtures: list[dict],
    raw_out: str | Path | None = None,
    driver: str | Path | None = None,
) -> dict[str, dict]:
    """Run the driver once over all fixtures and return adapter-shaped results."""
    driver = Path(driver) if driver is not None else driver_path()
    if not driver.is_file():
        raise FileNotFoundError(f"coset driver not found: {driver}")
    payload = "".join(f"{item['fixture_id']}\t{item['message_hex']}\n" for item in fixtures)
    process = subprocess.run(
        [str(driver)],
        input=payload,
        text=True,
        encoding="utf-8",
        capture_output=True,
        check=False,
    )
    if process.returncode != 0:
        raise RuntimeError(
            f"driver exit {process.returncode}; stderr={process.stderr!r}; stdout={process.stdout!r}"
        )
    if raw_out is not None:
        Path(raw_out).write_text(process.stdout, encoding="utf-8")

    raw_results: dict[str, dict] = {}
    for line in process.stdout.splitlines():
        if not line.strip():
            continue
        record = json.loads(line)
        raw_results[record["fixture_id"]] = record

    results: dict[str, dict] = {}
    for fixture in fixtures:
        fixture_id = fixture["fixture_id"]
        raw = raw_results.get(fixture_id)
        if raw is None:
            results[fixture_id] = {
                "decode_ok": False,
                "decode_error": "no driver output for fixture",
                "duplicate_hint": "",
                "sig_structure_hex": "",
            }
            continue
        duplicate_hint = "DuplicateMapKey" if "duplicate" in raw["coset_decode_error"].lower() else ""
        results[fixture_id] = {
            "decode_ok": raw["coset_decode_ok"],
            "decode_error": raw["coset_decode_error"],
            "verify_ok": raw["coset_verify_ok"],
            "verify_error": raw["coset_verify_error"],
            "alg": raw["coset_protected_alg"],
            "alg_error": "",
            "phdr": f"entries:{raw['coset_protected_entries']}",
            "phdr_len": raw["coset_protected_entries"],
            "uhdr": f"entries:{raw['coset_unprotected_entries']}",
            "uhdr_len": raw["coset_unprotected_entries"],
            "sig_structure_hex": raw["coset_tbs_hex"],
            "duplicate_hint": duplicate_hint,
            "raw": raw,
        }
    return results
