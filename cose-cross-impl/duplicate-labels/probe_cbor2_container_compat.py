"""Record what pycose 1.1.0 does under cbor2 6.1.4 (the canonical venv's version).

pycose 1.1.0 was written against cbor2's mutable containers: its decode path
tests ``isinstance(cose_obj, list)`` and ``type(phdr) is not dict``
(pycose/messages/cosemessage.py, cosebase.py).  cbor2 6.1.4 returns tuples and
frozendicts from ``loads`` regardless of the ``immutable`` keyword, so those
tests fail before any header is inspected.

This script exists so the incompatibility is a recorded measurement rather than
a claim, and so that no pycose result is attributed to duplicate-label handling
when it is in fact a container-type mismatch.
"""

from __future__ import annotations

import importlib.metadata
import json
import sys
from pathlib import Path

import cbor2
import pycose

FIXTURES = Path(__file__).parent / "vectors" / "fixtures.jsonl"


def main() -> int:
    fixtures = [
        json.loads(line)
        for line in FIXTURES.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    sample = fixtures[0]
    message = bytes.fromhex(sample["message_hex"])

    print("python      ", sys.version.split()[0])
    print("cbor2       ", importlib.metadata.version("cbor2"))
    print("pycose      ", importlib.metadata.version("pycose"), "at", pycose.__file__)
    print("cbor2 loads ", type(cbor2.loads(message)).__name__, "of",
          [type(item).__name__ for item in cbor2.loads(message).value])

    from pycose.messages import Sign1Message

    for fixture in fixtures:
        if fixture["fixture_id"] not in ("C1", "D1", "D4"):
            continue
        try:
            Sign1Message.decode(bytes.fromhex(fixture["message_hex"]))
        except Exception as exc:  # noqa: BLE001 - the exception is the observation
            print(f"{fixture['fixture_id']}: decode raised {type(exc).__name__}: {exc}")
        else:
            print(f"{fixture['fixture_id']}: decode succeeded")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
