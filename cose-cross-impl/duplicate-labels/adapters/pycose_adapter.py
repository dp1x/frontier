"""Adapter: pycose 1.1.0 (Python, cbor2 backend) decode + verify.

The adapter reports what the library did, not what it should have done:
the header map it ended up with, the Sig_structure bytes it actually fed to
Ed25519, and whether Verify accepted.  The runner turns those observations
into a verdict; no judgement is recorded here.

pycose's decode path (pycose/messages/cosemessage.py:55-72):

    cbor2.loads(received)                -> tag, array
    CoseBase.__init__(phdr_encoded=...)  -> cbor2.loads(protected) -> dict

cbor2 collapses a repeated map key to its last value, and pycose keeps the
original protected bytes for Sig_structure (CoseBase.phdr_encoded returns
``self._phdr_encoded`` untouched), so a duplicate label can be dropped from
the parsed header while the signature still binds the original bytes.
"""

from __future__ import annotations

import importlib.metadata
import sys
from pathlib import Path

from pycose.headers import Algorithm
from pycose.keys import OKPKey
from pycose.keys.curves import Ed25519
from pycose.messages import Sign1Message

sys.path.insert(0, str(Path(__file__).parent.parent))
from gen_fixtures import ED25519_PUB_EXPECTED

NAME = "pycose"
VERSION = importlib.metadata.version("pycose")
CBOR_BACKEND = f"cbor2 {importlib.metadata.version('cbor2')}"


def _render_value(value) -> str:
    if hasattr(value, "__name__"):
        return value.__name__
    if isinstance(value, bytes):
        return "h'" + value.hex() + "'"
    if isinstance(value, list):
        return "[" + ",".join(_render_value(item) for item in value) + "]"
    return str(value)


def _render_header(header: dict) -> str:
    parts = []
    for key, value in header.items():
        label = key.__name__ if hasattr(key, "__name__") else (
            f'"{key}"' if isinstance(key, str) else str(key)
        )
        parts.append(f"{label}:{_render_value(value)}")
    return "{" + ",".join(parts) + "}"


def run(fixture: dict) -> dict:
    result = {"decode_ok": False, "decode_error": "", "phdr": "", "phdr_len": 0,
              "uhdr": "", "uhdr_len": 0, "alg": "", "alg_error": "",
              "sig_structure_hex": "", "sig_structure_error": "",
              "verify_ok": None, "verify_error": ""}
    message = bytes.fromhex(fixture["message_hex"])

    try:
        msg = Sign1Message.decode(message)
    except Exception as exc:  # noqa: BLE001 - any escape is the observation
        result["decode_error"] = f"{type(exc).__name__}: {exc}"
        return result

    result["decode_ok"] = True
    try:
        result["phdr"] = _render_header(msg.phdr)
        result["phdr_len"] = len(msg.phdr)
        result["uhdr"] = _render_header(msg.uhdr)
        result["uhdr_len"] = len(msg.uhdr)
    except Exception as exc:  # noqa: BLE001
        result["phdr"] = f"<render error {type(exc).__name__}: {exc}>"

    try:
        result["alg"] = _render_value(msg.get_attr(Algorithm))
    except Exception as exc:  # noqa: BLE001
        result["alg_error"] = f"{type(exc).__name__}: {exc}"

    try:
        result["sig_structure_hex"] = msg._create_sig_structure().hex()  # noqa: SLF001
    except Exception as exc:  # noqa: BLE001
        result["sig_structure_error"] = f"{type(exc).__name__}: {exc}"

    msg.key = OKPKey(crv=Ed25519, x=ED25519_PUB_EXPECTED)
    try:
        result["verify_ok"] = bool(msg.verify_signature())
    except Exception as exc:  # noqa: BLE001
        result["verify_ok"] = None
        result["verify_error"] = f"{type(exc).__name__}: {exc}"
    return result
