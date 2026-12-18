"""Convert a persisted counterexample witness into an ``OMA.disproof`` skeleton.

Honesty contract
----------------
A witness file is evidence only after it is re-checked.  This module reloads
the predicate named in the file (or a caller-supplied predicate instance),
converts the stored JSON witness back to its canonical form, and calls
``holds`` again.  Anything that does not re-verify -- unknown predicate,
malformed payload, or ``holds`` returning True -- is refused with
:class:`WitnessRejected`, and nothing is written.

The emitted ``.lean`` file is a *skeleton*, not a proof.  It pins the exact
target (``type_of% @<id>``), documents the witness in a ``-- WITNESS:``
comment block, and ends with a ``-- TODO(proof):`` marker inside the tactic
block.  It deliberately does not compile as a proof and must never be
submitted as one.  The ``.meta.json`` sidecar carries the required
submission fields plus ``status``/``verified`` flags that say so plainly.

Python 3.11 standard library only.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

try:  # package import (normal) -- counterexample.to_disproof
    from .harness import resolve_predicate
    from .predicates import get_predicate
except ImportError:  # top-level import (script dir on sys.path)
    from harness import resolve_predicate  # type: ignore[no-redef]
    from predicates import get_predicate  # type: ignore[no-redef]

__all__ = [
    "DisproofCandidate",
    "DisproofPaths",
    "VerifiedWitness",
    "Witness",
    "WitnessRejected",
    "build_disproof",
    "load_witness",
    "main",
    "reverify_witness",
    "validate_identifier",
    "write_disproof",
]

DEFAULT_CREDIT = "@dp1x"
THEOREM_NAME = "OMA.disproof"

# Lean identifiers are far richer than this, but a generated skeleton only
# ever needs plain dotted names (with optional guillemets).  Rejecting the
# rest keeps a target/problem string from injecting syntax into the file.
_IDENT_RE = re.compile(r"^[A-Za-z_«][A-Za-z0-9_.'«»]*$")

_KNOWN_WITNESS_KEYS = frozenset(
    {"predicate", "witness", "checker", "seed", "instances_checked", "workers", "elapsed_s"}
)


class WitnessRejected(ValueError):
    """A witness file is malformed, unregistered, or fails re-verification."""


@dataclass(frozen=True)
class Witness:
    """One persisted witness JSON, loaded verbatim.

    ``witness`` is the raw JSON payload; ``extra`` keeps unknown top-level
    keys so nothing from the source file is silently discarded.
    """

    path: Path
    predicate: str
    witness: object
    checker: str | None = None
    seed: int | None = None
    instances_checked: int | None = None
    workers: int | None = None
    elapsed_s: float | None = None
    extra: dict = field(default_factory=dict)


@dataclass(frozen=True)
class VerifiedWitness:
    """A witness after a successful offline re-check."""

    source: Witness
    predicate_name: str
    canonical: object
    canonical_json: object


@dataclass(frozen=True)
class DisproofCandidate:
    """Generated skeleton text plus its sidecar metadata."""

    target: str
    predicate_name: str
    lean_text: str
    meta: dict


@dataclass(frozen=True)
class DisproofPaths:
    """Files written by :func:`write_disproof`."""

    lean: Path
    meta: Path


def validate_identifier(value: str, what: str = "identifier") -> str:
    """Return ``value`` if it is a safe dotted Lean name, else raise ValueError."""
    if not isinstance(value, str) or not _IDENT_RE.fullmatch(value):
        raise ValueError(
            f"invalid {what} {value!r}: expected a dotted Lean name "
            "(letters, digits, '_', '\'', '.', optional '«»')"
        )
    if value.startswith(".") or value.endswith(".") or ".." in value:
        raise ValueError(f"invalid {what} {value!r}: empty name component")
    return value


def _single_line(value: str, what: str) -> str:
    """Reject newlines so a comment string cannot escape its ``--`` line."""
    if "\n" in value or "\r" in value:
        raise ValueError(f"{what} must be a single line, got {value!r}")
    return value


def load_witness(path: str | Path) -> Witness:
    """Load a persisted witness JSON; raise :class:`WitnessRejected` if invalid."""
    path = Path(path)
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
    except OSError as exc:
        raise WitnessRejected(f"cannot read witness {path}: {exc}") from exc
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise WitnessRejected(f"witness {path} is not valid JSON: {exc}") from exc
    if not isinstance(raw, dict):
        raise WitnessRejected(
            f"witness {path} must be a JSON object, got {type(raw).__name__}"
        )
    predicate = raw.get("predicate")
    if not isinstance(predicate, str) or not predicate:
        raise WitnessRejected(f"witness {path} has no non-empty 'predicate' string")
    if "witness" not in raw:
        raise WitnessRejected(f"witness {path} has no 'witness' payload")
    extra = {key: value for key, value in raw.items() if key not in _KNOWN_WITNESS_KEYS}
    return Witness(
        path=path,
        predicate=predicate,
        witness=raw["witness"],
        checker=raw.get("checker"),
        seed=raw.get("seed"),
        instances_checked=raw.get("instances_checked"),
        workers=raw.get("workers"),
        elapsed_s=raw.get("elapsed_s"),
        extra=extra,
    )


def reverify_witness(witness: Witness, predicate=None) -> VerifiedWitness:
    """Re-check ``witness`` with its matching predicate; refuse if it fails.

    ``predicate`` may be a predicate instance overriding registry lookup
    (useful for unregistered predicate instances).  Returns a
    :class:`VerifiedWitness` only when ``holds(canonical)`` is False.
    """
    if predicate is None:
        try:
            pred = get_predicate(witness.predicate)
        except ValueError as exc:
            raise WitnessRejected(str(exc)) from exc
    else:
        pred = resolve_predicate(predicate)
    try:
        canonical = pred.from_jsonable(witness.witness)
        holds = pred.holds(canonical)
    except Exception as exc:
        raise WitnessRejected(
            f"witness cannot be re-checked with {pred.name!r}: {exc}"
        ) from exc
    if holds is not False:
        raise WitnessRejected(
            f"witness re-verification failed for {pred.name!r}: "
            f"holds(witness) is not False (got {holds!r}), "
            "so it is not a counterexample"
        )
    return VerifiedWitness(
        source=witness,
        predicate_name=pred.name,
        canonical=canonical,
        canonical_json=pred.to_jsonable(canonical),
    )


def _witness_comment_block(verified: VerifiedWitness) -> list[str]:
    """The ``-- WITNESS:`` documentation lines for the skeleton."""
    source = verified.source
    predicate_name = _single_line(str(verified.predicate_name), "predicate name")
    source_path = _single_line(str(source.path), "witness path")
    lines = [
        f"-- WITNESS: {predicate_name} counterexample, re-verified offline "
        f"(predicates.{predicate_name}.holds returned False).",
        f"-- Source: {source_path}",
    ]
    search_bits = []
    for label, value in (
        ("seed", source.seed),
        ("instances_checked", source.instances_checked),
        ("workers", source.workers),
    ):
        if value is not None:
            search_bits.append(f"{label}={value}")
    if search_bits:
        lines.append("-- Search: " + ", ".join(search_bits))
    lines.append("-- Witness data (canonical JSON):")
    payload = json.dumps(verified.canonical_json, indent=2)
    lines.extend(f"--   {line}" for line in payload.splitlines())
    return lines


def build_disproof(
    witness,
    target: str,
    *,
    import_module: str,
    problem: str | None = None,
    credit: str = DEFAULT_CREDIT,
    predicate=None,
) -> DisproofCandidate:
    """Re-verify ``witness`` and build the ``OMA.disproof`` skeleton + metadata.

    ``witness`` is a :class:`Witness`, or a path to a persisted witness JSON.
    ``target`` is the declaration after ``@`` (e.g. ``BusyBeaver.BB_1``).
    Raises :class:`WitnessRejected` (never producing a candidate) when the
    witness does not re-verify.
    """
    witness = witness if isinstance(witness, Witness) else load_witness(witness)
    verified = reverify_witness(witness, predicate=predicate)

    target = validate_identifier(target, "target")
    import_module = validate_identifier(import_module, "import module")
    problem_id = _single_line(problem if problem is not None else target, "problem")
    credit = _single_line(credit, "credit")

    lines = [
        f"import {import_module}",
        "",
        f"-- Problem: {problem_id}",
        f"-- Target: {target} (pinned exactly via type_of%)",
        f"-- Credit: {credit}",
        "-- Generated by math-firehose/counterexample/to_disproof.py.",
        "-- This is a SKELETON, not a proof: do not submit it as-is.",
        "",
        *_witness_comment_block(verified),
        "--",
        "-- TODO(proof): encode the witness in Lean and derive the negation of the",
        "-- target from it.  The witness is computational evidence, not a Lean proof.",
        "",
        f"theorem {THEOREM_NAME} : ¬ (type_of% @{target}) := by",
        "  -- TODO(proof): replace this marker with the actual proof.",
    ]
    lean_text = "\n".join(lines) + "\n"

    meta = {
        "problem": problem_id,
        "kind": "disproof",
        "theorem": THEOREM_NAME,
        "target": f"type_of% @{target}",
        "hypotheses": [],
        "status": "skeleton-unproved",
        "verified": False,
        "import": import_module,
        "witness": {
            "source": str(witness.path),
            "predicate": verified.predicate_name,
            "checker": f"predicates.{verified.predicate_name}.holds",
            "seed": witness.seed,
            "instances_checked": witness.instances_checked,
            "workers": witness.workers,
        },
        "note": (
            "Witness re-verified offline; the Lean proof is NOT written "
            "(TODO marker in the .lean file). No CI verification is claimed."
        ),
    }
    return DisproofCandidate(
        target=target,
        predicate_name=verified.predicate_name,
        lean_text=lean_text,
        meta=meta,
    )


def _file_stem(target: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]", "_", target) + ".disproof"


def write_disproof(
    witness,
    target: str,
    out_dir: str | Path,
    *,
    import_module: str,
    problem: str | None = None,
    credit: str = DEFAULT_CREDIT,
    predicate=None,
) -> DisproofPaths:
    """Build and write ``<target>.disproof.lean`` + its ``.meta.json`` sidecar.

    The witness is re-verified first: on refusal no directory or file is
    created.  Returns the two written paths.
    """
    candidate = build_disproof(
        witness,
        target,
        import_module=import_module,
        problem=problem,
        credit=credit,
        predicate=predicate,
    )
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    stem = _file_stem(candidate.target)
    lean_path = out / f"{stem}.lean"
    meta_path = out / f"{stem}.lean.meta.json"
    lean_path.write_text(candidate.lean_text, encoding="utf-8")
    meta_path.write_text(json.dumps(candidate.meta, indent=2) + "\n", encoding="utf-8")
    return DisproofPaths(lean=lean_path, meta=meta_path)


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--witness", required=True, help="persisted witness JSON")
    parser.add_argument(
        "--target", required=True, help="declaration after @ (e.g. BusyBeaver.BB_1)"
    )
    parser.add_argument(
        "--import-module",
        required=True,
        help="module that declares the target (emitted as the import line)",
    )
    parser.add_argument("--out-dir", required=True)
    parser.add_argument("--problem", default=None, help="problem id for -- Problem:")
    parser.add_argument("--credit", default=DEFAULT_CREDIT)
    return parser


def main(argv: list[str] | None = None) -> int:
    """CLI: one JSON line on stdout; exit 0 on success, 1 on refusal."""
    args = _build_parser().parse_args(argv)
    try:
        paths = write_disproof(
            args.witness,
            args.target,
            args.out_dir,
            import_module=args.import_module,
            problem=args.problem,
            credit=args.credit,
        )
    except ValueError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}), file=sys.stderr)
        return 1
    print(
        json.dumps(
            {
                "ok": True,
                "lean": str(paths.lean),
                "meta": str(paths.meta),
                "status": "skeleton-unproved",
            }
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
