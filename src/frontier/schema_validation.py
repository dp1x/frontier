"""JSON Schema enforcement for Frontier artifacts, with explicit legacy exceptions.

``validate_repo`` already enforces graph-level rules that a per-document schema
cannot express (dangling links, promotion evidence, index agreement). This
module adds the complementary per-document contracts in
``localdocs/schemas/*.schema.json``. Default validation honours the
error-scoped exceptions in ``localdocs/schema-compat.yaml``; strict validation
ignores them and reports every schema failure with the exact artifact path and
JSON location. An exception names the precise fingerprints it covers, so a new
or changed error in a legacy artifact is never silently waived.
"""

from __future__ import annotations

import hashlib
import re
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import yaml
from jsonschema import Draft202012Validator, SchemaError

SCHEMA_DIR = Path("localdocs/schemas")
COMPAT_PATH = Path("localdocs/schema-compat.yaml")

# Authoritative artifact-type -> schema inventory. ``None`` means the type is
# real but has no JSON Schema yet; localdocs/schemas/README.md mirrors this map.
# "ai-io prompt" is an ID-bearing request document, not an evidence artifact.
SCHEMA_BY_TYPE: dict[str, str | None] = {
    "target": "target.schema.json",
    "specification": "specification.schema.json",
    "implementation": "implementation.schema.json",
    "hypothesis": "hypothesis.schema.json",
    "experiment": "experiment.schema.json",
    "observation": "observation.schema.json",
    "reproducer": "reproducer.schema.json",
    "review": "review.schema.json",
    "verification": "verification.schema.json",
    "finding": "finding.schema.json",
    "conjecture": None,
    "proof": "proof.schema.json",
    "report": "report.schema.json",
    "mission": "mission.schema.json",
    "ai-io prompt": None,
}

NO_SCHEMA_REASONS: dict[str, str] = {
    "conjecture": "No artifacts of this type in the corpus; no speculative schema written.",
    "ai-io prompt": "Markdown research request, not a knowledge artifact; no envelope or schema.",
}

# Schema-backed but deliberately partial: these limits are not evidence gaps to
# be closed by loosening or widening the JSON Schemas.
PARTIAL_SCOPE_NOTES: dict[str, str] = {
    "proof": (
        "Kernel acceptance is decided by Lean; proof.schema.json checks the claim envelope, "
        "scope and recorded kernel-check bookkeeping only."
    ),
    "report": (
        "Reports are human retrospectives: envelope and named blocks are checked, but "
        "per-session narrative sections are free-form and are not claim evidence."
    ),
    "specification": (
        "Only the envelope is universal across observed specifications; normative prose is "
        "constrained where it has an observed shape."
    ),
}

_COMPAT_VERSION = 2
_COMPAT_POLICY = "default-only"

# Fingerprint grammar: "<json path>: <validator>@<8 hex of SHA-256(message)>".
# The digest binds the exact message, so a different missing field or enum
# value at the same path is a different error and cannot reuse an exception.
_FINGERPRINT_PATTERN = re.compile(r"^\$.*: [A-Za-z][A-Za-z0-9-]*@[0-9a-f]{8}$")
_ARTIFACT_ID_PATTERN = re.compile(
    r"^(tgt|spc|imp|hyp|exp|obs|rpr|rev|vrf|fnd|cnj|prf|msn|rpt|aio)-[0-9]{4}-[0-9]{4}$"
)
_KNOWN_VALIDATORS = frozenset(Draft202012Validator.VALIDATORS)


@dataclass(frozen=True)
class CompatEntry:
    """One artifact ID's documented reason and exact schema-error scope."""

    reason: str
    fingerprints: frozenset[str]


@dataclass
class SchemaValidationResult:
    ok: bool
    errors: list[str] = field(default_factory=list)
    checked_artifacts: int = 0
    raw_errors: int = 0
    suppressed_errors: int = 0
    suppressed_artifacts: set[str] = field(default_factory=set)
    exceptions_total: int = 0


def schema_gaps() -> dict[str, str]:
    """Types with no schema, with the reason no schema was invented for them."""
    return {
        dtype: NO_SCHEMA_REASONS[dtype] for dtype, name in SCHEMA_BY_TYPE.items() if name is None
    }


def load_schemas(root: Path) -> tuple[dict[str, Draft202012Validator], list[str]]:
    """Load only schemas present on disk; a missing file is not silently invented.

    A checkout with no schema files (a unit-test fixture, for example) has no
    per-document contracts to enforce. A listed file that exists but is
    malformed is a configuration error, never a pass.
    """
    validators: dict[str, Draft202012Validator] = {}
    errors: list[str] = []
    for dtype, filename in sorted(SCHEMA_BY_TYPE.items()):
        if filename is None:
            continue
        path = Path(root) / SCHEMA_DIR / filename
        if not path.is_file():
            continue
        try:
            schema = yaml.safe_load(path.read_text(encoding="utf-8"))
            if not isinstance(schema, dict):
                raise SchemaError(f"{path}: schema must be a mapping")
            validator = Draft202012Validator(schema)
            validator.check_schema(schema)
        except (OSError, SchemaError, yaml.YAMLError) as exc:
            errors.append(f"{path.as_posix()}: invalid JSON Schema: {exc}")
            continue
        validators[dtype] = validator
    return validators, errors


def schema_error_fingerprint(error: Any) -> str:
    """Stable scope key for one jsonschema error: path, keyword, message digest."""
    location = error.json_path or "$"
    digest = hashlib.sha256(str(error.message).encode("utf-8")).hexdigest()[:8]
    return f"{location}: {error.validator}@{digest}"


def load_compat(root: Path) -> tuple[dict[str, CompatEntry], list[str]]:
    """Read the default-mode exceptions: artifact ID -> reason + error scope.

    Every entry must enumerate the exact fingerprints it covers. A missing,
    malformed, duplicated or stale fingerprint is a configuration error, never
    a reason to widen suppression.
    """
    path = Path(root) / COMPAT_PATH
    try:
        data = yaml.safe_load(path.read_text(encoding="utf-8"))
    except (OSError, yaml.YAMLError) as exc:
        return {}, [f"{path.as_posix()}: unreadable compatibility allowlist: {exc}"]
    if not isinstance(data, dict):
        return {}, [f"{path.as_posix()}: allowlist must be a mapping"]
    errors: list[str] = []
    if data.get("version") != _COMPAT_VERSION:
        errors.append(f"{path.as_posix()}: version must be {_COMPAT_VERSION}")
    if data.get("policy") != _COMPAT_POLICY:
        errors.append(f"{path.as_posix()}: policy must be {_COMPAT_POLICY!r}")
    unknown = sorted(set(data) - {"version", "policy", "description", "exceptions"})
    for key in unknown:
        errors.append(f"{path.as_posix()}: unknown allowlist field {key!r}")
    raw_entries = data.get("exceptions")
    if not isinstance(raw_entries, dict):
        return {}, errors + [f"{path.as_posix()}: exceptions must be a mapping"]

    entries: dict[str, CompatEntry] = {}
    for aid in sorted(raw_entries, key=str):
        raw = raw_entries[aid]
        label = f"{path.as_posix()}: {aid}"
        if not isinstance(aid, str) or not _ARTIFACT_ID_PATTERN.fullmatch(aid):
            errors.append(f"{path.as_posix()}: exception key {aid!r} is not an artifact ID")
            continue
        if not isinstance(raw, dict):
            errors.append(f"{label}: exception must be a mapping of reason and errors")
            continue
        for key in sorted(set(raw) - {"reason", "errors"}):
            errors.append(f"{label}: unknown exception field {key!r}")
        reason = raw.get("reason")
        if not isinstance(reason, str) or not reason.strip():
            errors.append(f"{label}: needs a non-empty reason")
            continue
        raw_errors = raw.get("errors")
        if not isinstance(raw_errors, list) or not raw_errors:
            errors.append(f"{label}: errors must be a non-empty list of fingerprints")
            continue
        fingerprints: list[str] = []
        malformed = False
        for item in raw_errors:
            if not isinstance(item, str) or not _FINGERPRINT_PATTERN.fullmatch(item):
                errors.append(f"{label}: malformed fingerprint {item!r}")
                malformed = True
                continue
            validator = item.rsplit(": ", 1)[1].split("@", 1)[0]
            if validator not in _KNOWN_VALIDATORS:
                errors.append(f"{label}: unknown validator in fingerprint {item!r}")
                malformed = True
            fingerprints.append(item)
        duplicates = sorted(
            fingerprint for fingerprint, count in Counter(fingerprints).items() if count > 1
        )
        for fingerprint in duplicates:
            errors.append(f"{label}: duplicate fingerprint {fingerprint!r}")
        if malformed or duplicates:
            continue
        entries[aid] = CompatEntry(reason.strip(), frozenset(fingerprints))
    return entries, errors


def format_schema_error(rel: Path, error: Any) -> str:
    """One precise error: exact artifact path, JSON location, failing keyword."""
    location = error.json_path or "$"
    return f"{rel.as_posix()}: schema {error.validator} at {location}: {error.message}"


def _iter_repo_docs(root: Path):
    # Single discovery path with validate_repo: mission queues plus knowledge
    # directories, excluding derived views and human notes.
    from frontier.validate import _iter_yaml_docs

    return _iter_yaml_docs(root)


def validate_artifact_schemas(root: Path, *, strict: bool = False) -> SchemaValidationResult:
    """Validate every artifact with a schema; return formatted errors and counts."""
    root = Path(root)
    validators, errors = load_schemas(root)
    result = SchemaValidationResult(ok=False)
    if not validators and not errors:
        # No contracts in this checkout: nothing to allowlist, nothing to check.
        result.ok = True
        return result

    compat: dict[str, CompatEntry] = {}
    if not strict:
        compat, compat_errors = load_compat(root)
        errors.extend(compat_errors)
    result.exceptions_total = len(compat)

    ids_seen: set[str] = set()
    for rel, doc in _iter_repo_docs(root):
        if "__error__" in doc:
            continue
        dtype = doc.get("type")
        validator = validators.get(dtype)
        if validator is None:
            continue
        aid = doc.get("id") if isinstance(doc.get("id"), str) else None
        if aid:
            ids_seen.add(aid)
        found = sorted(
            validator.iter_errors(doc),
            key=lambda e: (e.json_path, str(e.validator), e.message),
        )
        result.checked_artifacts += 1
        result.raw_errors += len(found)
        if not found:
            if not strict and aid in compat:
                for fingerprint in sorted(compat[aid].fingerprints):
                    errors.append(
                        f"{COMPAT_PATH.as_posix()}: {aid}: stale exception fingerprint "
                        f"{fingerprint!r}; artifact now satisfies its schema"
                    )
            continue
        if not strict and aid in compat:
            allowed = compat[aid].fingerprints
            actual = {schema_error_fingerprint(error) for error in found}
            for fingerprint in sorted(allowed - actual):
                errors.append(
                    f"{COMPAT_PATH.as_posix()}: {aid}: stale exception fingerprint "
                    f"{fingerprint!r}; documented schema error no longer present"
                )
            unmatched = [error for error in found if schema_error_fingerprint(error) not in allowed]
            result.suppressed_errors += len(found) - len(unmatched)
            if not unmatched:
                result.suppressed_artifacts.add(aid)
            errors.extend(format_schema_error(rel, error) for error in unmatched)
            continue
        errors.extend(format_schema_error(rel, error) for error in found)

    if not strict:
        for aid in sorted(compat):
            if aid not in ids_seen:
                errors.append(
                    f"{COMPAT_PATH.as_posix()}: {aid}: allowlisted artifact ID does not exist"
                )

    result.errors = errors
    result.ok = not errors
    return result
