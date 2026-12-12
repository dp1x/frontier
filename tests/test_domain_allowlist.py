"""The mission-domain vocabulary is one closed list enforced in two places.

`frontier.validate.DOMAINS` gates `frontier validate`; the `domain` enum in
`localdocs/schemas/mission.schema.json` is the published schema. Expand one
without the other and the two disagree, so the agreement itself is a test.
"""

from __future__ import annotations

import json
from pathlib import Path

import jsonschema
import pytest
import yaml

from frontier.validate import DOMAINS, validate_document
from tests.test_validate import _mission

REPO_ROOT = Path(__file__).resolve().parents[1]
SCHEMA_PATH = REPO_ROOT / "localdocs" / "schemas" / "mission.schema.json"

PRE_EXISTING_DOMAINS = ["cryptography", "compilers", "formal", "interop"]
ADDED_DOMAINS = [
    "networking",
    "operating-systems",
    "distributed-systems",
    "security",
    "protocols",
    "systems",
    "numeric-computing",
]
INVALID_DOMAINS = ["vibes", "Cryptography", "cryptography ", "", "crypto", "os"]


def _schema() -> dict:
    return json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))


def _schema_validator() -> jsonschema.Draft202012Validator:
    return jsonschema.Draft202012Validator(_schema())


def test_schema_enum_matches_validator_exactly():
    enum = _schema()["properties"]["domain"]["enum"]
    assert len(enum) == len(set(enum)), "schema enum repeats a domain"
    assert set(enum) == set(DOMAINS)


@pytest.mark.parametrize("domain", PRE_EXISTING_DOMAINS)
def test_pre_existing_domains_remain_accepted(domain: str):
    doc = _mission(domain=domain)
    assert validate_document(doc) == []
    assert _schema_validator().is_valid(doc)


@pytest.mark.parametrize("domain", ADDED_DOMAINS)
def test_added_domains_are_accepted(domain: str):
    doc = _mission(domain=domain)
    assert validate_document(doc) == []
    assert _schema_validator().is_valid(doc)


@pytest.mark.parametrize("domain", INVALID_DOMAINS)
def test_invalid_domains_are_rejected(domain: str):
    doc = _mission(domain=domain)
    errors = validate_document(doc)
    assert any("domain" in error.lower() for error in errors), errors
    assert not _schema_validator().is_valid(doc)


@pytest.mark.parametrize(
    "domain",
    [None, ["security"], 5, {"name": "security"}],
    ids=["none", "list", "int", "mapping"],
)
def test_non_string_domain_is_rejected_not_raised(domain: object):
    doc = _mission(domain=domain)
    errors = validate_document(doc)
    assert any("domain" in error.lower() for error in errors), errors
    assert not _schema_validator().is_valid(doc)


def test_every_committed_mission_domain_is_in_the_allowlist():
    used: dict[str, object] = {}
    for path in sorted((REPO_ROOT / "missions").rglob("*.yaml")):
        doc = yaml.safe_load(path.read_text(encoding="utf-8"))
        if isinstance(doc, dict) and doc.get("type") == "mission":
            used[path.relative_to(REPO_ROOT).as_posix()] = doc.get("domain")
    assert used, "no mission artifacts found"
    unknown = {path: domain for path, domain in used.items() if domain not in DOMAINS}
    assert unknown == {}
