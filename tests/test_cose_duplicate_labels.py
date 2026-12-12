"""Regression tests for the COSE duplicate-label corpus.

The corpus exists because a repeated map label is exactly the input a Python
``dict`` (and any decoder that materialises one) cannot represent.  The CBOR
cohort already shipped one "duplicate key" axis that never contained a
duplicate, so these tests assert that the defect cannot recur here:

  * the wire bytes really do carry a repeated label (counted from the CBOR,
    not from a dict);
  * every fixture's signature verifies against the bytes as transmitted, and
    the rebinding fixtures' signatures do NOT;
  * the committed vectors are reproducible from the generator;
  * the pycose cell is the measured one, not an aspiration.

Library cells other than pycose need a driver binary (``COSE_GO_DRIVER``) and
are skipped when it is absent.
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path

import pytest

pytest.importorskip("cryptography", reason="fixture generator signs with Ed25519")
pytest.importorskip("cbor2", reason="fixture verifier cross-checks with cbor2")

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey  # noqa: E402

HERE = Path(__file__).resolve().parents[1] / "cose-cross-impl" / "duplicate-labels"
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import gen_fixtures  # noqa: E402
import raw_cbor as cbor  # noqa: E402
import verify_fixtures  # noqa: E402

VECTORS = HERE / "vectors" / "fixtures.jsonl"
PROTECTED_DUPLICATES = {"D1", "D2", "D3", "D4", "D5", "B1", "B2", "M7"}
UNPROTECTED_DUPLICATES = {"D6", "D7"}


def _load_vectors() -> list[dict]:
    return [
        json.loads(line)
        for line in VECTORS.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]


@pytest.fixture(scope="module")
def fixtures() -> list[dict]:
    return _load_vectors()


def test_ed25519_public_key_is_derived_not_transcribed() -> None:
    derived = gen_fixtures._pub_from_seed(gen_fixtures.ED25519_SEED)
    assert derived == gen_fixtures.ED25519_PUB_EXPECTED


def test_committed_vectors_are_reproducible() -> None:
    signer = Ed25519PrivateKey.from_private_bytes(gen_fixtures.ED25519_SEED)
    rebuilt = [gen_fixtures.build(spec, signer) for spec in gen_fixtures.fixture_table()]
    assert rebuilt == _load_vectors()


def test_every_fixture_passes_the_raw_parser(fixtures: list[dict]) -> None:
    results = {fixture["fixture_id"]: verify_fixtures.verify_one(fixture) for fixture in fixtures}
    failures = {
        fixture_id: result["errors"]
        for fixture_id, result in results.items()
        if not result["ok"]
    }
    assert failures == {}


def test_duplicate_fixtures_carry_a_repeated_label_on_the_wire(fixtures: list[dict]) -> None:
    """The axis this corpus exists for must not be inert."""
    duplicates = []
    for fixture in fixtures:
        raw = fixture["protected_raw_hex"]
        try:
            node = cbor.parse(bytes.fromhex(raw)) if raw else cbor.parse(b"\xa0")
        except cbor.CborError:
            continue  # M1/M2 are malformed on purpose; they carry no label list
        if node.kind != "map":
            continue
        labels = [key.render() for key, _ in node.pairs]
        if len(labels) != len(set(labels)):
            duplicates.append(fixture["fixture_id"])
            # A dict built from the same entries loses one entry per repeat.
            assert len(dict(zip(labels, labels, strict=True))) < len(labels)
    assert PROTECTED_DUPLICATES <= set(duplicates)


def test_unprotected_duplicates_are_present_too(fixtures: list[dict]) -> None:
    for fixture_id in UNPROTECTED_DUPLICATES:
        fixture = next(item for item in fixtures if item["fixture_id"] == fixture_id)
        node = cbor.parse(bytes.fromhex(fixture["unprotected_raw_hex"]))
        labels = [key.render() for key, _ in node.pairs]
        assert len(labels) != len(set(labels)), fixture_id


def test_rebinding_fixtures_do_not_verify_over_transmitted_bytes(fixtures: list[dict]) -> None:
    rebinding = [fixture for fixture in fixtures if fixture["group"] == "rebinding"]
    assert rebinding
    for fixture in rebinding:
        checks = verify_fixtures.verify_one(fixture)["checks"]
        assert checks["signature_valid_over_basis"] is True
        assert checks["signature_invalid_over_transmitted"] is True


def test_empty_map_pair_encodes_both_forms(fixtures: list[dict]) -> None:
    by_id = {fixture["fixture_id"]: fixture for fixture in fixtures}
    assert by_id["C5"]["protected_raw_hex"] == "a0"
    assert by_id["C5"]["sig_protected_hex"] == "a0"
    assert by_id["B3"]["protected_raw_hex"] == "a0"
    assert by_id["B3"]["sig_protected_hex"] == ""


def _pycose_adapter_or_skip():
    pytest.importorskip("pycose", reason="pycose cell needs pycose installed")
    from adapters import pycose_adapter

    control = pycose_adapter.run(_load_vectors()[0])
    if not control["decode_ok"] and "Bytes cannot be decoded" in control["decode_error"]:
        pytest.skip("pycose is incompatible with the installed cbor2 container types")
    return pycose_adapter


def test_pycose_parses_a_repeated_label_and_still_verifies(fixtures: list[dict]) -> None:
    """pycose 1.1.0's measured behaviour, kept as a regression guard.

    Under cbor2 5.x it decodes a map with label 1 twice, keeps the last value,
    and verifies the signature because Sig_structure uses the received bytes.
    That combination is what RFC 9052 §9's parse-and-process sentence forbids;
    the assertion records the observation, not approval of it.
    """
    pycose_adapter = _pycose_adapter_or_skip()
    by_id = {fixture["fixture_id"]: fixture for fixture in fixtures}

    assert pycose_adapter.run(by_id["C1"])["verify_ok"] is True
    duplicate = pycose_adapter.run(by_id["D1"])
    assert duplicate["decode_ok"] is True
    assert duplicate["verify_ok"] is True
    assert duplicate["phdr_len"] == 1, "two wire entries collapse to one parsed entry"
    assert "a201270127" in duplicate["sig_structure_hex"], "Sig_structure keeps both entries"


def test_pycose_does_not_rebind_the_signature(fixtures: list[dict]) -> None:
    pycose_adapter = _pycose_adapter_or_skip()
    by_id = {fixture["fixture_id"]: fixture for fixture in fixtures}

    rebinding = pycose_adapter.run(by_id["B1"])
    assert rebinding["decode_ok"] is True
    assert rebinding["verify_ok"] is False


def test_go_cose_cell_when_driver_is_available(fixtures: list[dict]) -> None:
    driver = Path(os.environ.get("COSE_GO_DRIVER", ""))
    if not driver.is_file():
        pytest.skip("set COSE_GO_DRIVER to the built go-driver binary to run this cell")
    from adapters import go_cose_adapter

    results = go_cose_adapter.run_all(fixtures, driver=driver)
    assert results["C1"]["verify_ok"] is True
    assert results["D1"]["decode_ok"] is False
    assert "duplicate" in results["D1"]["decode_error"].lower()
    assert results["M7"]["decode_ok"] is False


def test_coset_third_implementation_cell_when_driver_is_available(fixtures: list[dict]) -> None:
    """Pinned Rust coset cell: offline driver, no network at test time.

    The third stack rejects duplicate labels at the COSE header layer even
    though its ciborium CBOR parser accepts the repeated map pairs. M7 is
    rejected for its invalid first algorithm value before the duplicate is
    reached; the assertion records that narrower attribution.
    """
    driver = Path(os.environ.get("COSET_DRIVER", str(HERE / "third" / "bin" / "coset-driver.exe")))
    if not driver.is_file():
        pytest.skip("third/coset-driver.exe is not present; see third/README.md for the pinned offline rebuild command")
    third_dir = HERE / "third"
    if str(third_dir) not in sys.path:
        sys.path.insert(0, str(third_dir))
    from coset_adapter import run_all

    results = run_all(fixtures, driver=driver)
    assert results["C1"]["verify_ok"] is True
    assert results["C3"]["verify_ok"] is True
    for fixture_id in ("D1", "D2", "D3", "D4", "D5", "D6", "D7", "B1", "B2"):
        assert results[fixture_id]["decode_ok"] is False, fixture_id
        assert "duplicate" in results[fixture_id]["decode_error"].lower(), fixture_id
    assert results["M7"]["decode_ok"] is False
    assert "duplicate" not in results["M7"]["decode_error"].lower()

    edge = [
        json.loads(line)
        for line in (third_dir / "vectors" / "edge_cases.jsonl").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    edge_results = run_all(edge, driver=driver)
    for fixture_id in ("E1", "E2", "E3", "E4"):
        assert edge_results[fixture_id]["decode_ok"] is False, fixture_id
        assert "duplicate" in edge_results[fixture_id]["decode_error"].lower(), fixture_id
    assert edge_results["E5"]["verify_ok"] is True  # nested duplicate is not a header label
    assert edge_results["E6"]["verify_ok"] is True  # nested unique control
