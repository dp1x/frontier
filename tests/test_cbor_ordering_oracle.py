"""Tests for the RFC 8949 map-key ordering oracles and the discriminating corpus.

The corpus's expected bytes are hand-derived (see
``cbor-cross-impl/ordering/ordering_corpus.py``).  These tests enforce that the
hand-typed hex, the independent byte parser and the independent encoder agree,
and that a vector labelled "discriminating" really cannot be produced by both
orderings.

RFC 8949 text, fetched 2026-11-25:
https://www.rfc-editor.org/rfc/rfc8949.txt, 185226 bytes, SHA-256
f1164a5b31a39350ad46abe29b83575eb933ca6c45366989c118b6b1058a214a.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(
    0, str(Path(__file__).resolve().parents[1] / "cbor-cross-impl" / "ordering")
)

import ordering_corpus as corpus  # noqa: E402
import rfc8949_ordering as rfc  # noqa: E402


class TestComparators:
    """RFC 8949 4.2.1: "bytewise lexicographic order of their deterministic
    encodings"; 4.2.3: shorter first, then bytewise lexical."""

    def test_bytewise_ignores_length(self):
        # 0x1864 (100, 2 bytes) sorts before 0x20 (-1, 1 byte).
        assert rfc.cmp_lex(bytes.fromhex("1864"), bytes.fromhex("20")) < 0
        assert rfc.cmp_length_first(bytes.fromhex("1864"), bytes.fromhex("20")) > 0

    def test_length_first_compares_content_only_on_equal_length(self):
        assert rfc.cmp_length_first(bytes.fromhex("6161"), bytes.fromhex("6261")) < 0
        assert rfc.cmp_length_first(bytes.fromhex("6261"), bytes.fromhex("6161")) > 0

    def test_equal_bytes_compare_zero(self):
        assert rfc.cmp_lex(b"\x18\x64", b"\x18\x64") == 0
        assert rfc.cmp_length_first(b"\x18\x64", b"\x18\x64") == 0

    def test_orders_are_permutation_invariant(self):
        sample = [bytes.fromhex(h) for h in (
            "00", "1864", "20", "617a", "626161", "811864", "8120", "f4",
            "a1616101", "1b0000000000000000", "40", "60",
        )]
        for rule in (rfc.RULE_421, rfc.RULE_423):
            forward = rfc.order_key_bytes(sample, rule)
            backward = rfc.order_key_bytes(list(reversed(sample)), rule)
            assert forward == backward
            compare = rfc.cmp_lex if rule == rfc.RULE_421 else rfc.cmp_length_first
            for left, right in zip(forward, forward[1:], strict=False):
                assert compare(left, right) < 0

    def test_shortest_form_heads(self):
        assert rfc.encode_head(0, 23) == b"\x17"
        assert rfc.encode_head(0, 24) == b"\x18\x18"
        assert rfc.encode_head(0, 255) == b"\x18\xff"
        assert rfc.encode_head(0, 256) == b"\x19\x01\x00"
        assert rfc.encode_head(1, 0) == b"\x20"


class TestParser:
    def test_nested_maps_are_reported_outermost_first(self):
        data = bytes.fromhex("a21864a21903e80120022001")
        report = rfc.inspect(data)
        assert report["well_formed"] is True
        assert len(report["maps"]) == 2
        assert report["maps"][0]["key_hex"] == ["1864", "20"]
        assert report["maps"][1]["key_hex"] == ["1903e8", "20"]

    def test_detects_duplicate_keys(self):
        report = rfc.inspect(bytes.fromhex("a2186400186401"))
        assert report["well_formed"] is True
        assert report["maps"][0]["duplicates"] == [{"first": 0, "again": 1}]

    def test_not_well_formed_two_byte_simple_below_32(self):
        # RFC 8949 3.3: such sequences are not well-formed.
        report = rfc.inspect(bytes.fromhex("a1f81400"))
        assert report["well_formed"] is False
        assert "two-byte simple value" in report["error"]

    def test_truncated_map_is_rejected(self):
        report = rfc.inspect(bytes.fromhex("a2186400"))
        assert report["well_formed"] is False

    def test_indefinite_length_is_a_shape_violation_not_a_parse_error(self):
        report = rfc.inspect(bytes.fromhex("bf1864002001ff"))
        assert report["well_formed"] is True
        assert "indefinite-length map" in report["shape_violations"]

    def test_ordering_verdicts(self):
        assert rfc.inspect(bytes.fromhex("a21864002000"))["ordering"] == "4.2.1_ONLY"
        assert rfc.inspect(bytes.fromhex("a22000186400"))["ordering"] == "4.2.3_ONLY"
        assert rfc.inspect(bytes.fromhex("a2016161026162"))["ordering"] == "BOTH"
        assert rfc.inspect(bytes.fromhex("a22001186400"))["ordering"] == "4.2.3_ONLY"
        # -1 then 10: bytewise 0x0a < 0x20 and both are one byte, so neither
        # ordering accepts this map.
        assert rfc.inspect(bytes.fromhex("a220000a01"))["ordering"] == "NEITHER"


class TestCorpus:
    def test_corpus_validates(self):
        assert corpus.validate_corpus() == []

    def test_corpus_is_discriminating(self):
        assert len(corpus.discriminating_ids()) >= 1

    def test_minimal_pair_100_against_neg1(self):
        vector = next(v for v in corpus.VECTORS if v["id"] == "min_100_vs_neg1")
        # 100 -> 18 64, -1 -> 20
        assert vector["expected_4_2_1"] == "a21864002000"
        assert vector["expected_4_2_3"] == "a22000186400"
        assert rfc.inspect(bytes.fromhex(vector["expected_4_2_1"]))["ordering"] == "4.2.1_ONLY"
        assert rfc.inspect(bytes.fromhex(vector["expected_4_2_3"]))["ordering"] == "4.2.3_ONLY"

    def test_rfc_example_orders_are_the_ones_printed_in_the_rfc(self):
        vector = next(v for v in corpus.VECTORS if v["id"] == "rfc_both_example_orders")
        assert vector["order_4_2_1"] == [
            "0a", "1864", "20", "617a", "626161", "811864", "8120", "f4",
        ]
        assert vector["order_4_2_3"] == [
            "0a", "20", "f4", "1864", "617a", "8120", "626161", "811864",
        ]

    def test_controls_agree_under_both_rules(self):
        controls = [v for v in corpus.VECTORS if v["category"] == "control"]
        assert controls
        for vector in controls:
            assert vector["expected_4_2_1"] == vector["expected_4_2_3"]

    def test_every_discriminating_vector_refutes_the_other_rule(self):
        for vector in corpus.VECTORS:
            if vector["expected_4_2_1"] == vector["expected_4_2_3"]:
                continue
            first = rfc.inspect(bytes.fromhex(vector["expected_4_2_1"]))
            second = rfc.inspect(bytes.fromhex(vector["expected_4_2_3"]))
            assert first["satisfies_4_2_3_order"] is False, vector["id"]
            assert second["satisfies_4_2_1_order"] is False, vector["id"]

    def test_counterexample_neg129_vs_1000(self):
        """-129 encodes as 38 80 (2 bytes); 1000 as 19 03 e8 (3 bytes).

        ciborium 0.2.2's CanonicalValue comparator claims 3 bytes for -129
        (integer.rs canonical_len falls into the i16 branch), so it emits the
        4.2.1 order.  The corpus must be able to see that.
        """
        vector = next(v for v in corpus.VECTORS if v["id"] == "min_neg129_vs_1000")
        assert vector["expected_4_2_1"] == "a21903e800388001"
        assert vector["expected_4_2_3"] == "a23880011903e800"
        assert rfc.inspect(bytes.fromhex("a21903e800388001"))["ordering"] == "4.2.1_ONLY"
        assert rfc.inspect(bytes.fromhex("a23880011903e800"))["ordering"] == "4.2.3_ONLY"
        assert rfc.encode_head(1, 128) == b"\x38\x80"
        assert rfc.encode_head(0, 1000) == b"\x19\x03\xe8"

    def test_reverse_ordered_integer_control_rejects_length_only_sort(self):
        """Equal-length keys 3, 1, 2 must come out 1, 2, 3.

        A stable sort by encoded length alone would keep the insertion order
        and emit a3 0300 0101 0202; the control's expected bytes must differ
        from that.
        """
        vector = next(v for v in corpus.VECTORS if v["id"] == "control_reverse_ordered_ints")
        assert vector["expected_4_2_1"] == vector["expected_4_2_3"] == "a3010102020300"
        length_only_sort_output = "a3030001010202"
        assert vector["expected_4_2_1"] != length_only_sort_output
        assert vector["order_4_2_1"] == ["01", "02", "03"]

    @pytest.mark.parametrize("raw", corpus.RAW_VECTORS, ids=lambda r: r["id"])
    def test_raw_vectors_match_their_declared_properties(self, raw):
        report = rfc.inspect(bytes.fromhex(raw["raw_hex"]))
        assert report["well_formed"] is raw["expected_well_formed"]
        assert report["ordering"] == raw["expected_ordering"]
