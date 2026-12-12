"""Hand-derived discriminating corpus for RFC 8949 map-key ordering.

Every expected byte string in this file was assembled by hand from the
encoded key bytes listed in ``order_4_2_1`` / ``order_4_2_3``, not copied
from an implementation.  Three independent derivations must agree before
a vector counts as verified (enforced by ``validate_corpus``):

  1. the hand-typed expected hex, and the hand-typed key order for each
     rule;
  2. the byte parser in ``rfc8949_ordering.inspect``, which re-reads the
     hand-typed hex and extracts the key order actually present in it;
  3. ``rfc8949_ordering.encode_item_with_rule``, which re-encodes the item
     model under each rule using a hand-written comparator and insertion
     sort.

A vector is *discriminating* when the two rules produce different bytes
for it.  A corpus is discriminating when at least one vector does; a
library's rule can only be identified from vectors that do.

Item model: see ``rfc8949_ordering.encode_item``.  Map pairs are ordered
lists so that insertion order, duplicate keys and non-hashable keys are
all expressible.
"""

from __future__ import annotations

import json
from pathlib import Path

import rfc8949_ordering as rfc


def _map(pairs):
    return ("map", pairs)


def _int(value):
    return ("int", value)


def _text(value):
    return ("tstr", value)


def _bytes(value):
    return ("bstr", value)


def _bool(value):
    return ("bool", value)


def _array(items):
    return ("array", items)


def _tag(number, item):
    return ("tag", number, item)


VECTORS = [
    # ------------------------------------------------------------------
    # Minimal pairs: the two rules disagree on two keys only.
    # ------------------------------------------------------------------
    {
        "id": "min_100_vs_neg1",
        "category": "minimal_pair",
        "description": "integer 100 (0x1864) against -1 (0x20), both value 0",
        "item": _map([(_int(100), _int(0)), (_int(-1), _int(0))]),
        "order_4_2_1": ["1864", "20"],
        "order_4_2_3": ["20", "1864"],
        "expected_4_2_1": "a21864002000",
        "expected_4_2_3": "a22000186400",
        "hand_derivation": (
            "100 encodes as 18 64 (2 bytes), -1 as 20 (1 byte). "
            "4.2.1 compares 0x18 < 0x20 so 100 first. "
            "4.2.3 compares lengths 2 > 1 so -1 first."
        ),
    },
    {
        "id": "min_1000_vs_text_z",
        "category": "minimal_pair",
        "description": "integer 1000 (0x1903e8) against text \"z\" (0x617a)",
        "item": _map([(_int(1000), _bytes(b"x")), (_text("z"), _bytes(b"y"))]),
        "order_4_2_1": ["1903e8", "617a"],
        "order_4_2_3": ["617a", "1903e8"],
        "expected_4_2_1": "a21903e84178617a4179",
        "expected_4_2_3": "a2617a41791903e84178",
        "hand_derivation": (
            "1000 encodes as 19 03 e8 (3 bytes), \"z\" as 61 7a (2 bytes). "
            "4.2.1 compares 0x19 < 0x61 so 1000 first; 4.2.3 puts the "
            "shorter \"z\" first. Values are bstr 0x4178 and 0x4179."
        ),
    },
    # ------------------------------------------------------------------
    # Both normative orders printed in the RFC itself.
    # ------------------------------------------------------------------
    {
        "id": "rfc_both_example_orders",
        "category": "rfc_example",
        "description": (
            "the eight-key example printed twice in RFC 8949: section 4.2.1 "
            "(bytewise) and section 4.2.3 (length-first)"
        ),
        "item": _map([
            (_int(10), _int(0)),
            (_int(100), _int(1)),
            (_int(-1), _int(2)),
            (_text("z"), _int(3)),
            (_text("aa"), _int(4)),
            (_array([_int(100)]), _int(5)),
            (_array([_int(-1)]), _int(6)),
            (_bool(False), _int(7)),
        ]),
        "order_4_2_1": ["0a", "1864", "20", "617a", "626161", "811864", "8120", "f4"],
        "order_4_2_3": ["0a", "20", "f4", "1864", "617a", "8120", "626161", "811864"],
        "expected_4_2_1": "a80a001864012002617a036261610481186405812006f407",
        "expected_4_2_3": "a80a002002f407186401617a038120066261610481186405",
        "hand_derivation": (
            "The two key orders are quoted verbatim from RFC 8949 section "
            "4.2.1 (10, 100, -1, \"z\", \"aa\", [100], [-1], false) and "
            "section 4.2.3 (10, -1, false, 100, \"z\", [-1], \"aa\", [100]). "
            "Values 0..7 follow each key, so pair i is key_hex || value_byte."
        ),
    },
    # ------------------------------------------------------------------
    # Nested maps.
    # ------------------------------------------------------------------
    {
        "id": "nested_map_values",
        "category": "nested_map",
        "description": "map values that are themselves maps, ordered recursively",
        "item": _map([
            (_int(100), _map([(_int(1000), _int(1)), (_int(-1), _int(2))])),
            (_int(-1), _map([(_text("z"), _int(3))])),
        ]),
        "order_4_2_1": ["1864", "20"],
        "order_4_2_3": ["20", "1864"],
        "expected_4_2_1": "a21864a21903e801200220a1617a03",
        "expected_4_2_3": "a220a1617a031864a220021903e801",
        "hand_derivation": (
            "Outer keys 18 64 / 20 order as in min_100_vs_neg1. Inner map "
            "under 100 has keys 19 03 e8 / 20: 4.2.1 keeps 1000 first, "
            "4.2.3 puts 20 first. Single-key inner map is vacuous."
        ),
    },
    {
        "id": "map_key_is_map_vs_false",
        "category": "nested_map",
        "description": "a map used as a map key against the simple value false",
        "item": _map([
            (_map([(_text("a"), _int(1))]), _int(0)),
            (_bool(False), _int(1)),
        ]),
        "order_4_2_1": ["a1616101", "f4"],
        "order_4_2_3": ["f4", "a1616101"],
        "expected_4_2_1": "a2a161610100f401",
        "expected_4_2_3": "a2f401a161610100",
        "hand_derivation": (
            "Key {\"a\":1} encodes as a1 61 61 01 (4 bytes, first byte 0xa1); "
            "false as f4 (1 byte). 0xa1 < 0xf4 so 4.2.1 puts the map first; "
            "4.2.3 puts the 1-byte false first."
        ),
    },
    {
        "id": "map_key_is_nested_map",
        "category": "nested_map",
        "description": "a two-level nested map as a key, against 100 and -1",
        "item": _map([
            (_map([(_text("b"), _map([(_text("a"), _int(1))]))]), _int(0)),
            (_int(100), _int(1)),
            (_int(-1), _int(2)),
        ]),
        "order_4_2_1": ["1864", "20", "a16162a1616101"],
        "order_4_2_3": ["20", "1864", "a16162a1616101"],
        "expected_4_2_1": "a31864012002a16162a161610100",
        "expected_4_2_3": "a32002186401a16162a161610100",
        "hand_derivation": (
            "Key {\"b\":{\"a\":1}} encodes as a1 61 62 a1 61 61 01 (7 bytes). "
            "It sorts last under both rules because 0x18, 0x20 < 0xa1 and "
            "2, 1 < 7; the two rules still disagree on 100 against -1."
        ),
    },
    {
        "id": "array_key_vs_false",
        "category": "nested_map",
        "description": "array key [[100]] (0x81811864) against false (0xf4)",
        "item": _map([
            (_array([_array([_int(100)])]), _int(0)),
            (_bool(False), _int(1)),
        ]),
        "order_4_2_1": ["81811864", "f4"],
        "order_4_2_3": ["f4", "81811864"],
        "expected_4_2_1": "a28181186400f401",
        "expected_4_2_3": "a2f4018181186400",
        "hand_derivation": (
            "[[100]] encodes as 81 81 18 64 (4 bytes, first byte 0x81). "
            "0x81 < 0xf4 so 4.2.1 puts the array first; 4.2.3 puts the "
            "1-byte false first."
        ),
    },
    # ------------------------------------------------------------------
    # Text against byte strings (distinct keys per section 5.6.1).
    # ------------------------------------------------------------------
    {
        "id": "text_vs_bytes_keys",
        "category": "text_vs_bytes",
        "description": "tstr and bstr keys of length 1 and 2 alongside two integers",
        "item": _map([
            (_int(100), _int(0)),
            (_int(-1), _int(1)),
            (_text("a"), _int(2)),
            (_bytes(b"a"), _int(3)),
            (_bytes(b"ab"), _int(4)),
            (_text("ab"), _int(5)),
        ]),
        "order_4_2_1": ["1864", "20", "4161", "426162", "6161", "626162"],
        "order_4_2_3": ["20", "1864", "4161", "6161", "426162", "626162"],
        "expected_4_2_1": "a618640020014161034261620461610262616205",
        "expected_4_2_3": "a620011864004161036161024261620462616205",
        "hand_derivation": (
            "Keys: 100=1864, -1=20, \"a\"=6161, b\"a\"=4161, b\"ab\"=426162, "
            "\"ab\"=626162. 4.2.1 is pure byte order (0x18 < 0x20 < 0x41 < "
            "0x42 < 0x61 < 0x62). 4.2.3 groups by length: 1 (20), 2 (1864, "
            "4161, 6161 in byte order), 3 (426162, 626162)."
        ),
    },
    # ------------------------------------------------------------------
    # Controls: both rules must agree.
    # ------------------------------------------------------------------
    {
        "id": "control_equal_length_ints",
        "category": "control",
        "description": "equal-length integer keys 1, 2, 3",
        "item": _map([(_int(1), _text("a")), (_int(2), _text("b")), (_int(3), _text("c"))]),
        "order_4_2_1": ["01", "02", "03"],
        "order_4_2_3": ["01", "02", "03"],
        "expected_4_2_1": "a3016161026162036163",
        "expected_4_2_3": "a3016161026162036163",
        "hand_derivation": "All keys are one byte; both rules reduce to byte order 01 < 02 < 03.",
    },
    {
        "id": "control_equal_length_text_tiebreak",
        "category": "control",
        "description": "equal-length text keys differing in the second byte",
        "item": _map([(_text("ab"), _int(0)), (_text("aa"), _int(1)), (_text("ac"), _int(2))]),
        "order_4_2_1": ["626161", "626162", "626163"],
        "order_4_2_3": ["626161", "626162", "626163"],
        "expected_4_2_1": "a3626161016261620062616302",
        "expected_4_2_3": "a3626161016261620062616302",
        "hand_derivation": (
            "Keys 62 61 61 / 62 61 62 / 62 61 63 all 3 bytes; the tie-break "
            "is the third byte 61 < 62 < 63. Values are 1, 0, 2."
        ),
    },
    {
        "id": "control_shorter_key_also_smaller",
        "category": "control",
        "description": "1 against 1000: the shorter key is also bytewise smaller",
        "item": _map([(_int(1), _int(0)), (_int(1000), _int(1))]),
        "order_4_2_1": ["01", "1903e8"],
        "order_4_2_3": ["01", "1903e8"],
        "expected_4_2_1": "a201001903e801",
        "expected_4_2_3": "a201001903e801",
        "hand_derivation": "01 is one byte and 0x01 < 0x19, so both rules agree.",
    },
    {
        "id": "control_single_pair",
        "category": "control",
        "description": "single-pair map: ordering is vacuous",
        "item": _map([(_int(100), _int(1))]),
        "order_4_2_1": ["1864"],
        "order_4_2_3": ["1864"],
        "expected_4_2_1": "a1186401",
        "expected_4_2_3": "a1186401",
        "hand_derivation": "One key; no comparison exists.",
    },
    {
        "id": "control_empty_map",
        "category": "control",
        "description": "empty map: ordering is vacuous",
        "item": _map([]),
        "order_4_2_1": [],
        "order_4_2_3": [],
        "expected_4_2_1": "a0",
        "expected_4_2_3": "a0",
        "hand_derivation": "No keys.",
    },
    # ------------------------------------------------------------------
    # Wider mixed map: four distinct encoded lengths and every major type
    # that is legal as a key in the basic generic data model.
    # ------------------------------------------------------------------
    {
        "id": "mixed_all_lengths",
        "category": "mixed",
        "description": "0, 100, 1000, \"a\", \"aa\", \"aaa\", false, -1, b\"\", \"\"",
        "item": _map([
            (_int(0), _int(0)),
            (_int(100), _int(1)),
            (_int(1000), _int(2)),
            (_text("a"), _int(3)),
            (_text("aa"), _int(4)),
            (_text("aaa"), _int(5)),
            (_bool(False), _int(6)),
            (_int(-1), _int(7)),
            (_bytes(b""), _int(8)),
            (_text(""), _int(9)),
        ]),
        "order_4_2_1": ["00", "1864", "1903e8", "20", "40", "60", "6161", "626161", "63616161", "f4"],
        "order_4_2_3": ["00", "20", "40", "60", "f4", "1864", "6161", "1903e8", "626161", "63616161"],
        "expected_4_2_1": "aa00001864011903e802200740086009616103626161046361616105f406",
        "expected_4_2_3": "aa0000200740086009f4061864016161031903e802626161046361616105",
        "hand_derivation": (
            "Encoded keys and values: 0=00/00, 100=1864/01, 1000=1903e8/02, "
            "\"a\"=6161/03, \"aa\"=626161/04, \"aaa\"=63616161/05, "
            "false=f4/06, -1=20/07, b\"\"=40/08, \"\"=60/09. "
            "4.2.1: 00,1864,1903e8,20,40,60,6161,626161,63616161,f4. "
            "4.2.3: 00,20,40,60,f4 then 1864,6161 then 1903e8,626161 then "
            "63616161."
        ),
    },
    {
        "id": "tag_key_vs_neg1",
        "category": "mixed",
        "description": "tag 1 around 0 (0xc100) against -1 and 100",
        "item": _map([
            (_tag(1, _int(0)), _int(0)),
            (_int(-1), _int(1)),
            (_int(100), _int(2)),
        ]),
        "order_4_2_1": ["1864", "20", "c100"],
        "order_4_2_3": ["20", "1864", "c100"],
        "expected_4_2_1": "a31864022001c10000",
        "expected_4_2_3": "a32001186402c10000",
        "hand_derivation": (
            "tag(1,0) encodes as c1 00 (2 bytes, first byte 0xc1). 4.2.1: "
            "0x18 < 0x20 < 0xc1. 4.2.3: 20 (1 byte), then 1864 and c100 "
            "(both 2 bytes, 0x18 < 0xc1)."
        ),
    },
    {
        "id": "boundary_int_widths",
        "category": "mixed",
        "description": "23/24 and -24/-25: the one-byte/two-byte width boundary",
        "item": _map([
            (_int(23), _int(0)),
            (_int(24), _int(1)),
            (_int(-24), _int(2)),
            (_int(-25), _int(3)),
        ]),
        "order_4_2_1": ["17", "1818", "37", "3818"],
        "order_4_2_3": ["17", "37", "1818", "3818"],
        "expected_4_2_1": "a417001818013702381803",
        "expected_4_2_3": "a417003702181801381803",
        "hand_derivation": (
            "23=17 (1 byte), 24=1818 (2), -24=37 (1), -25=3818 (2). 4.2.1: "
            "0x17 < 0x18 < 0x37 < 0x38. 4.2.3: 17, 37, then 1818, 3818."
        ),
    },
    {
        "id": "min_neg129_vs_1000",
        "category": "integer_window",
        "description": (
            "integer -129 (0x3880, 2 bytes) against 1000 (0x1903e8, 3 bytes); "
            "ciborium 0.2.2's CanonicalValue comparator is known to emit the "
            "4.2.1 order here"
        ),
        "item": _map([(_int(-129), _int(1)), (_int(1000), _int(0))]),
        "order_4_2_1": ["1903e8", "3880"],
        "order_4_2_3": ["3880", "1903e8"],
        "expected_4_2_1": "a21903e800388001",
        "expected_4_2_3": "a23880011903e800",
        "hand_derivation": (
            "-129: major type 1, argument -1-(-129) = 128 >= 24, so 38 80 "
            "(2 bytes). 1000: 19 03 e8 (3 bytes). 4.2.1 compares 0x19 < 0x38 "
            "so 1000 first; 4.2.3 compares lengths 3 > 2 so -129 first. "
            "The 2-byte width of -129 holds for the whole window "
            "-256..-129 (38 80 .. 38 ff) and -257 starts the 3-byte form "
            "(39 01 00)."
        ),
    },
    {
        "id": "control_reverse_ordered_ints",
        "category": "control",
        "description": (
            "equal-length integer keys presented in reverse order (3, 1, 2); "
            "a stable length-only sort would reproduce the input order"
        ),
        "item": _map([(_int(3), _int(0)), (_int(1), _int(1)), (_int(2), _int(2))]),
        "order_4_2_1": ["01", "02", "03"],
        "order_4_2_3": ["01", "02", "03"],
        "expected_4_2_1": "a3010102020300",
        "expected_4_2_3": "a3010102020300",
        "hand_derivation": (
            "Keys 03, 01, 02 are all one byte, so both rules reduce to byte "
            "order 01 < 02 < 03 with values 1, 2, 0. A stable sort by length "
            "alone would preserve the insertion order 03, 01, 02 and emit "
            "a3 0300 0101 0202, which this control rejects."
        ),
    },
]


RAW_VECTORS = [
    {
        "id": "raw_duplicate_key",
        "category": "malformed",
        "raw_hex": "a2186400186401",
        "expected_well_formed": True,
        "expected_ordering": "BOTH",
        "expected_duplicates": [[0, 1]],
        "expected_shape_violations": [],
        "note": (
            "Two entries with the same encoded key 18 64. Section 5.3.1 makes "
            "duplicate keys a basic-validity error for a generic decoder; "
            "Section 5.6 leaves the handling to the protocol. The byte string "
            "is well-formed and each ordering is satisfied because equal keys "
            "compare equal."
        ),
    },
    {
        "id": "raw_nonpreferred_key_0",
        "category": "malformed",
        "raw_hex": "a21864011b000000000000000000",
        "expected_well_formed": True,
        "expected_ordering": "BOTH",
        "expected_duplicates": [],
        "expected_shape_violations": ["integer 0 not in shortest form"],
        "note": (
            "Key 0 encoded in the 8-byte form 1b 00..00. This violates "
            "Section 4.2.1 bullet 1 (preferred serialization) but the key "
            "ordering is on the encoded bytes, so 18 64 (100) sorts before "
            "1b 00..00 under both rules. An encoder that sorted decoded "
            "values would emit 0 first and fail."
        ),
    },
    {
        "id": "raw_indefinite_map",
        "category": "malformed",
        "raw_hex": "bf1864002001ff",
        "expected_well_formed": True,
        "expected_ordering": "4.2.1_ONLY",
        "expected_duplicates": [],
        "expected_shape_violations": ["indefinite-length map"],
        "note": (
            "Indefinite-length map with keys 18 64 then 20. Section 4.2.1 "
            "bullet 2 forbids indefinite-length items, so this is not "
            "deterministically encoded even though its key order happens to "
            "be the 4.2.1 order."
        ),
    },
    {
        "id": "raw_length_first_order",
        "category": "malformed",
        "raw_hex": "a22001186400",
        "expected_well_formed": True,
        "expected_ordering": "4.2.3_ONLY",
        "expected_duplicates": [],
        "expected_shape_violations": [],
        "note": (
            "Keys -1 then 100: the section 4.2.3 order. Fully well-formed and "
            "preferred serialization; it violates only the 4.2.1 key order. "
            "A decoder must still deliver the same map as the 4.2.1 form."
        ),
    },
    {
        "id": "raw_invalid_utf8_key",
        "category": "malformed",
        "raw_hex": "a161ff00",
        "expected_well_formed": True,
        "expected_ordering": "BOTH_VACUOUS",
        "expected_duplicates": [],
        "expected_shape_violations": [],
        "note": (
            "Text-string key of length 1 containing byte 0xff, which is not "
            "valid UTF-8. Section 5.3.1 says a decoder might or might not "
            "verify UTF-8; syntactic well-formedness does not settle it. The "
            "byte scanner therefore reports it well-formed and records no "
            "ordering claim."
        ),
    },
    {
        "id": "raw_truncated_map",
        "category": "malformed",
        "raw_hex": "a2186400",
        "expected_well_formed": False,
        "expected_ordering": "MALFORMED",
        "expected_duplicates": None,
        "expected_shape_violations": [],
        "note": "Map header declares two pairs but only one key and value follow.",
    },
    {
        "id": "raw_two_byte_simple_below_32",
        "category": "malformed",
        "raw_hex": "a1f81400",
        "expected_well_formed": False,
        "expected_ordering": "MALFORMED",
        "expected_duplicates": None,
        "expected_shape_violations": [],
        "note": (
            "Key f8 14 is a two-byte simple value for 20. Section 3.3: an "
            "encoder MUST NOT issue two-byte sequences starting 0xf8 with a "
            "following byte below 0x20; such sequences are not well-formed."
        ),
    },
]


def ordering_vectors():
    return VECTORS


def raw_vectors():
    return RAW_VECTORS


def discriminating_ids():
    return [v["id"] for v in VECTORS if v["expected_4_2_1"] != v["expected_4_2_3"]]


def validate_corpus():
    """Enforce the three-derivation agreement for every vector.

    Returns a list of failures; an empty list means the corpus is verified.
    """
    failures = []
    for vector in VECTORS:
        expected_421 = bytes.fromhex(vector["expected_4_2_1"])
        expected_423 = bytes.fromhex(vector["expected_4_2_3"])

        # Derivation 2: parse the hand-typed bytes and read the key order.
        for rule, expected, order in (
            (rfc.RULE_421, expected_421, vector["order_4_2_1"]),
            (rfc.RULE_423, expected_423, vector["order_4_2_3"]),
        ):
            report = rfc.inspect(expected)
            if not report["well_formed"]:
                failures.append(f"{vector['id']}/{rule}: expected hex is not well-formed: {report['error']}")
                continue
            actual_order = report["maps"][0]["key_hex"] if report["maps"] else []
            if actual_order != order:
                failures.append(
                    f"{vector['id']}/{rule}: key order in expected hex {actual_order} != declared {order}"
                )
            if report["shape_violations"]:
                failures.append(
                    f"{vector['id']}/{rule}: expected hex has shape violations {report['shape_violations']}"
                )
            flag = report["satisfies_4_2_1_order"] if rule == rfc.RULE_421 else report["satisfies_4_2_3_order"]
            if not flag and len(order) >= 2:
                failures.append(f"{vector['id']}/{rule}: expected hex does not satisfy its own ordering")

        # Derivation 3: re-encode from the item model under each rule.
        for rule, expected in ((rfc.RULE_421, expected_421), (rfc.RULE_423, expected_423)):
            produced = rfc.encode_item_with_rule(vector["item"], rule)
            if produced != expected:
                failures.append(
                    f"{vector['id']}/{rule}: oracle produced {produced.hex()} != hand-derived {expected.hex()}"
                )

        # A discriminating vector must not satisfy the other rule.
        if expected_421 != expected_423:
            other = rfc.inspect(expected_421)
            if other["satisfies_4_2_3_order"]:
                failures.append(f"{vector['id']}: labelled discriminating but 4.2.1 bytes also satisfy 4.2.3")
            other = rfc.inspect(expected_423)
            if other["satisfies_4_2_1_order"]:
                failures.append(f"{vector['id']}: labelled discriminating but 4.2.3 bytes also satisfy 4.2.1")

    for vector in RAW_VECTORS:
        report = rfc.inspect(bytes.fromhex(vector["raw_hex"]))
        if report["well_formed"] != vector["expected_well_formed"]:
            failures.append(
                f"{vector['id']}: well_formed {report['well_formed']} != expected {vector['expected_well_formed']}"
            )
        if report["ordering"] != vector["expected_ordering"]:
            failures.append(
                f"{vector['id']}: ordering {report['ordering']} != expected {vector['expected_ordering']}"
            )
        if vector["expected_duplicates"] is not None:
            found = [
                [d["first"], d["again"]]
                for description in report["maps"]
                for d in description["duplicates"]
            ]
            if found != vector["expected_duplicates"]:
                failures.append(
                    f"{vector['id']}: duplicates {found} != expected {vector['expected_duplicates']}"
                )
        for violation in vector["expected_shape_violations"]:
            if violation not in report["shape_violations"]:
                failures.append(
                    f"{vector['id']}: missing shape violation {violation!r}; got {report['shape_violations']}"
                )
    return failures


def to_json():
    return {
        "ordering_vectors": VECTORS,
        "raw_vectors": RAW_VECTORS,
        "discriminating_ids": discriminating_ids(),
    }


def main():
    failures = validate_corpus()
    print(f"vectors: {len(VECTORS)} ordering, {len(RAW_VECTORS)} raw")
    print(f"discriminating: {len(discriminating_ids())} -> {', '.join(discriminating_ids())}")
    print(f"control (rules agree): {len(VECTORS) - len(discriminating_ids())}")
    if failures:
        print(f"CORPUS INVALID: {len(failures)} failure(s)")
        for failure in failures:
            print(f"  - {failure}")
        raise SystemExit(1)
    print("CORPUS VALID: hand-derived bytes, parser, and oracle agree on every vector")


if __name__ == "__main__":
    main()
