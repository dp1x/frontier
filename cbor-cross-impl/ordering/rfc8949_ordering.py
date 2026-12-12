"""Independent RFC 8949 map-key ordering oracles (rules 4.2.1 and 4.2.3).

DERIVATION CONSTRAINT
---------------------
This module is derived from the RFC 8949 text and the Python standard
library only.  It does not import, read, copy or call
``cbor-cross-impl/oracle/cbor_oracle.py`` or any CBOR library, so that
agreement between the two Frontier oracles is evidence rather than
self-agreement.  Source text used (fetched 2026-11-25):

    https://www.rfc-editor.org/rfc/rfc8949.txt
    185226 bytes, sha256 f1164a5b31a39350ad46abe29b83575eb933ca6c45366989c118b6b1058a214a

Normative sentences implemented
-------------------------------
Section 4.2.1, third bullet:

    "The keys in every map MUST be sorted in the bytewise lexicographic
     order of their deterministic encodings."

Section 4.2.3, numbered items:

    "1.  If two keys have different lengths, the shorter one sorts
         earlier;
     2.  If two keys have the same length, the one with the lower value in
         (bytewise) lexical order sorts earlier."

Section 4.2 states that a protocol is free to define what "deterministic
format" means; 4.2.1 and 4.2.3 are alternative bases, not a single
universal requirement.  Nothing here classifies a library as wrong for
choosing either rule.

THREE INDEPENDENT DERIVATIONS OF EACH EXPECTED ORDER
----------------------------------------------------
1. ``cmp_lex`` / ``cmp_length_first``: hand-written byte comparators,
   no reliance on Python's comparison of ``bytes`` objects.
2. ``insertion_sort``: hand-written stable sort driven by those
   comparators.
3. ``sorted`` with Python's native ``bytes`` ordering, used only as a
   cross-check and never as the primary path.

The encoded bytes themselves are assembled by ``encode_head`` /
``encode_item``, which re-derive the head layout from RFC 8949 Section
3.1 rather than calling into the older oracle.
"""

from __future__ import annotations

import math
import struct

RULE_421 = "4.2.1"
RULE_423 = "4.2.3"

MAJOR_UINT = 0
MAJOR_NINT = 1
MAJOR_BSTR = 2
MAJOR_TSTR = 3
MAJOR_ARRAY = 4
MAJOR_MAP = 5
MAJOR_TAG = 6
MAJOR_SIMPLE = 7


class OrderingError(Exception):
    """Raised when an item cannot be encoded or a byte string cannot be parsed."""


# ---------------------------------------------------------------------------
# Encoding (RFC 8949 Section 3)
# ---------------------------------------------------------------------------

def encode_head(major: int, argument: int) -> bytes:
    """Encode a head for ``major`` with ``argument`` in preferred form.

    RFC 8949 Section 3.1: the five low bits of the initial byte are the
    "additional information"; 0..23 carry the argument inline, 24..27
    select a 1/2/4/8-byte big-endian argument.  Preferred serialization
    (Section 4.2.1, first bullet) forbids a wider form than necessary, so
    this function always emits the narrowest one.
    """
    if argument < 0:
        raise OrderingError("head argument must be non-negative")
    if argument < 24:
        return bytes([(major << 5) | argument])
    if argument < 1 << 8:
        return bytes([(major << 5) | 24, argument])
    if argument < 1 << 16:
        return bytes([(major << 5) | 25]) + argument.to_bytes(2, "big")
    if argument < 1 << 32:
        return bytes([(major << 5) | 26]) + argument.to_bytes(4, "big")
    if argument < 1 << 64:
        return bytes([(major << 5) | 27]) + argument.to_bytes(8, "big")
    raise OrderingError("argument exceeds 2^64-1")


def encode_float(value: float) -> bytes:
    """Shortest of binary16/binary32/binary64 that preserves the value.

    RFC 8949 Section 4.2.1, first bullet: "Floating-point values also MUST
    use the shortest form that preserves the value".  NaN uses the
    canonical encoding 0xf97e00 (Section 3.3).
    """
    if math.isnan(value):
        return bytes([0xF9, 0x7E, 0x00])
    if value == 0.0 and math.copysign(1.0, value) < 0:
        return bytes([0xF9, 0x80, 0x00])
    for additional, fmt in ((25, ">e"), (26, ">f"), (27, ">d")):
        try:
            packed = struct.pack(fmt, value)
        except (OverflowError, struct.error):
            continue
        if struct.unpack(fmt, packed)[0] == value:
            return bytes([(MAJOR_SIMPLE << 5) | additional]) + packed
    raise OrderingError(f"cannot encode float {value!r}")


def encode_item(item) -> bytes:
    """Encode one item in preferred serialization.

    Item model (a tagged tuple, so map key order and duplicate keys are
    explicit and independent of Python dict semantics):

        ("uint", n) / ("nint", n)      n >= 0 for both, nint value is -1-n
        ("int", i)                     convenience for either sign
        ("bstr", bytes) / ("tstr", str)
        ("array", [item, ...])
        ("map", [(key, value), ...])   pairs kept in the given order
        ("tag", number, item)
        ("bool", True|False) / ("null",) / ("undefined",)
        ("float", x) / ("simple", 0..255)
    """
    kind = item[0]
    if kind == "uint":
        return encode_head(MAJOR_UINT, item[1])
    if kind == "nint":
        return encode_head(MAJOR_NINT, item[1])
    if kind == "int":
        value = item[1]
        return encode_head(MAJOR_UINT, value) if value >= 0 else encode_head(MAJOR_NINT, -1 - value)
    if kind == "bstr":
        payload = bytes(item[1])
        return encode_head(MAJOR_BSTR, len(payload)) + payload
    if kind == "tstr":
        payload = item[1].encode("utf-8")
        return encode_head(MAJOR_TSTR, len(payload)) + payload
    if kind == "array":
        items = item[1]
        return encode_head(MAJOR_ARRAY, len(items)) + b"".join(encode_item(i) for i in items)
    if kind == "map":
        pairs = item[1]
        return encode_head(MAJOR_MAP, len(pairs)) + b"".join(
            encode_item(k) + encode_item(v) for k, v in pairs
        )
    if kind == "tag":
        return encode_head(MAJOR_TAG, item[1]) + encode_item(item[2])
    if kind == "bool":
        return bytes([0xF5 if item[1] else 0xF4])
    if kind == "null":
        return bytes([0xF6])
    if kind == "undefined":
        return bytes([0xF7])
    if kind == "float":
        return encode_float(item[1])
    if kind == "simple":
        value = item[1]
        if value < 24:
            return bytes([(MAJOR_SIMPLE << 5) | value])
        if value < 256:
            return bytes([(MAJOR_SIMPLE << 5) | 24, value])
        raise OrderingError("simple value must be < 256")
    raise OrderingError(f"unknown item kind {kind!r}")


# ---------------------------------------------------------------------------
# Comparators (hand-written; do not use Python bytes ordering)
# ---------------------------------------------------------------------------

def cmp_lex(left: bytes, right: bytes) -> int:
    """RFC 8949 Section 4.2.1 bytewise lexicographic comparison.

    Byte by byte from the start; the first differing byte decides.  A
    proper prefix would sort first, which the RFC notes cannot happen for
    two well-formed encoded keys, but the case is defined so the order is
    total.
    """
    limit = len(left) if len(left) < len(right) else len(right)
    for index in range(limit):
        a = left[index]
        b = right[index]
        if a != b:
            return -1 if a < b else 1
    if len(left) == len(right):
        return 0
    return -1 if len(left) < len(right) else 1


def cmp_length_first(left: bytes, right: bytes) -> int:
    """RFC 8949 Section 4.2.3: length first, then bytewise lexicographic."""
    if len(left) != len(right):
        return -1 if len(left) < len(right) else 1
    return cmp_lex(left, right)


def insertion_sort(values, compare):
    """Stable insertion sort.  Hand-written so the order does not depend on
    Python's ``sorted`` or on the ordering of ``bytes`` objects."""
    result = []
    for value in values:
        position = len(result)
        while position > 0 and compare(result[position - 1], value) > 0:
            position -= 1
        result.insert(position, value)
    return result


def order_key_bytes(encoded_keys, rule: str):
    """Return ``encoded_keys`` in the requested rule's order.

    Primary path is ``insertion_sort`` with the hand-written comparator.
    ``sorted`` is computed alongside and any disagreement raises, so the
    cross-check is enforced rather than advisory.
    """
    if rule == RULE_421:
        compare = cmp_lex
        cross = sorted(encoded_keys)
    elif rule == RULE_423:
        compare = cmp_length_first
        cross = sorted(encoded_keys, key=lambda k: (len(k), k))
    else:
        raise OrderingError(f"unknown rule {rule!r}")
    primary = insertion_sort(encoded_keys, compare)
    if primary != cross:
        raise OrderingError(f"comparator cross-check failed for rule {rule}")
    return primary


def encode_item_with_rule(item, rule: str) -> bytes:
    """Encode ``item`` applying ``rule`` to every map at every depth."""
    kind = item[0]
    if kind == "map":
        pairs = [(encode_item_with_rule(k, rule), encode_item_with_rule(v, rule))
                 for k, v in item[1]]
        ordered = order_key_bytes([k for k, _ in pairs], rule)
        by_key = {}
        for key_bytes, value_bytes in pairs:
            by_key.setdefault(key_bytes, []).append(value_bytes)
        body = b"".join(key + by_key[key].pop(0) for key in ordered)
        return encode_head(MAJOR_MAP, len(pairs)) + body
    if kind == "array":
        return encode_head(MAJOR_ARRAY, len(item[1])) + b"".join(
            encode_item_with_rule(i, rule) for i in item[1]
        )
    if kind == "tag":
        return encode_head(MAJOR_TAG, item[1]) + encode_item_with_rule(item[2], rule)
    return encode_item(item)


# ---------------------------------------------------------------------------
# Byte-level inspection (independent of the encoder path)
# ---------------------------------------------------------------------------

def read_head(data: bytes, pos: int):
    """Return ``(major, additional, argument, next_pos)`` for one head."""
    if pos >= len(data):
        raise OrderingError("truncated head")
    initial = data[pos]
    major = initial >> 5
    additional = initial & 0x1F
    pos += 1
    if additional < 24:
        return major, additional, additional, pos
    if additional == 24:
        if pos + 1 > len(data):
            raise OrderingError("truncated 1-byte argument")
        return major, additional, data[pos], pos + 1
    if additional == 25:
        if pos + 2 > len(data):
            raise OrderingError("truncated 2-byte argument")
        return major, additional, int.from_bytes(data[pos:pos + 2], "big"), pos + 2
    if additional == 26:
        if pos + 4 > len(data):
            raise OrderingError("truncated 4-byte argument")
        return major, additional, int.from_bytes(data[pos:pos + 4], "big"), pos + 4
    if additional == 27:
        if pos + 8 > len(data):
            raise OrderingError("truncated 8-byte argument")
        return major, additional, int.from_bytes(data[pos:pos + 8], "big"), pos + 8
    if additional == 31:
        return major, additional, None, pos
    raise OrderingError(f"reserved additional information {additional}")


def scan(data: bytes, pos: int, maps: list, shape: list) -> int:
    """Scan one item, collecting map key spans and shape violations."""
    major, additional, argument, pos = read_head(data, pos)

    if major in (MAJOR_UINT, MAJOR_NINT):
        if additional == 31:
            raise OrderingError("indefinite-length integer")
        _check_shortest(shape, major, additional, argument, "integer")
        return pos

    if major in (MAJOR_BSTR, MAJOR_TSTR):
        if additional == 31:
            shape.append(f"indefinite-length {'byte' if major == MAJOR_BSTR else 'text'} string")
            while True:
                if pos >= len(data):
                    raise OrderingError("unterminated indefinite-length string")
                if data[pos] == 0xFF:
                    return pos + 1
                chunk_major, chunk_additional, chunk_argument, pos = read_head(data, pos)
                if chunk_major != major:
                    raise OrderingError("chunk major type mismatch")
                if chunk_additional == 31:
                    raise OrderingError("nested indefinite-length chunk")
                pos += chunk_argument
                if pos > len(data):
                    raise OrderingError("chunk overruns input")
        _check_shortest(shape, major, additional, argument, "string length")
        pos += argument
        if pos > len(data):
            raise OrderingError("string overruns input")
        return pos

    if major == MAJOR_ARRAY:
        if additional == 31:
            shape.append("indefinite-length array")
            while True:
                if pos >= len(data):
                    raise OrderingError("unterminated indefinite-length array")
                if data[pos] == 0xFF:
                    return pos + 1
                pos = scan(data, pos, maps, shape)
        _check_shortest(shape, major, additional, argument, "array length")
        for _ in range(argument):
            pos = scan(data, pos, maps, shape)
        return pos

    if major == MAJOR_MAP:
        spans = []
        if additional == 31:
            shape.append("indefinite-length map")
            while True:
                if pos >= len(data):
                    raise OrderingError("unterminated indefinite-length map")
                if data[pos] == 0xFF:
                    maps.insert(0, spans)
                    return pos + 1
                key_start = pos
                pos = scan(data, pos, maps, shape)
                spans.append((key_start, pos))
                pos = scan(data, pos, maps, shape)
        _check_shortest(shape, major, additional, argument, "map length")
        for _ in range(argument):
            key_start = pos
            pos = scan(data, pos, maps, shape)
            spans.append((key_start, pos))
            pos = scan(data, pos, maps, shape)
        # Pre-order: the outer map is inserted after its children are scanned,
        # so index 0 is always the outermost map of the item.
        maps.insert(0, spans)
        return pos

    if major == MAJOR_TAG:
        if additional == 31:
            raise OrderingError("indefinite-length tag")
        _check_shortest(shape, major, additional, argument, "tag number")
        return scan(data, pos, maps, shape)

    # major 7: simple values and floats
    if additional == 31:
        raise OrderingError("break outside an indefinite-length item")
    if additional == 24:
        if pos + 1 > len(data):
            raise OrderingError("truncated simple value")
        value = data[pos]
        # RFC 8949 Section 3.3: "An encoder MUST NOT issue two-byte sequences
        # that start with 0xf8 ... and continue with a byte less than 0x20".
        if value < 32:
            raise OrderingError(f"not well-formed: two-byte simple value {value}")
        return pos + 1
    if additional in (25, 26, 27):
        width = {25: 2, 26: 4, 27: 8}[additional]
        if pos + width > len(data):
            raise OrderingError("truncated float")
        _check_float_shortest(shape, additional, data[pos:pos + width])
        return pos + width
    return pos


def _check_shortest(shape: list, major: int, additional: int, argument: int, what: str) -> None:
    if additional == 24 and argument < 24:
        shape.append(f"{what} {argument} not in shortest form")
    elif additional == 25 and argument < 1 << 8:
        shape.append(f"{what} {argument} not in shortest form")
    elif additional == 26 and argument < 1 << 16:
        shape.append(f"{what} {argument} not in shortest form")
    elif additional == 27 and argument < 1 << 32:
        shape.append(f"{what} {argument} not in shortest form")


def _check_float_shortest(shape: list, additional: int, payload: bytes) -> None:
    if additional == 27:
        value = struct.unpack(">d", payload)[0]
        if not math.isnan(value) and struct.unpack(">f", struct.pack(">f", value))[0] == value:
            shape.append("float not in shortest form (fits binary32)")
    elif additional == 26:
        value = struct.unpack(">f", payload)[0]
        try:
            if struct.unpack(">e", struct.pack(">e", value))[0] == value:
                shape.append("float not in shortest form (fits binary16)")
        except (OverflowError, struct.error):
            pass
    elif additional == 25:
        # A two-byte NaN other than 0xf97e00 is not a Section 4.2.1 violation;
        # Section 4.2.2 calls the single NaN encoding a preference.
        return


def inspect(data: bytes) -> dict:
    """Describe the map-key ordering and deterministic-shape of ``data``.

    The result separates three questions that are often conflated:
      * is the byte string well-formed at all;
      * does every map satisfy rule 4.2.1 / rule 4.2.3 key ordering;
      * does the item also satisfy the non-ordering core requirements
        (preferred serialization, no indefinite lengths).
    """
    maps: list = []
    shape: list = []
    try:
        end = scan(data, 0, maps, shape)
        if end != len(data):
            raise OrderingError(f"trailing bytes after item: {len(data) - end}")
        well_formed = True
        error = None
    except (OrderingError, IndexError) as exc:
        return {
            "well_formed": False,
            "error": f"{type(exc).__name__}: {exc}",
            "maps": [],
            "shape_violations": shape,
            "ordering": "MALFORMED",
            "satisfies_4_2_1_order": False,
            "satisfies_4_2_3_order": False,
            "has_map": False,
        }

    descriptions = []
    all_421 = True
    all_423 = True
    for index, spans in enumerate(maps):
        keys = [data[start:end_] for start, end_ in spans]
        violations_421 = []
        violations_423 = []
        for position in range(1, len(keys)):
            previous, current = keys[position - 1], keys[position]
            if cmp_lex(previous, current) > 0:
                violations_421.append(position)
            if cmp_length_first(previous, current) > 0:
                violations_423.append(position)
        duplicates = []
        seen = {}
        for position, key in enumerate(keys):
            if key in seen:
                duplicates.append({"first": seen[key], "again": position})
            else:
                seen[key] = position
        descriptions.append({
            "map_index": index,
            "key_count": len(keys),
            "key_hex": [k.hex() for k in keys],
            "satisfies_4_2_1": not violations_421,
            "satisfies_4_2_3": not violations_423,
            "violations_4_2_1_at": violations_421,
            "violations_4_2_3_at": violations_423,
            "duplicates": duplicates,
            "vacuous": len(keys) < 2,
        })
        if len(keys) >= 2:
            all_421 = all_421 and not violations_421
            all_423 = all_423 and not violations_423

    if not maps:
        ordering = "NO_MAP"
    elif all(d["vacuous"] for d in descriptions):
        ordering = "BOTH_VACUOUS"
    elif all_421 and all_423:
        ordering = "BOTH"
    elif all_421:
        ordering = "4.2.1_ONLY"
    elif all_423:
        ordering = "4.2.3_ONLY"
    else:
        ordering = "NEITHER"

    return {
        "well_formed": well_formed,
        "error": error,
        "maps": descriptions,
        "shape_violations": shape,
        "ordering": ordering,
        "satisfies_4_2_1_order": all_421 and bool(maps) and not all(d["vacuous"] for d in descriptions),
        "satisfies_4_2_3_order": all_423 and bool(maps) and not all(d["vacuous"] for d in descriptions),
        "has_map": bool(maps),
    }
