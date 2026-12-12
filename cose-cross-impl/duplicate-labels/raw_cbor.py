"""Duplicate-preserving CBOR encoder/decoder for the RFC 9052 §9 corpus.

Python's ``dict`` cannot represent a map with the same key twice, and every
CBOR library that decodes into ``dict`` collapses duplicates before an
application can see them.  Both the fixture generator and the fixture
verifier therefore use this module: it builds maps from an ordered list of
already-encoded key/value pairs (duplicates included) and decodes maps into
an ordered list of pairs instead of a dict.

The encoder emits definite lengths with minimum-length arguments, which is
what RFC 9052 §9 requires of the structures this corpus signs.  The decoder
is strict: indefinite lengths, non-minimal arguments and trailing bytes are
rejected rather than normalised, so a fixture cannot be silently reinterpreted.

Scope: only what the corpus needs -- major types 0-7, definite lengths,
tags, and full consumption of the input.  No floating-point formatting.
"""

from __future__ import annotations

from dataclasses import dataclass, field


class CborError(ValueError):
    """A CBOR item could not be parsed under the strict rules above."""


# ---------------------------------------------------------------- encoding


def _head(major: int, argument: int) -> bytes:
    if argument < 0:
        raise ValueError(f"negative argument {argument}")
    if argument < 24:
        return bytes([(major << 5) | argument])
    if argument < 256:
        return bytes([(major << 5) | 24, argument])
    if argument < 65536:
        return bytes([(major << 5) | 25]) + argument.to_bytes(2, "big")
    if argument < 2**32:
        return bytes([(major << 5) | 26]) + argument.to_bytes(4, "big")
    if argument < 2**64:
        return bytes([(major << 5) | 27]) + argument.to_bytes(8, "big")
    raise ValueError(f"argument {argument} does not fit in 64 bits")


def uint(n: int) -> bytes:
    if n < 0:
        raise ValueError("uint() requires a non-negative integer")
    return _head(0, n)


def nint(n: int) -> bytes:
    """Encode a negative integer n (CBOR value -1 - n)."""
    if n >= 0:
        raise ValueError("nint() requires a negative integer")
    return _head(1, -1 - n)


def int_(n: int) -> bytes:
    return uint(n) if n >= 0 else nint(n)


def bstr(data: bytes) -> bytes:
    return _head(2, len(data)) + data


def tstr(text: str) -> bytes:
    encoded = text.encode("utf-8")
    return _head(3, len(encoded)) + encoded


def array(items: list[bytes]) -> bytes:
    return _head(4, len(items)) + b"".join(items)


def map_pairs(pairs: list[tuple[bytes, bytes]]) -> bytes:
    """Encode a map from ordered encoded (key, value) pairs.

    The pair list is the map's length; two identical keys produce a map with
    two entries, which is the input RFC 9052 §9 forbids applications from
    parsing and processing.
    """
    return _head(5, len(pairs)) + b"".join(k + v for k, v in pairs)


def tag(number: int, content: bytes) -> bytes:
    return _head(6, number) + content


def raw_int(argument: int, width: int) -> bytes:
    """Encode an integer with a caller-chosen argument width (non-minimal).

    Used to build a label that is the *same value* as another label but a
    *different byte sequence*, so a duplicate detector that compares encoded
    bytes disagrees with one that compares decoded values.
    """
    if width not in (1, 2, 4, 8):
        raise ValueError("width must be 1, 2, 4 or 8")
    if argument >= 2 ** (8 * width):
        raise ValueError("argument does not fit in the requested width")
    additional = {1: 24, 2: 25, 4: 26, 8: 27}[width]
    return bytes([additional]) + argument.to_bytes(width, "big")


# ---------------------------------------------------------------- decoding


@dataclass
class Node:
    """A decoded CBOR item that keeps its raw bytes and, for maps, its pairs."""

    kind: str
    raw: bytes
    value: object = None
    items: list[Node] = field(default_factory=list)
    pairs: list[tuple[Node, Node]] = field(default_factory=list)
    tag: int | None = None

    def render(self) -> str:
        """Diagnostic rendering that preserves duplicates and label types."""
        if self.kind in ("uint", "nint"):
            return str(self.value)
        if self.kind == "tstr":
            return f'"{self.value}"'
        if self.kind == "bstr":
            return "h'" + self.value.hex() + "'"
        if self.kind == "array":
            return "[" + ",".join(item.render() for item in self.items) + "]"
        if self.kind == "map":
            return "{" + ",".join(f"{k.render()}:{v.render()}" for k, v in self.pairs) + "}"
        if self.kind == "tag":
            return f"{self.tag}(" + self.items[0].render() + ")"
        return f"<{self.kind}:{self.raw.hex()}>"


class _Reader:
    def __init__(self, data: bytes):
        self.data = data
        self.pos = 0

    def take(self, count: int) -> bytes:
        if self.pos + count > len(self.data):
            remaining = len(self.data) - self.pos
            raise CborError(
                f"truncated: want {count} bytes at offset {self.pos}, have {remaining}"
            )
        chunk = self.data[self.pos : self.pos + count]
        self.pos += count
        return chunk

    def read_argument(self, additional: int) -> int:
        if additional < 24:
            return additional
        widths = {24: 1, 25: 2, 26: 4, 27: 8}
        if additional not in widths:
            raise CborError(f"indefinite or reserved additional info {additional} at {self.pos}")
        width = widths[additional]
        return int.from_bytes(self.take(width), "big")

    def item(self) -> Node:
        start = self.pos
        initial = self.take(1)[0]
        major, additional = initial >> 5, initial & 0x1F

        if major == 7:
            if additional == 20:
                return Node("simple", self.data[start : self.pos], False)
            if additional == 21:
                return Node("simple", self.data[start : self.pos], True)
            if additional == 22:
                return Node("simple", self.data[start : self.pos], None)
            raise CborError(f"unsupported simple/float value at {start}")

        argument = self.read_argument(additional)

        if major == 0:
            return Node("uint", self.data[start : self.pos], argument)
        if major == 1:
            return Node("nint", self.data[start : self.pos], -1 - argument)
        if major == 2:
            body = self.take(argument)
            return Node("bstr", self.data[start : self.pos], body)
        if major == 3:
            body = self.take(argument)
            try:
                text = body.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise CborError(f"invalid UTF-8 in tstr at {start}: {exc}") from exc
            return Node("tstr", self.data[start : self.pos], text)
        if major == 4:
            items = [self.item() for _ in range(argument)]
            return Node("array", self.data[start : self.pos], None, items=items)
        if major == 5:
            pairs = [(self.item(), self.item()) for _ in range(argument)]
            return Node("map", self.data[start : self.pos], None, pairs=pairs)
        if major == 6:
            content = self.item()
            return Node("tag", self.data[start : self.pos], None, items=[content], tag=argument)
        raise CborError(f"unsupported major type {major} at {start}")


def parse(data: bytes) -> Node:
    """Parse exactly one CBOR item; trailing bytes are an error."""
    reader = _Reader(data)
    node = reader.item()
    if reader.pos != len(data):
        trailing = len(data) - reader.pos
        raise CborError(f"{trailing} trailing byte(s) after item at offset {reader.pos}")
    return node


def parse_bstr_content(node: Node) -> bytes:
    """Return the bytes inside a bstr node."""
    if node.kind != "bstr":
        raise CborError(f"expected bstr, got {node.kind}")
    return node.value


def map_entries(node: Node) -> list[tuple[str, str]]:
    """Render a map node's entries in wire order, duplicates preserved."""
    if node.kind != "map":
        raise CborError(f"expected map, got {node.kind}")
    return [(key.render(), value.render()) for key, value in node.pairs]


def map_label_kinds(node: Node) -> list[str]:
    return [key.kind for key, _ in node.pairs]
