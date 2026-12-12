"""Located checks that must run before an artifact is loaded.

``yaml.safe_load`` accepts a mapping that repeats a key and silently keeps the
last value.  That is how ``msn-2026-0023`` carried a real ``terminal_reason``
near the top and a second ``terminal_reason: null`` lower down: every consumer
saw ``None`` and nothing reported a problem.  Duplicate keys are therefore an
error with a path and a line, not a parser quirk.

Keys are compared by the value the YAML resolver gives them, not by raw
spelling.  ``yes``/``true``, ``1``/``0x1`` and ``~``/``null`` each resolve to
one value and are duplicates; ``1`` and ``!!str 1`` resolve to different
values and are not.  Complex (collection) keys are walked but not compared.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import yaml

# The prose fields a baseline entry must carry.  A baseline entry is matched by
# ``(file, path, key)`` and limited by an integer ``count``; line numbers move
# when an artifact is edited, so they are deliberately absent.
BASELINE_FIELDS = ("file", "path", "key", "reason")

BaselineEntry = tuple[str, str, str]

# Sentinel for a mapping key that is not a scalar (a sequence or mapping key).
_COMPLEX_KEY = object()


class BaselineError(ValueError):
    """The duplicate-key baseline is missing, unparseable or malformed."""


@dataclass(frozen=True)
class DuplicateKey:
    """One repeated key inside one YAML mapping."""

    path: str
    key: str
    line: int
    first_line: int
    first_key: str | None = None

    def message(self) -> str:
        first = f"line {self.first_line}"
        if self.first_key is not None and self.first_key != self.key:
            first += f" as {self.first_key!r}"
        return (
            f"duplicate mapping key {self.key!r} at path {self.path!r} "
            f"(line {self.line}, first defined at {first})"
        )


def _key_text(node: yaml.Node) -> str | None:
    """The raw spelling of a scalar key, or None if the key is not scalar."""
    if isinstance(node, yaml.ScalarNode):
        return str(node.value)
    return None


def _key_identity(node: yaml.Node, loader: yaml.SafeLoader) -> object:
    """The loader-resolved identity of a scalar key, or ``_COMPLEX_KEY``.

    Comparing raw spelling misses keys the resolver collapses and reports keys
    that only spell the same.  Constructing the key yields the value
    ``safe_load`` would use as the dict key, so ``yes`` and ``true`` collide
    while ``1`` and ``!!str 1`` do not.
    """
    if not isinstance(node, yaml.ScalarNode):
        return _COMPLEX_KEY
    try:
        value = loader.construct_object(node)
        hash(value)
    except (yaml.YAMLError, TypeError):
        return ("spelling", str(node.value))
    return value


def _walk(
    node: yaml.Node,
    path: str,
    found: list[DuplicateKey],
    seen: set[int],
    loader: yaml.SafeLoader,
) -> None:
    if id(node) in seen:
        # Anchors can share or even cycle a node; report each node once.
        return
    seen.add(id(node))
    if isinstance(node, yaml.MappingNode):
        first: dict[object, tuple[int, str]] = {}
        for key_node, value_node in node.value:
            raw = _key_text(key_node)
            if raw is None:
                child = path
            elif path:
                child = f"{path}.{raw}"
            else:
                child = raw
            identity = _key_identity(key_node, loader)
            if identity is not _COMPLEX_KEY:
                line = key_node.start_mark.line + 1
                if identity in first:
                    first_line, first_raw = first[identity]
                    found.append(
                        DuplicateKey(
                            path=child,
                            key=raw,
                            line=line,
                            first_line=first_line,
                            first_key=first_raw,
                        )
                    )
                else:
                    first[identity] = (line, raw)
            _walk(value_node, child, found, seen, loader)
    elif isinstance(node, yaml.SequenceNode):
        for index, item in enumerate(node.value):
            _walk(item, f"{path}[{index}]", found, seen, loader)


def find_duplicate_keys(text: str) -> list[DuplicateKey]:
    """Every repeated scalar key in every mapping of every document in ``text``.

    Keys are compared by resolved value (see module docstring).  Parse errors
    yield an empty list: the caller's YAML load reports those with a better
    message, and a document that cannot be parsed has no mappings to compare.
    Line numbers are 1-based.
    """
    loader = yaml.SafeLoader(text)
    try:
        nodes: list[yaml.Node | None] = []
        while loader.check_node():
            nodes.append(loader.get_node())
    except yaml.YAMLError:
        loader.dispose()
        return []
    found: list[DuplicateKey] = []
    try:
        for node in nodes:
            if node is not None:
                _walk(node, "", found, set(), loader)
    finally:
        loader.dispose()
    return found


def load_duplicate_baseline(path: Path) -> dict[BaselineEntry, int]:
    """Read the pinned duplicate-key baseline from ``path``.

    Each entry pins ``(file, path, key)`` and the expected ``count`` of
    occurrences at that path (normally 1).  Any defect -- unreadable file,
    invalid YAML, a repeated key in the baseline itself, wrong shape, missing
    field, repeated entry -- raises :class:`BaselineError`.  There is
    deliberately no "empty on error" path: a baseline that cannot be read must
    stop the linter, not silently turn the duplicate gate off.
    """
    path = Path(path)
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise BaselineError(f"cannot read duplicate-key baseline {path}: {exc}") from exc
    try:
        doc = yaml.safe_load(text)
    except yaml.YAMLError as exc:
        raise BaselineError(
            f"duplicate-key baseline {path} is not valid YAML: {exc}"
        ) from exc
    repeated = find_duplicate_keys(text)
    if repeated:
        raise BaselineError(
            f"duplicate-key baseline {path} repeats a mapping key: "
            f"{repeated[0].message()}"
        )
    if not isinstance(doc, dict) or not isinstance(doc.get("baseline"), list):
        raise BaselineError(
            f"duplicate-key baseline {path} must be a mapping with a 'baseline' list"
        )
    entries: dict[BaselineEntry, int] = {}
    for index, raw in enumerate(doc["baseline"]):
        where = f"{path}: baseline[{index}]"
        if not isinstance(raw, dict):
            raise BaselineError(f"{where} must be a mapping")
        missing = [
            name
            for name in BASELINE_FIELDS
            if not isinstance(raw.get(name), str) or not raw[name].strip()
        ]
        if missing:
            raise BaselineError(
                f"{where} requires non-empty string field(s): {', '.join(missing)}"
            )
        count = raw.get("count")
        if not isinstance(count, int) or isinstance(count, bool) or count < 1:
            raise BaselineError(
                f"{where} requires a positive integer 'count' (found {count!r})"
            )
        entry = (raw["file"].replace("\\", "/"), raw["path"], raw["key"])
        if entry in entries:
            raise BaselineError(
                f"{where} repeats the entry for {entry[0]} at path {entry[1]!r}"
            )
        entries[entry] = count
    return entries
