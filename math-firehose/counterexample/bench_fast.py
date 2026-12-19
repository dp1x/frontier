"""Cross-check the compiled ``cex_fast`` Erdos #64 checker (stdlib only).

``cex_fast.cpp`` is the fast uint64-bitmask checker; this script is the slow
Python ground truth it is validated against in CI, plus a small aggregator for
its JSON summary lines. No compiler or nauty is needed here.

Modes
-----
``--graphs FILE``
    Decode a graph6 stream (nauty column-major order) and print
    ``<graph6> <0|1>`` per graph: 1 when the Erdos #64 predicate holds,
    0 when the graph is a witness. This is the expected output of
    ``cex_fast --check`` and is written to compare against it.
``--compare FAST_OUT EXPECTED``
    Diff ``cex_fast --check`` output against the Python ground truth;
    exit status 1 on any mismatch (order included).
``--parse-summary JSON``
    Aggregate several newline-delimited ``cex_fast`` JSON summary objects
    (one per shard): total graphs, witnesses, elapsed time and graphs/s.
    Duplicate shard ids are reported on stderr.
``--self-test``
    Assert decode/encode round trips and predicate consistency on tiny
    graphs, including nauty's documented ``DQc`` example.

Usage
-----
    geng -q -c -f -d3 12 > g12.g6
    python bench_fast.py --graphs g12.g6 > expected.txt
    cex_fast --n 12 --check < g12.g6 > fast.txt
    python bench_fast.py --compare fast.txt expected.txt
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

# Make the counterexample package importable when run as a script.
_HERE = Path(__file__).resolve().parent
_PARENT = _HERE.parent
if str(_PARENT) not in sys.path:
    sys.path.insert(0, str(_PARENT))

from counterexample.cex_sweep import decode_graph6  # noqa: E402
from counterexample.predicates import (  # noqa: E402
    Erdos64Predicate,
    graph_cycle_lengths,
    graph_min_degree,
)

__all__ = [
    "compare_outputs",
    "encode_graph6",
    "expected_output",
    "main",
    "parse_summary",
    "self_test",
]


# ---------------------------------------------------------------------------
# graph6 encoding (decoding lives in cex_sweep.decode_graph6)
# ---------------------------------------------------------------------------

def encode_graph6(n: int, edges) -> str:
    """Encode ``(n, edges)`` as a graph6 string (nauty column-major order).

    Only the single-byte header (``n <= 62``) is supported, matching
    ``decode_graph6``; multi-byte headers are out of scope here.
    """
    if not 0 <= n <= 62:
        raise ValueError(f"graph6 n must be 0..62 for this encoder, got {n}")
    edge_set = set()
    for a, b in edges:
        a, b = int(a), int(b)
        if a == b:
            raise ValueError(f"loop edge {(a, b)!r} is not a simple-graph edge")
        a, b = min(a, b), max(a, b)
        if not (0 <= a < b < n):
            raise ValueError(f"edge {(a, b)!r} outside vertices 0..{n - 1}")
        edge_set.add((a, b))

    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in edge_set else 0)
    while len(bits) % 6:
        bits.append(0)

    chars = [chr(n + 63)]
    for offset in range(0, len(bits), 6):
        value = 0
        for bit in bits[offset:offset + 6]:
            value = (value << 1) | bit
        chars.append(chr(value + 63))
    return "".join(chars)


# ---------------------------------------------------------------------------
# --graphs: Python ground truth for cex_fast --check
# ---------------------------------------------------------------------------

def expected_output(lines, expected_n: int | None = None) -> list[str]:
    """``<graph6> <0|1>`` lines for a graph6 stream, in input order.

    Mirrors ``cex_fast``'s stream handling: blank lines and ``>`` comment
    lines are skipped, undecodable lines are skipped with a warning, and
    ``expected_n`` (like ``cex_fast --n``) drops graphs of another order.
    """
    output = []
    predicates: dict[int, Erdos64Predicate] = {}
    for lineno, raw in enumerate(lines, 1):
        line = raw.strip()
        if not line or line.startswith(">"):
            continue
        try:
            n, edges = decode_graph6(line)
        except ValueError as exc:
            print(
                f"bench_fast: warning: skipping graph6 at line {lineno}: {exc}",
                file=sys.stderr,
            )
            continue
        if expected_n is not None and n != expected_n:
            continue
        predicate = predicates.get(n)
        if predicate is None:
            predicate = predicates[n] = Erdos64Predicate(n)
        holds = predicate.holds((n, edges))
        output.append(f"{line} {1 if holds else 0}")
    return output


# ---------------------------------------------------------------------------
# --compare: diff cex_fast --check output against the ground truth
# ---------------------------------------------------------------------------

def _split_check_line(line: str):
    """``(graph6, 0|1)`` for a check line, else None (malformed)."""
    parts = line.split()
    if len(parts) != 2 or parts[1] not in ("0", "1"):
        return None
    return parts[0], int(parts[1])


def compare_outputs(fast_lines, expected_lines, max_report: int = 20) -> list[str]:
    """Human-readable mismatches between fast and expected check output.

    Comparison is positional: a reordered stream counts as a mismatch. An
    empty list means the outputs agree (blank lines ignored on both sides).
    """
    fast = [(i + 1, line.strip()) for i, line in enumerate(fast_lines)
            if line.strip()]
    expected = [(i + 1, line.strip()) for i, line in enumerate(expected_lines)
                if line.strip()]

    problems: list[str] = []
    total = 0

    def report(message: str) -> None:
        nonlocal total
        total += 1
        if len(problems) < max_report:
            problems.append(message)

    for index in range(max(len(fast), len(expected))):
        if index >= len(expected):
            lineno, line = fast[index]
            report(f"fast line {lineno}: unexpected extra line {line!r}")
            continue
        if index >= len(fast):
            lineno, line = expected[index]
            report(f"expected line {lineno}: missing from fast output: {line!r}")
            continue
        fast_lineno, fast_line = fast[index]
        exp_lineno, exp_line = expected[index]
        if fast_line == exp_line:
            continue
        fast_parsed = _split_check_line(fast_line)
        exp_parsed = _split_check_line(exp_line)
        if (fast_parsed is not None and exp_parsed is not None
                and fast_parsed[0] == exp_parsed[0]):
            report(
                f"fast line {fast_lineno} / expected line {exp_lineno}: "
                f"{fast_parsed[0]} expected holds={exp_parsed[1]} "
                f"got holds={fast_parsed[1]}"
            )
        else:
            report(
                f"fast line {fast_lineno} / expected line {exp_lineno}: "
                f"expected {exp_line!r} got {fast_line!r}"
            )

    if total > len(problems):
        problems.append(f"... {total - len(problems)} further mismatch(es) suppressed")
    return problems


# ---------------------------------------------------------------------------
# --parse-summary: aggregate cex_fast JSON summary lines
# ---------------------------------------------------------------------------

def _shard_id(entry: dict) -> str | None:
    """Explicit shard identity for duplicate detection, or None.

    ``cex_fast`` itself prints only ``n``; a CI wrapper may add ``shard``.
    Without a shard field there is no shard id to compare, so n-only lines
    are aggregated as distinct summaries rather than flagged as duplicates.
    """
    if "shard" not in entry:
        return None
    n = entry.get("n")
    return f"n={n},shard={entry['shard']}" if n is not None else f"shard={entry['shard']}"


def parse_summary(lines) -> dict:
    """Aggregate newline-delimited ``cex_fast`` JSON summary objects.

    Totals are summed; the aggregate rate is ``graphs / elapsed`` (not the
    sum of per-shard rates, which would over-count). A line that starts with
    ``{`` but is not valid JSON raises ``ValueError``; other non-JSON lines
    (the CI driver appends timeout notes) are skipped with a warning.
    Duplicate shard ids only warn on stderr.
    """
    graphs = 0
    witnesses = 0
    elapsed = 0.0
    shard_count = 0
    seen: dict[str, int] = {}
    duplicates: list[str] = []

    for lineno, raw in enumerate(lines, 1):
        line = raw.strip()
        if not line:
            continue
        try:
            entry = json.loads(line)
        except json.JSONDecodeError as exc:
            if line.startswith("{"):
                raise ValueError(f"line {lineno}: invalid JSON: {exc}") from None
            # The CI driver appends plain-text timeout notes to summary files.
            print(
                f"bench_fast: warning: ignoring non-JSON line {lineno}: "
                f"{line[:80]!r}",
                file=sys.stderr,
            )
            continue
        if not isinstance(entry, dict):
            raise ValueError(
                f"line {lineno}: expected a JSON object, got {type(entry).__name__}"
            )
        shard = _shard_id(entry)
        if shard is not None:
            if shard in seen:
                duplicates.append(shard)
                print(
                    f"bench_fast: warning: duplicate shard id {shard!r} "
                    f"(lines {seen[shard]} and {lineno})",
                    file=sys.stderr,
                )
            else:
                seen[shard] = lineno
        shard_count += 1
        graphs += int(entry.get("graphs", 0))
        witnesses += int(entry.get("witnesses", 0))
        elapsed += float(entry.get("elapsed_s", 0.0))

    return {
        "shards": shard_count,
        "graphs": graphs,
        "witnesses": witnesses,
        "elapsed_s": round(elapsed, 3),
        "graphs_per_s": round(graphs / elapsed, 1) if elapsed > 0 else 0.0,
        "duplicate_shards": duplicates,
    }


# ---------------------------------------------------------------------------
# --self-test
# ---------------------------------------------------------------------------

def _require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def _has_4cycle(n: int, edges) -> bool:
    """Independent 4-cycle test: two common neighbours of some pair."""
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    for u in range(n):
        for v in range(u + 1, n):
            if len(adj[u] & adj[v]) >= 2:
                return True
    return False


def self_test() -> int:
    """Assert decode/predicate consistency; returns the number of checks."""
    checks = 0

    # nauty formats.txt documented example.
    n, edges = decode_graph6("DQc")
    _require((n, edges) == (5, ((0, 2), (0, 4), (1, 3), (3, 4))),
             f"DQc decoded to {(n, edges)!r}")
    _require(encode_graph6(n, edges) == "DQc", "DQc does not re-encode")
    checks += 2

    # Exact encodings of tiny graphs.
    exact = [
        (3, ((0, 1), (0, 2), (1, 2)), "Bw"),   # triangle
        (4, (), "C?"),                        # empty on 4 vertices
        (4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)), "C~"),  # K4
        (5, (), "D??"),                       # empty on 5 vertices
    ]
    for size, edge_list, text in exact:
        _require(encode_graph6(size, edge_list) == text,
                 f"encode_graph6({size}, {edge_list!r}) != {text!r}")
        decoded_n, decoded_edges = decode_graph6(text)
        _require(decoded_n == size and set(decoded_edges) == set(edge_list),
                 f"decode_graph6({text!r}) mismatch")
        checks += 2

    # Every graph on up to 5 vertices: round trip and predicate consistency.
    # For n <= 5 the only possible power-of-two cycle is a 4-cycle, which is
    # checked independently via common neighbours.
    for size in range(1, 6):
        pairs = [(i, j) for i in range(size) for j in range(i + 1, size)]
        for mask in range(1 << len(pairs)):
            edge_list = tuple(p for k, p in enumerate(pairs) if mask >> k & 1)
            text = encode_graph6(size, edge_list)
            got_n, got_edges = decode_graph6(text)
            _require(got_n == size and set(got_edges) == set(edge_list),
                     f"round trip failed for n={size} mask={mask}: "
                     f"{(got_n, got_edges)!r}")
            holds = Erdos64Predicate(size).holds((size, edge_list))
            wanted = (graph_min_degree(size, edge_list) < 3
                      or _has_4cycle(size, edge_list))
            _require(holds == wanted,
                     f"predicate disagreed for n={size} edges={edge_list!r}: "
                     f"{holds} != {wanted}")
            checks += 2

    # Longer graph: predicate must agree with an explicit cycle-length scan.
    cube = ((0, 1), (1, 2), (2, 3), (3, 0),
            (4, 5), (5, 6), (6, 7), (7, 4),
            (0, 4), (1, 5), (2, 6), (3, 7))
    cube_text = encode_graph6(8, cube)
    got_n, got_edges = decode_graph6(cube_text)
    cube_set = {(min(a, b), max(a, b)) for a, b in cube}
    _require(got_n == 8 and set(got_edges) == cube_set,
             "cube round trip failed")
    lengths = graph_cycle_lengths(8, cube)
    wanted = any(length >= 4 and length & (length - 1) == 0
                 for length in lengths)
    _require(Erdos64Predicate(8).holds((8, cube)) == wanted,
             "cube predicate disagreed with cycle-length scan")
    checks += 3

    return checks


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def _read_lines(path: str) -> list[str]:
    return Path(path).read_text(encoding="utf-8").splitlines()


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Cross-check the compiled cex_fast Erdos #64 checker."
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--graphs", metavar="FILE",
                      help="graph6 stream: print the expected check output")
    mode.add_argument("--compare", nargs=2,
                      metavar=("FAST_OUT", "EXPECTED"),
                      help="diff cex_fast --check output against ground truth")
    mode.add_argument("--parse-summary", metavar="JSON",
                      help="aggregate newline-delimited cex_fast summaries")
    mode.add_argument("--self-test", action="store_true",
                      help="run internal decode/predicate consistency checks")
    parser.add_argument("--n", type=int, default=None,
                        help="with --graphs: keep only graphs of this order "
                             "(matches cex_fast --n)")
    args = parser.parse_args(argv)

    try:
        if args.self_test:
            checks = self_test()
            print(f"bench_fast: self-test OK ({checks} checks)")
            return 0
        if args.graphs:
            for line in expected_output(_read_lines(args.graphs), args.n):
                print(line)
            return 0
        if args.compare:
            problems = compare_outputs(
                _read_lines(args.compare[0]), _read_lines(args.compare[1])
            )
            for problem in problems:
                print(problem)
            if problems:
                print(f"bench_fast: {len(problems)} mismatch line(s)",
                      file=sys.stderr)
                return 1
            print("bench_fast: outputs match", file=sys.stderr)
            return 0
        if args.parse_summary:
            summary = parse_summary(_read_lines(args.parse_summary))
            print(json.dumps(summary, sort_keys=True))
            return 0
    except (OSError, ValueError) as exc:
        print(f"bench_fast: error: {exc}", file=sys.stderr)
        return 2
    return 2  # pragma: no cover - argparse requires one mode


if __name__ == "__main__":
    raise SystemExit(main())
