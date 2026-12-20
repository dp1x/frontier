"""Erdos #556 (Bondy-Erdos) counterexample lane: 3-colour Ramsey number of C_9.

Background
----------
``R(C_n; 3)`` is the least ``N`` such that every 3-colouring of the edges of
``K_N`` contains a monochromatic ``C_n``.  Bondy and Erdos conjectured
``R(C_n; 3) <= 4n - 3`` for ``n >= 4`` (Erdos #556; the formal statement is
``Erdos556.erdos_556`` in the pinned formal-conjectures ``556.lean``).  For
``n = 9`` the bound reads ``R(C_9; 3) <= 33``.

What a run means (stated honestly)
----------------------------------
* ``--n 32``: a colouring with no monochromatic C_9 witnesses
  ``R(C_9; 3) > 32`` -- the bound is sharp at n = 9 if one exists (the lower
  bound ``4n - 3`` is known for odd n).
* ``--n 33``: UNSAT confirms ``R(C_9; 3) <= 33`` for n = 9; SAT would be a
  genuine counterexample to the n = 9 instance of the bound.
* ``--rainbow-triangle`` restricts the search to colourings whose triangle on
  vertices 0,1,2 is rainbow (see "Symmetry breaking").  A SAT witness is still
  valid; UNSAT under the restriction is heuristic, not a proof.

Encoding
--------
For every edge ``{i,j}`` and colour ``c`` there is a variable ``e_ij_c``
(1-based, edges in lexicographic order, colours consecutive).  Clauses:

* at least one colour per edge: ``e_ij_0 or ... or e_ij_{k-1}``;
* at most one colour per edge: ``not e_ij_a or not e_ij_b`` for ``a < b``;
* no monochromatic ``C_L``: for a cycle with edge set ``F`` and colour ``c``
  the clause ``not e_f_c for f in F`` (one clause per cycle and colour).

There are ``C(N, 9) * 8! / 2`` distinct 9-cycles in ``K_N`` (about 5.7e11 at
N = 32), so the default mode adds cycle clauses *lazily* (CEGAR): solve,
scan the model for monochromatic cycles, block every cycle found, repeat.
UNSAT of the lazy formula is a real UNSAT answer (the lazy formula is a
subset of the full one); SAT is only reported after the returned colouring
has been re-validated exhaustively.  ``--mode eager`` enumerates all cycles
up front and is only usable for small N (it refuses to build a truncated
formula, because a missing clause would make a later UNSAT unsound).

Symmetry breaking
-----------------
With ``symmetry=True`` (the default) vertex 0's star is sorted by colour:
``colour(0,1) <= colour(0,2) <= ... <= colour(0,N-1)`` under red < blue <
green, with ``colour(0,1) = red``.  This is sound: permute colours so
``(0,1)`` is red, then relabel ``1..N-1`` by sorting them on their colour.
We deliberately do NOT literally force ``(0,2) = blue``: when the star
misses a colour that pattern would exclude valid colourings and could turn
SAT into a false UNSAT.

``rainbow_triangle=True`` (CLI ``--rainbow-triangle``) additionally pins the
triangle on vertices 0,1,2 to ``(0,1)=0``, ``(0,2)=1``, ``(1,2)=2``.  This is
SOUND FOR SAT SEARCH ONLY: every model is still a genuine colouring (and is
re-validated), so a ``sat`` answer remains trustworthy, but an UNSAT answer
is only heuristic UNLESS the structural lemma "every C9-free 3-colouring of
K_N contains a rainbow triangle" is proved.  That lemma is NOT proved here:
never report rainbow-restricted UNSAT as a proof.  When both switches are
on, the star sort is applied to vertices ``3..N-1`` only.  Justification: a
colouring with a rainbow triangle can be relabelled so that one triangle
vertex is 0, the other two are 1 and 2 with ``(0,1)=0`` and ``(0,2)=1``
(permute colours accordingly), and then the remaining neighbours of 0 can
be sorted by colour.  Sorting from vertex 2 as well would NOT be sound this
way: it would additionally require ``(0,2)`` to be the smallest star colour
after red, which a rainbow triangle does not guarantee.

Dependencies and usage
----------------------
Standard library only; ``python-sat`` (PySAT) is optional and imported
lazily.  Without it the module imports fine and reports
``unsupported: install python-sat``.

::

    python ramsey_c9.py --n 32 --colors 3 --solver cadical195 \\
        --time-limit 3600 --out result.json
"""

from __future__ import annotations

import argparse
import json
import math
import os
import subprocess
import sys
import threading
import time
from pathlib import Path

CYCLE_LENGTH = 9
DEFAULT_COLORS = 3
DEFAULT_SOLVER = "cadical195"
DEFAULT_NODE_BUDGET = 5_000_000
DEFAULT_MAX_EAGER_CYCLES = 250_000

__all__ = [
    "CYCLE_LENGTH",
    "DEFAULT_COLORS",
    "DEFAULT_SOLVER",
    "RamseyCnf",
    "available_solvers",
    "collect_cycles",
    "colour_adjacency",
    "cycle_count",
    "decode_model",
    "edge_list",
    "has_pysat",
    "main",
    "normalize_coloring",
    "solve",
    "validate_witness",
]


# ---------------------------------------------------------------------------
# Graph helpers (no external dependencies)
# ---------------------------------------------------------------------------

def edge_list(n: int) -> list[tuple[int, int]]:
    """All edges of K_n as ``(i, j)`` with ``i < j``, lexicographic."""
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def cycle_count(n: int, length: int) -> int:
    """Number of distinct simple ``length``-cycles in K_n (edge sets)."""
    if length < 3 or length > n:
        return 0
    return math.comb(n, length) * math.factorial(length - 1) // 2


def _is_bipartite_component(adjacency, members) -> bool:
    colour = {}
    for root in members:
        if root in colour:
            continue
        colour[root] = 0
        stack = [root]
        while stack:
            vertex = stack.pop()
            for neighbour in adjacency[vertex]:
                if neighbour not in colour:
                    colour[neighbour] = 1 - colour[vertex]
                    stack.append(neighbour)
                elif colour[neighbour] == colour[vertex]:
                    return False
    return True


def collect_cycles(n: int, adjacency, length: int, *, max_cycles: int | None = None,
                   node_budget: int | None = None, binary: str | None = None):
    """Collect simple cycles of exactly ``length`` as canonical edge tuples.

    ``adjacency`` is a sequence of length ``n`` of neighbour containers.
    Each cycle is returned once, as a sorted tuple of ``(min, max)`` edges,
    with the minimum vertex first in the DFS (so each cycle is generated from
    one start vertex, in both directions, and de-duplicated by edge set).

    ``binary`` optionally names the compiled Rust extractor
    (``ramsey_rs``); it speaks the same enumeration semantics and is used
    only by the CEGAR loop, never by witness validation.

    Returns ``(cycles, exhausted)``.  ``exhausted`` is True only when
    ``node_budget`` ran out; hitting ``max_cycles`` truncates silently
    (callers that need completeness must not pass it).
    """
    if length < 3 or length > n:
        return [], False
    if binary:
        return _collect_cycles_binary(n, adjacency, length, binary,
                                      max_cycles=max_cycles,
                                      node_budget=node_budget)
    adj = [sorted(set(neighbours)) for neighbours in adjacency]

    # Cheap structural prunes: a length-cycle needs a component with at
    # least `length` vertices, and for odd lengths a non-bipartite one.
    keep = [True] * n
    component = [-1] * n
    for root in range(n):
        if component[root] != -1:
            continue
        component[root] = root
        members = []
        stack = [root]
        while stack:
            vertex = stack.pop()
            members.append(vertex)
            for neighbour in adj[vertex]:
                if component[neighbour] == -1:
                    component[neighbour] = root
                    stack.append(neighbour)
        if len(members) < length:
            for vertex in members:
                keep[vertex] = False
        elif length % 2 == 1 and _is_bipartite_component(adj, members):
            for vertex in members:
                keep[vertex] = False

    cycles: list[tuple] = []
    seen: set[frozenset] = set()
    nodes = 0
    for start in range(n):
        if not keep[start]:
            continue
        stack = [(start, (start,))]
        while stack:
            vertex, path = stack.pop()
            nodes += 1
            if node_budget is not None and nodes > node_budget:
                return cycles, True
            if len(path) == length:
                if start in adj[vertex]:
                    edges = frozenset(
                        (min(path[i], path[(i + 1) % length]),
                         max(path[i], path[(i + 1) % length]))
                        for i in range(length))
                    if edges not in seen:
                        seen.add(edges)
                        cycles.append(tuple(sorted(edges)))
                        if max_cycles is not None and len(cycles) >= max_cycles:
                            return cycles, False
                continue
            for neighbour in adj[vertex]:
                if neighbour > start and neighbour not in path and keep[neighbour]:
                    stack.append((neighbour, path + (neighbour,)))
    return cycles, False


def _collect_cycles_binary(n: int, adjacency, length: int, binary: str, *,
                           max_cycles: int | None = None,
                           node_budget: int | None = None):
    """Same contract as :func:`collect_cycles`, via the compiled Rust scanner.

    The scanner prints one ``CYCLE`` line per cycle (sorted ``u-v`` edge
    tokens) and a final ``END exhausted=<0|1> ...`` line.  A non-zero exit is
    an error, never silently an empty answer.
    """
    if n > 64:
        raise ValueError("compiled cycle scanner supports n <= 64")
    lines = [f"{n} {length} {max_cycles or 0} {node_budget or 0}"]
    for neighbours in adjacency:
        lines.append(" ".join(str(v) for v in sorted(set(neighbours))))
    proc = subprocess.run([binary], input="\n".join(lines) + "\n",
                          capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"cycle scanner failed ({proc.returncode}): {proc.stderr.strip()}")
    cycles: list[tuple] = []
    exhausted = False
    for line in proc.stdout.splitlines():
        if line.startswith("CYCLE"):
            edges = []
            for token in line.split()[1:]:
                i, j = token.split("-")
                edges.append((int(i), int(j)))
            cycles.append(tuple(sorted(edges)))
        elif line.startswith("END"):
            fields = dict(part.split("=", 1) for part in line.split()[1:])
            exhausted = fields.get("exhausted") == "1"
    return cycles, exhausted


def colour_adjacency(n: int, coloring, colour: int):
    """Adjacency lists of one colour class of a ``(i, j, colour)`` colouring."""
    adjacency = [set() for _ in range(n)]
    for i, j, c in coloring:
        if c == colour:
            adjacency[i].add(j)
            adjacency[j].add(i)
    return adjacency


def normalize_coloring(coloring) -> list[tuple[int, int, int]]:
    """Validate and canonicalise ``[(i, j, colour), ...]`` entries.

    Returns the entries sorted by edge with ``i < j``.  Raises ``ValueError``
    for malformed entries, loops or an edge coloured twice.
    """
    edges: dict[tuple[int, int], int] = {}
    for entry in coloring:
        try:
            i, j, colour = (int(value) for value in entry)
        except (TypeError, ValueError):
            raise ValueError(f"bad colouring entry: {entry!r}") from None
        if i == j:
            raise ValueError(f"loop edge: {entry!r}")
        if i < 0 or j < 0:
            raise ValueError(f"negative vertex: {entry!r}")
        key = (min(i, j), max(i, j))
        if key in edges:
            raise ValueError(f"edge coloured twice: {key}")
        edges[key] = colour
    return [(i, j, colour) for (i, j), colour in sorted(edges.items())]


# ---------------------------------------------------------------------------
# CNF construction
# ---------------------------------------------------------------------------

class RamseyCnf:
    """CNF for a ``colors``-colouring of K_n with mono-cycle blocking clauses.

    Variables are 1-based: ``edge_var(i, j, colour)``; edges are ordered
    lexicographically and colours are consecutive within an edge.  Exactly
    one colour per edge is enforced up front; monochromatic cycle clauses
    are added by the caller (eager) or by the CEGAR loop (lazy).
    """

    def __init__(self, n: int, colors: int = DEFAULT_COLORS,
                 cycle_length: int = CYCLE_LENGTH, symmetry: bool = True,
                 rainbow_triangle: bool = False):
        if n < 1:
            raise ValueError(f"n must be positive, got {n}")
        if colors < 1:
            raise ValueError(f"colors must be positive, got {colors}")
        if cycle_length < 3:
            raise ValueError(f"cycle_length must be >= 3, got {cycle_length}")
        self.n = n
        self.colors = colors
        self.cycle_length = cycle_length
        self.rainbow_triangle = rainbow_triangle
        self.edges = edge_list(n)
        self.var: dict[tuple[int, int, int], int] = {}
        for index, (i, j) in enumerate(self.edges):
            for colour in range(colors):
                self.var[(i, j, colour)] = index * colors + colour + 1
        self.n_vars = len(self.edges) * colors
        self.clauses: list[list[int]] = []
        self._add_colouring_clauses()
        if rainbow_triangle:
            self._add_rainbow_triangle_clauses()
        if symmetry:
            self._add_symmetry_clauses()

    def edge_var(self, i: int, j: int, colour: int) -> int:
        if i > j:
            i, j = j, i
        return self.var[(i, j, colour)]

    def _add_colouring_clauses(self) -> None:
        for i, j in self.edges:
            positives = [self.edge_var(i, j, c) for c in range(self.colors)]
            self.clauses.append(positives)
            for a in range(self.colors):
                for b in range(a + 1, self.colors):
                    self.clauses.append([-positives[a], -positives[b]])

    def _add_rainbow_triangle_clauses(self) -> None:
        """Pin the triangle 0,1,2 to ``(0,1)=0``, ``(0,2)=1``, ``(1,2)=2``.

        Sound only as a symmetry restriction for SAT search: a colouring
        that contains a rainbow triangle can always be relabelled into this
        pattern, but a colouring without one is excluded.  UNSAT under this
        restriction is therefore heuristic unless every valid colouring is
        known to contain a rainbow triangle.
        """
        if self.n < 3:
            raise ValueError(
                f"rainbow_triangle needs n >= 3, got n={self.n}")
        if self.colors < 3:
            raise ValueError(
                "rainbow_triangle needs at least 3 colours, got "
                f"{self.colors}")
        self.clauses.append([self.edge_var(0, 1, 0)])
        self.clauses.append([self.edge_var(0, 2, 1)])
        self.clauses.append([self.edge_var(1, 2, 2)])

    def _add_symmetry_clauses(self) -> None:
        """Star-sort vertex 0's neighbours (sound canonical relabelling).

        Without a pinned triangle: ``colour(0,1) <= ... <= colour(0,n-1)``
        under red < blue < green, with ``(0,1) = red``.  Any colouring can be
        relabelled into this form: permute colours so ``(0,1)`` is red, then
        sort the neighbours of 0 by colour.  Forcing the literal pattern
        ``(0,2)=blue, (0,3)=green, ...`` would be unsound when the star misses
        a colour (it could exclude every valid colouring and turn SAT into a
        false UNSAT), so only the monotone order is imposed.

        With ``rainbow_triangle`` the triangle 0,1,2 is already pinned, so
        only neighbours ``3..n-1`` are sorted.  That is the canonical form
        whose existence is argued in the module docstring; sorting from
        vertex 2 as well would require ``(0,2)`` to be minimal among the
        non-red star edges, which a rainbow triangle does not guarantee.
        """
        if self.rainbow_triangle:
            first = 3
        else:
            if self.n < 2:
                return
            self.clauses.append([self.edge_var(0, 1, 0)])
            first = 1
        for j in range(first, self.n - 1):
            for high in range(1, self.colors):
                for low in range(high):
                    self.clauses.append(
                        [-self.edge_var(0, j, high),
                         -self.edge_var(0, j + 1, low)])

    def cycle_clause(self, cycle_edges, colour: int) -> list[int]:
        """Clause forbidding ``colour`` on every edge of one cycle."""
        return [-self.edge_var(i, j, colour) for (i, j) in cycle_edges]

    def add_all_cycles(self, max_cycles: int | None = None) -> int:
        """Add every mono-cycle clause eagerly; returns the cycle count.

        Refuses to build a truncated formula: a missing clause could make a
        later UNSAT answer unsound, so exceeding ``max_cycles`` raises
        ``ValueError`` (use the lazy CEGAR mode at large N).
        """
        total = cycle_count(self.n, self.cycle_length)
        if max_cycles is not None and total > max_cycles:
            raise ValueError(
                f"{total} cycles in K_{self.n} exceed max_cycles={max_cycles}; "
                "use the lazy CEGAR mode")
        adjacency = [set(range(self.n)) - {vertex} for vertex in range(self.n)]
        cycles, _exhausted = collect_cycles(self.n, adjacency, self.cycle_length)
        if len(cycles) != total:  # pragma: no cover - defensive
            raise AssertionError(
                f"enumerated {len(cycles)} cycles, expected {total}")
        for cycle in cycles:
            for colour in range(self.colors):
                self.clauses.append(self.cycle_clause(cycle, colour))
        return len(cycles)


def decode_model(cnf: RamseyCnf, model) -> list[tuple[int, int, int]]:
    """PySAT model -> sorted ``[(i, j, colour), ...]`` for true edge literals."""
    true = {literal for literal in model if literal > 0}
    return [(i, j, colour) for (i, j, colour), var in cnf.var.items()
            if var in true]


# ---------------------------------------------------------------------------
# Witness validation
# ---------------------------------------------------------------------------

def validate_witness(n: int, coloring, colors: int = DEFAULT_COLORS,
                     cycle_length: int = CYCLE_LENGTH,
                     node_budget: int = 20_000_000):
    """Check that ``coloring`` is a proper k-colouring of K_n with no mono C_L.

    Returns ``(ok, reason, cycle)``.  ``ok`` is True only when every edge of
    K_n is coloured exactly once with a colour in ``range(colors)`` and an
    exhaustive scan finds no monochromatic cycle of ``cycle_length`` (a
    budget-exhausted scan is reported as not ok, never as valid).
    ``cycle`` is the offending cycle (edge tuple) when one was found.
    """
    try:
        entries = normalize_coloring(coloring)
    except ValueError as exc:
        return False, f"malformed colouring: {exc}", None
    edge_colours: dict[tuple[int, int], int] = {}
    for i, j, colour in entries:
        if not (0 <= i < n and 0 <= j < n):
            return False, f"vertex out of range: {(i, j)}", None
        if not 0 <= colour < colors:
            return False, f"colour {colour} outside range({colors})", None
        edge_colours[(i, j)] = colour
    expected = n * (n - 1) // 2
    if len(edge_colours) != expected:
        return False, (
            f"colouring has {len(edge_colours)} edges, K_{n} has {expected}"), None
    per_colour = [[] for _ in range(colors)]
    for (i, j), colour in edge_colours.items():
        per_colour[colour].append((i, j, colour))
    for colour in range(colors):
        adjacency = colour_adjacency(n, per_colour[colour], colour)
        cycles, exhausted = collect_cycles(
            n, adjacency, cycle_length, max_cycles=1, node_budget=node_budget)
        if cycles:
            return False, (
                f"monochromatic C{cycle_length} in colour {colour}"), cycles[0]
        if exhausted:
            return False, (
                "unverified: cycle search budget exhausted "
                f"(colour {colour})"), None
    return True, "valid", None


# ---------------------------------------------------------------------------
# SAT solving (PySAT is optional and imported lazily)
# ---------------------------------------------------------------------------

def has_pysat() -> bool:
    """True when the optional python-sat dependency is importable."""
    try:
        import pysat  # noqa: F401
    except ImportError:
        return False
    return True


def available_solvers() -> list[str]:
    """Solver names exposed by the installed python-sat (best effort)."""
    try:
        from pysat.solvers import SolverNames
    except Exception:  # pragma: no cover - depends on the installed version
        return []
    names = set()
    for attribute in dir(SolverNames):
        if attribute.startswith("_"):
            continue
        value = getattr(SolverNames, attribute)
        if isinstance(value, tuple) and len(value) >= 2:
            names.add(str(value[1]))
        elif isinstance(value, str):
            names.add(value)
    return sorted(names)


def _safe_interrupt(solver) -> None:
    """``solver.interrupt`` for timer threads; ignore unsupported solvers."""
    try:
        solver.interrupt()
    except NotImplementedError:
        pass


def _solve_once(solver, remaining_s: float):
    """One solver call under a wall-clock timer; returns ``(answer, limited)``.

    Tries the interruptible ``solve_limited(expect_interrupt=True)`` first.
    Some solvers do not implement it - PySAT's CaDiCaL195 raises
    ``NotImplementedError('Limited solve is currently unsupported by
    CaDiCaL.')`` - so fall back to plain ``solve()`` under the same timer
    whose expiry calls ``solver.interrupt``.  Whether a solver honours
    ``interrupt`` is up to the solver; the caller's job-level timeout remains
    the hard bound.

    ``limited`` reports which path ran, so summaries never over-claim an
    interruptible or bounded solve.  ``answer`` is passed through unchanged
    (True, False or None).
    """
    timer = threading.Timer(remaining_s, _safe_interrupt, args=(solver,))
    timer.daemon = True
    timer.start()
    try:
        try:
            answer = solver.solve_limited(expect_interrupt=True)
            limited = True
        except NotImplementedError:
            answer = solver.solve()
            limited = False
    finally:
        timer.cancel()
        clear = getattr(solver, "clear_interrupt", None)
        if clear is not None:
            try:
                clear()
            except NotImplementedError:
                # CaDiCaL implements neither solve_limited nor clear_interrupt.
                pass
    return answer, limited


def solve(n: int, colors: int = DEFAULT_COLORS, cycle_length: int = CYCLE_LENGTH,
          solver_name: str = DEFAULT_SOLVER, time_limit_s: float = 600.0,
          symmetry: bool = True, rainbow_triangle: bool = False,
          mode: str = "lazy",
          max_cycles_per_round: int = 200,
          node_budget: int = DEFAULT_NODE_BUDGET,
          max_eager_cycles: int = DEFAULT_MAX_EAGER_CYCLES, log=None) -> dict:
    """Search for a k-colouring of K_n with no monochromatic C_``length``.

    Returns a JSON-able summary whose ``status`` is one of ``sat`` (with the
    witness in ``coloring``, re-validated), ``unsat``, ``unknown`` (time
    limit or cycle-scan budget), ``unsupported`` or ``error``.
    ``limited_solve`` records whether the interruptible limited solve was
    available (``False`` means the plain ``solve()`` fallback ran, so the
    wall-clock bound then depends on the solver honouring ``interrupt``).

    ``rainbow_triangle`` restricts the search to colourings whose triangle on
    0,1,2 is rainbow.  A ``sat`` witness is still fully valid, but ``unsat``
    is then heuristic only (the restriction is not known to preserve every
    valid colouring); such summaries carry an ``unsat_scope`` note.
    """
    log = log or (lambda message: None)
    start = time.monotonic()
    summary: dict = {
        "n": n,
        "colors": colors,
        "cycle_length": cycle_length,
        "solver": solver_name,
        "mode": mode,
        "symmetry": symmetry,
        "rainbow_triangle": rainbow_triangle,
        "time_limit_s": time_limit_s,
    }

    def finish(status: str, **fields) -> dict:
        summary["status"] = status
        summary["elapsed_s"] = round(time.monotonic() - start, 2)
        summary.update(fields)
        return summary

    if mode not in ("lazy", "eager"):
        return finish("error", error=f"unknown mode {mode!r}")
    if not has_pysat():
        return finish("unsupported", error="install python-sat")

    try:
        cnf = RamseyCnf(n, colors=colors, cycle_length=cycle_length,
                        symmetry=symmetry, rainbow_triangle=rainbow_triangle)
    except ValueError as exc:
        # e.g. rainbow_triangle with n < 3 or fewer than 3 colours
        return finish("error", error=str(exc))
    if mode == "eager":
        try:
            cnf.add_all_cycles(max_cycles=max_eager_cycles)
        except ValueError as exc:
            return finish("error", error=str(exc))

    from pysat.solvers import Solver

    try:
        solver = Solver(name=solver_name, bootstrap_with=cnf.clauses,
                        use_timer=True)
    except Exception as exc:
        return finish("error",
                      error=f"could not create solver {solver_name!r}: {exc}",
                      available_solvers=available_solvers())

    blocked = 0
    rounds = 0
    # Compiled cycle-edge extractor (math-firehose/counterexample/ramsey_rs).
    # Only the CEGAR loop uses it: validate_witness stays pure Python so a SAT
    # witness is always re-checked by an independent implementation.
    cycle_binary = os.environ.get("FIREHOSE_CYCLE_BIN") or None
    if cycle_binary:
        summary["cycle_backend"] = "rust"
        log(f"cycle backend: compiled scanner {cycle_binary}")
    else:
        summary["cycle_backend"] = "python"
    try:
        while True:
            remaining = time_limit_s - (time.monotonic() - start)
            if remaining <= 0:
                return finish("unknown", reason="time limit reached",
                              rounds=rounds, blocked_cycles=blocked)
            answer, limited = _solve_once(solver, remaining)
            summary["limited_solve"] = limited
            rounds += 1
            if answer is False:
                fields: dict = {"rounds": rounds, "blocked_cycles": blocked}
                if rainbow_triangle:
                    fields["unsat_scope"] = (
                        "heuristic: rainbow-triangle restriction; UNSAT is "
                        "not a proof of the unrestricted statement unless "
                        "every valid colouring contains a rainbow triangle")
                return finish("unsat", **fields)
            if answer is None:
                return finish("unknown", reason="time limit reached",
                              rounds=rounds, blocked_cycles=blocked)
            model = solver.get_model() or []
            coloring = decode_model(cnf, model)
            blocks: list[tuple[tuple, int]] = []
            scan_exhausted = False
            for colour in range(colors):
                adjacency = colour_adjacency(n, coloring, colour)
                cycles, exhausted = collect_cycles(
                    n, adjacency, cycle_length,
                    max_cycles=max_cycles_per_round,
                    node_budget=node_budget,
                    binary=cycle_binary)
                blocks.extend((cycle, colour) for cycle in cycles)
                scan_exhausted = scan_exhausted or exhausted
            if blocks:
                for cycle, colour in blocks:
                    solver.add_clause(cnf.cycle_clause(cycle, colour))
                blocked += len(blocks)
                log(f"round {rounds}: blocked {len(blocks)} monochromatic "
                    f"C{cycle_length}(s) ({blocked} total)")
                continue
            if scan_exhausted:
                return finish("unknown",
                              reason="cycle search budget exhausted",
                              rounds=rounds, blocked_cycles=blocked)
            ok, reason, _cycle = validate_witness(
                n, coloring, colors=colors, cycle_length=cycle_length,
                node_budget=node_budget)
            if not ok:
                # Defensive: the scan above was exhaustive, so this would
                # mean the decoder produced a malformed colouring.
                return finish("unknown",
                              reason=f"witness validation failed: {reason}",
                              rounds=rounds, blocked_cycles=blocked)
            return finish("sat",
                          coloring=[[i, j, c] for (i, j, c) in coloring],
                          rounds=rounds, blocked_cycles=blocked)
    finally:
        solver.delete()


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--n", type=int, required=True,
                        help="order N of the complete graph K_N")
    parser.add_argument("--colors", type=int, default=DEFAULT_COLORS)
    parser.add_argument("--cycle-length", type=int, default=CYCLE_LENGTH)
    parser.add_argument("--solver", default=DEFAULT_SOLVER)
    parser.add_argument("--time-limit", type=float, default=600.0,
                        help="wall-clock limit in seconds")
    parser.add_argument("--mode", choices=("lazy", "eager"), default="lazy")
    parser.add_argument("--no-symmetry", action="store_true")
    parser.add_argument("--rainbow-triangle", action="store_true",
                        help="pin triangle 0,1,2 to a rainbow pattern "
                             "(symmetry breaking; UNSAT under it is "
                             "heuristic, never a proof)")
    parser.add_argument("--max-cycles-per-round", type=int, default=200)
    parser.add_argument("--node-budget", type=int, default=DEFAULT_NODE_BUDGET)
    parser.add_argument("--out", default=None,
                        help="write the JSON summary to this path")
    args = parser.parse_args(argv)

    summary = solve(
        args.n,
        colors=args.colors,
        cycle_length=args.cycle_length,
        solver_name=args.solver,
        time_limit_s=args.time_limit,
        symmetry=not args.no_symmetry,
        rainbow_triangle=args.rainbow_triangle,
        mode=args.mode,
        max_cycles_per_round=args.max_cycles_per_round,
        node_budget=args.node_budget,
        log=lambda message: print(message, file=sys.stderr),
    )
    if args.out:
        Path(args.out).write_text(json.dumps(summary, indent=2) + "\n",
                                  encoding="utf-8")
    if summary.get("status") == "unsupported":
        print("unsupported: install python-sat", file=sys.stderr)
    else:
        print(json.dumps(summary))
    return 2 if summary.get("status") in ("unsupported", "error") else 0


if __name__ == "__main__":
    raise SystemExit(main())
