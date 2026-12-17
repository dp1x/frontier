"""Concrete finite predicates for the counterexample hunter.

Design (normative for this package)
-----------------------------------
A *predicate* here is a finite claim over a bounded set of *instances*.
Each predicate exposes:

``holds(instance) -> bool``
    True means the claim is TRUE for that instance.
``exhaustive_instances()``
    Iterator over the whole bounded instance space (searchable order).
``random_instances(rng, count)``
    Iterator over ``count`` random instances drawn with the supplied
    ``random.Random``; ``count=None`` means an unbounded stream.
``to_jsonable(instance)`` / ``from_jsonable(data)``
    Lossless conversion between a canonical instance (plain Python data:
    tuples of ints / tuples of edge-tuples) and the JSON form stored in
    witnesses (lists).  ``holds`` accepts both forms.

A *counterexample / witness* is an instance with ``holds(instance) is
False``.  Finding one disproves the coded claim for that bounded domain;
finding none in an exhausted space only records that no counterexample
exists *in the searched space* for the coded predicate.

Instances are plain data only (tuples/lists of ints); no custom classes
cross the serialisation boundary, which keeps parallel workers and
witness files simple.

Predicates
----------
1. Ramsey: claim ``R`` for K_n -- "every red/blue colouring of the edges
   of K_n contains a monochromatic triangle".  An instance is the tuple
   of red edges ``(i, j)`` with ``0 <= i < j < n``; every other edge is
   blue.  Known expectations (encoded in tests, verified by running the
   exhaustive enumerators, not assumed): K5 admits colourings with no
   monochromatic triangle, K6 does not.
2. Sidon: claim "no Sidon subset of {1..12} of size >= 4 exists".
   An instance is a sorted tuple subset of {1..12}; ``holds`` is the
   negation of "size >= 4 and Sidon" (vacuously True below size 4).
4. Erdos64 (falsifiable, api detail ``erdosState=falsifiable``): claim
   "every finite graph with minimum degree >= 3 contains a cycle of length
   2^k for some k >= 2" -- the exact Lean ``Erdos64.erdos_64`` statement
   (FormalConjectures/ErdosProblems/64.lean at the pinned upstream commit).
   Instances with minimum degree < 3 satisfy the claim vacuously.
5. Erdos19 (decidable, api detail ``erdosState=decidable``): claim
   "for every EFLConfig (n blocks of size n, pairwise intersecting in at
   most one vertex, covering V), the union graph has chromatic number n"
   -- the exact Lean ``Erdos19.erdos_19`` statement (EFLConfig in
   FormalConjectures/ErdosProblems/19.lean at the pinned commit). The
   Erdős-Faber-Lovász conjecture was proved in 2021 (Kang et al.), so a
   search witness here would contradict a published proof; searches are
   harness validation on a real encoding, expected to find none.
6. SumFree: claim "every 6-subset of {1..10} is not sum-free".
   ``holds`` is vacuously True off size 6, else ``not is_sumfree(s)``.
   Note: exhaustively, no 6-subset of {1..10} is sum-free, so this
   predicate's searched space contains no witness (a preserved negative
   result, not a search failure).
"""

from __future__ import annotations

import itertools
import random
from collections.abc import Iterator

__all__ = [
    "PREDICATES",
    "Erdos19Predicate",
    "Erdos64Predicate",
    "RamseyPredicate",
    "SidonPredicate",
    "SumFreePredicate",
    "exhaustive_colorings",
    "get_predicate",
    "has_monochromatic_triangle",
    "is_sidon",
    "is_sumfree",
    "make_ramsey",
    "random_colorings",
]


# ---------------------------------------------------------------------------
# Shared normalisation helpers
# ---------------------------------------------------------------------------

def _normalize_subset(instance) -> tuple[int, ...]:
    """Return a sorted tuple of ints from any sequence/set instance form."""
    values = [int(v) for v in instance]
    return tuple(sorted(values))


def _normalize_edges(instance) -> tuple[tuple[int, int], ...]:
    """Return sorted, de-duplicated red edges as ``(i, j)`` with ``i < j``."""
    edges = set()
    for edge in instance:
        i, j = int(edge[0]), int(edge[1])
        if i == j:
            raise ValueError(f"loop edge is not a K_n edge: {edge!r}")
        edges.add((i, j) if i < j else (j, i))
    return tuple(sorted(edges))


# ---------------------------------------------------------------------------
# Ramsey predicate
# ---------------------------------------------------------------------------

def exhaustive_colorings(n: int) -> Iterator[tuple[tuple[int, int], ...]]:
    """Yield every red-edge tuple for K_n, in edge-bitmask order.

    Bit ``k`` of the mask selects ``edges[k]`` as red.  Bounded to
    ``n <= 6`` (2^15 = 32768 colourings) so exhaustive search stays cheap.
    """
    if not 2 <= n <= 6:
        raise ValueError(f"exhaustive_colorings is bounded to 2 <= n <= 6, got n={n}")
    edges = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        yield tuple(edges[k] for k in range(len(edges)) if mask >> k & 1)


def random_colorings(
    n: int, rng: random.Random, count: int | None = None
) -> Iterator[tuple[tuple[int, int], ...]]:
    """Yield random red-edge tuples for K_n (each edge red w.p. 1/2)."""
    if n < 2:
        raise ValueError(f"n must be >= 2, got {n}")
    edges = list(itertools.combinations(range(n), 2))
    produced = 0
    while count is None or produced < count:
        yield tuple(edge for edge in edges if rng.random() < 0.5)
        produced += 1


def has_monochromatic_triangle(instance, n: int) -> bool:
    """True iff some triple spans three red edges or three blue edges."""
    red = set(_normalize_edges(instance))
    for i, j, k in itertools.combinations(range(n), 3):
        e_ij = (i, j) in red
        e_ik = (i, k) in red
        e_jk = (j, k) in red
        if e_ij == e_ik == e_jk:
            return True
    return False


class RamseyPredicate:
    """Claim: every red/blue colouring of K_n has a monochromatic triangle."""

    def __init__(self, n: int = 5, name: str | None = None) -> None:
        if not 3 <= n <= 10:
            raise ValueError(f"RamseyPredicate supports 3 <= n <= 10, got {n}")
        self.n = n
        self.name = name or f"ramsey{n}"
        self.description = (
            f"Every red/blue colouring of K_{n} contains a monochromatic "
            "triangle. A witness is a colouring with none."
        )

    @property
    def space_size(self) -> int:
        return 1 << (self.n * (self.n - 1) // 2)

    def holds(self, instance) -> bool:
        return has_monochromatic_triangle(instance, self.n)

    def exhaustive_instances(self) -> Iterator[tuple[tuple[int, int], ...]]:
        yield from exhaustive_colorings(self.n)

    def random_instances(
        self, rng: random.Random, count: int | None = None
    ) -> Iterator[tuple[tuple[int, int], ...]]:
        yield from random_colorings(self.n, rng, count)

    def to_jsonable(self, instance) -> list[list[int]]:
        return [[i, j] for i, j in _normalize_edges(instance)]

    def from_jsonable(self, data) -> tuple[tuple[int, int], ...]:
        return _normalize_edges(data)


def make_ramsey(n: int = 5) -> RamseyPredicate:
    """Factory used by the ``ramsey`` CLI alias (n selectable via --n)."""
    return RamseyPredicate(n=n)


# ---------------------------------------------------------------------------
# Sidon predicate
# ---------------------------------------------------------------------------

def is_sidon(values) -> bool:
    """True iff all pairwise sums ``a + b`` for ``a <= b`` are distinct."""
    s = _normalize_subset(values)
    sums = [s[i] + s[j] for i in range(len(s)) for j in range(i, len(s))]
    return len(sums) == len(set(sums))


class SidonPredicate:
    """Claim: no Sidon subset of {1..12} of size >= 4 exists."""

    def __init__(
        self,
        universe_max: int = 12,
        min_size: int = 4,
        name: str | None = None,
    ) -> None:
        self.universe_max = universe_max
        self.min_size = min_size
        self.name = name or f"sidon{universe_max}"
        self.description = (
            f"No Sidon subset of {{1..{universe_max}}} of size >= {min_size} "
            "exists. A witness is such a Sidon set."
        )

    @property
    def space_size(self) -> int:
        universe = range(1, self.universe_max + 1)
        return sum(
            1
            for k in range(self.min_size, self.universe_max + 1)
            for _ in itertools.combinations(universe, k)
        )

    def holds(self, instance) -> bool:
        s = _normalize_subset(instance)
        in_domain = (
            len(s) >= self.min_size
            and all(1 <= v <= self.universe_max for v in s)
        )
        # holds == claim is true == NOT a size>=4 Sidon set in-domain.
        return not (in_domain and is_sidon(s))

    def exhaustive_instances(self) -> Iterator[tuple[int, ...]]:
        universe = range(1, self.universe_max + 1)
        for k in range(self.min_size, self.universe_max + 1):
            yield from itertools.combinations(universe, k)

    def random_instances(
        self, rng: random.Random, count: int | None = None
    ) -> Iterator[tuple[int, ...]]:
        # Sizes 4..6: small Sidon sets are comparatively dense, which
        # keeps random search productive; larger sets are still covered
        # exhaustively.
        produced = 0
        while count is None or produced < count:
            size = rng.randint(self.min_size, min(self.min_size + 2, self.universe_max))
            yield tuple(sorted(rng.sample(range(1, self.universe_max + 1), size)))
            produced += 1

    def to_jsonable(self, instance) -> list[int]:
        return list(_normalize_subset(instance))

    def from_jsonable(self, data) -> tuple[int, ...]:
        return _normalize_subset(data)


# ---------------------------------------------------------------------------
# Sum-free predicate
# ---------------------------------------------------------------------------

def is_sumfree(values) -> bool:
    """True iff no ``x + y == z`` with ``x, y, z`` in the set (``x <= y``)."""
    s = set(_normalize_subset(values))
    return all((x + y) not in s for x in s for y in s)


class SumFreePredicate:
    """Claim: every 6-subset of {1..10} is not sum-free.

    Exhaustive enumeration (C(10, 6) = 210 sets) confirms no witness
    exists in this bounded space; the predicate is kept as a coded
    negative-result space.
    """

    def __init__(
        self,
        universe_max: int = 10,
        subset_size: int = 6,
        name: str | None = None,
    ) -> None:
        self.universe_max = universe_max
        self.subset_size = subset_size
        self.name = name or f"sumfree{universe_max}"
        self.description = (
            f"Every {subset_size}-subset of {{1..{universe_max}}} is not "
            "sum-free. A witness is a sum-free subset of that size."
        )

    @property
    def space_size(self) -> int:
        import math

        return math.comb(self.universe_max, self.subset_size)

    def holds(self, instance) -> bool:
        s = _normalize_subset(instance)
        if len(s) != self.subset_size:
            return True  # claim ranges over size-6 instances only
        return not is_sumfree(s)

    def exhaustive_instances(self) -> Iterator[tuple[int, ...]]:
        yield from itertools.combinations(
            range(1, self.universe_max + 1), self.subset_size
        )

    def random_instances(
        self, rng: random.Random, count: int | None = None
    ) -> Iterator[tuple[int, ...]]:
        produced = 0
        while count is None or produced < count:
            yield tuple(sorted(rng.sample(range(1, self.universe_max + 1), self.subset_size)))
            produced += 1

    def to_jsonable(self, instance) -> list[int]:
        return list(_normalize_subset(instance))

    def from_jsonable(self, data) -> tuple[int, ...]:
        return _normalize_subset(data)


# ---------------------------------------------------------------------------
# Erdos64 / Erdos19 predicates (Phase 7 parent integration)
# ---------------------------------------------------------------------------


def _normalize_graph(data):
    """(n, edges) from tuple form (n, ((i, j), ...)) or JSON [n, [[i, j]...]]."""
    n_raw, edges_raw = data
    edges = tuple(sorted({(min(e), max(e)) for e in edges_raw}))
    return int(n_raw), edges


def graph_min_degree(n, edges):
    """Minimum degree of a graph on vertices range(n) with the given edges."""
    deg = [0] * n
    for a, b in edges:
        if not (0 <= a < n and 0 <= b < n):
            raise ValueError(f"edge {(a, b)} outside vertices 0..{n - 1}")
        deg[a] += 1
        deg[b] += 1
    return min(deg) if deg else 0


def graph_cycle_lengths(n, edges):
    """Set of lengths of all simple cycles (each counted at its least vertex)."""
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    lengths = set()
    for s in range(n):
        stack = [(s, (s,))]
        while stack:
            v, path = stack.pop()
            for w in adj[v]:
                if w == s and len(path) >= 3:
                    lengths.add(len(path))
                elif w > s and w not in path:
                    stack.append((w, path + (w,)))
    return lengths


def _has_pow2_cycle(n, edges):
    return any(
        length >= 4 and length & (length - 1) == 0
        for length in graph_cycle_lengths(n, edges)
    )


class Erdos64Predicate:
    """Erdos64: min-degree >= 3 forces a cycle of length 2^k, k >= 2.

    Instance: (n, edges) on vertices 0..n-1. ``holds`` is vacuously True
    when the minimum degree is < 3 (antecedent false), matching predicates
    2-3 above. A witness is a min-degree >= 3 graph with no cycle of
    length 4, 8, 16, ... <= n.
    """

    name = "erdos64"
    description = (
        "Every finite graph with minimum degree >= 3 contains a cycle of "
        "length 2^k for some k >= 2 (Erdos64.erdos_64, falsifiable)."
    )

    def __init__(self, n=6):
        self.n = n  # exhaustive-search graph size

    def holds(self, instance) -> bool:
        n, edges = _normalize_graph(instance)
        if graph_min_degree(n, edges) < 3:
            return True
        return _has_pow2_cycle(n, edges)

    def exhaustive_instances(self):
        pairs = [(i, j) for i in range(self.n) for j in range(i + 1, self.n)]
        for mask in range(1 << len(pairs)):
            edges = tuple(p for k, p in enumerate(pairs) if mask >> k & 1)
            if graph_min_degree(self.n, edges) >= 3:
                yield (self.n, edges)

    def random_instances(self, rng, count=None):
        produced = 0
        while count is None or produced < count:
            n = rng.choice((6, 8, 10, 12, 7, 9, 11))
            instance = None
            for _ in range(200):
                edges = _random_sparse_edges(rng, n)
                if graph_min_degree(n, edges) >= 3:
                    instance = (n, edges)
                    break
            if instance is not None:
                yield instance
                produced += 1

    def to_jsonable(self, instance):
        n, edges = _normalize_graph(instance)
        return [n, [[a, b] for a, b in edges]]

    def from_jsonable(self, data):
        return _normalize_graph(data)


def _random_sparse_edges(rng, n):
    """Sparse near-cubic random graph edges (union of random matchings)."""
    if n % 2:
        edges = set(_random_sparse_edges(rng, n - 1))
        for w in rng.sample(range(n - 1), 3):
            edges.add((min(w, n - 1), max(w, n - 1)))
        return tuple(sorted(edges))
    edges = set()
    for _ in range(3):
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(0, n, 2):
            a, b = perm[i], perm[i + 1]
            edges.add((min(a, b), max(a, b)))
    return tuple(sorted(edges))


def _normalize_efl(data):
    """(n, blocks) from tuple form or JSON [n, [[...], ...]]."""
    n_raw, blocks_raw = data
    blocks = tuple(tuple(sorted({int(v) for v in block})) for block in blocks_raw)
    return int(n_raw), blocks


def _efl_graph(n, blocks):
    """Validate an EFLConfig-shaped instance; return (vertices, edges).

    Vertices are relabelled 0..m-1 in sorted order. Raises ValueError for
    any instance that is not a valid configuration, so ``holds == False``
    can only mean a genuine chromatic-number counterexample.
    """
    if len(blocks) != n:
        raise ValueError(f"EFLConfig needs exactly n={n} blocks, got {len(blocks)}")
    for block in blocks:
        if len(block) != n:
            raise ValueError(f"block {block} does not have size n={n}")
    for i in range(n):
        for j in range(i + 1, n):
            if len(set(blocks[i]) & set(blocks[j])) > 1:
                raise ValueError(f"blocks {i} and {j} intersect in >1 vertex")
    vertices = sorted({v for block in blocks for v in block})
    index = {v: k for k, v in enumerate(vertices)}
    edges = set()
    for block in blocks:
        for a, b in itertools.combinations(block, 2):
            x, y = index[a], index[b]
            edges.add((min(x, y), max(x, y)))
    return vertices, tuple(sorted(edges))


def is_colorable(m, edges, k):
    """True iff the graph on vertices 0..m-1 is k-colourable (DSATUR search)."""
    if k < 0:
        return False
    if m == 0:
        return True
    adj = [set() for _ in range(m)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    color = [-1] * m

    def pick():
        best, best_key = -1, (-1, -1)
        for v in range(m):
            if color[v] < 0:
                key = (len({color[u] for u in adj[v] if color[u] >= 0}), len(adj[v]))
                if key > best_key:
                    best, best_key = v, key
        return best

    def search(colored):
        if colored == m:
            return True
        v = pick()
        used = {color[u] for u in adj[v] if color[u] >= 0}
        for c in range(k):
            if c not in used:
                color[v] = c
                if search(colored + 1):
                    return True
                color[v] = -1
        return False

    return search(0)


def chromatic_number(m, edges):
    """Exact chromatic number of a small graph (0 for the empty graph)."""
    for k in range(m + 1):
        if is_colorable(m, edges, k):
            return k
    return m


class Erdos19Predicate:
    """Erdos19 (Erdos-Faber-Lovas): every EFLConfig graph has chi = n.

    Instance: (n, blocks). Every block is an n-clique, so chi >= n for any
    valid configuration with n >= 1 blocks; hence chi == n iff the graph
    is n-colourable, which is exactly what ``holds`` checks.
    """

    name = "erdos19"
    description = (
        "Edge-disjoint union of n copies of K_n (blocks pairwise intersect "
        "<= 1) has chromatic number n (Erdos19.erdos_19, decidable; the "
        "conjecture is proved in the literature, searches validate the "
        "encoding)."
    )

    def __init__(self, n=2):
        self.n = n  # exhaustive-search block count (supported: 2 or 3)

    def holds(self, instance) -> bool:
        n, blocks = _normalize_efl(instance)
        vertices, edges = _efl_graph(n, blocks)
        if n == 0:
            return True
        return is_colorable(len(vertices), edges, n)

    def exhaustive_instances(self):
        if self.n not in (2, 3):
            raise ValueError("erdos19 exhaustive_instances supports n=2 or n=3")
        universe = self.n + 1 if self.n == 2 else 2 * self.n - 1
        candidates = list(itertools.combinations(range(universe), self.n))
        for family in itertools.combinations(candidates, self.n):
            union = {v for block in family for v in block}
            if union != set(range(universe)):
                continue
            if all(
                len(set(family[i]) & set(family[j])) <= 1
                for i in range(self.n)
                for j in range(i + 1, self.n)
            ):
                yield (self.n, family)

    def random_instances(self, rng, count=None):
        produced = 0
        while count is None or produced < count:
            n = rng.choice((2, 3, 3, 4, 4, 5))
            blocks = []
            used = []
            next_label = 0
            for _ in range(n):
                shared = [rng.choice(used)] if used and rng.random() < 0.5 else []
                fresh = list(range(next_label, next_label + n - len(shared)))
                next_label += len(fresh)
                block = tuple(sorted(shared + fresh))
                blocks.append(block)
                used = sorted(set(used) | set(block))
            yield (n, tuple(blocks))
            produced += 1

    def to_jsonable(self, instance):
        n, blocks = _normalize_efl(instance)
        return [n, [list(block) for block in blocks]]

    def from_jsonable(self, data):
        return _normalize_efl(data)


# ---------------------------------------------------------------------------
# Registry: name -> factory (callable returning a fresh predicate)
# ---------------------------------------------------------------------------

PREDICATES: dict[str, object] = {
    "ramsey": lambda: RamseyPredicate(n=5),
    "ramsey5": lambda: RamseyPredicate(n=5),
    "ramsey6": lambda: RamseyPredicate(n=6),
    "ramsey6exhaustive": lambda: RamseyPredicate(n=6),
    "sidon12": SidonPredicate,
    "sumfree10": SumFreePredicate,
    "erdos64": Erdos64Predicate,
    "erdos19": Erdos19Predicate,
}


def get_predicate(name: str):
    """Instantiate the predicate registered under ``name``.

    Raises ``ValueError`` for unknown names (callers such as
    ``write_witness`` surface this instead of writing unverified files).
    """
    try:
        factory = PREDICATES[name]
    except KeyError:
        raise ValueError(
            f"unknown predicate {name!r}; known: {sorted(PREDICATES)}"
        ) from None
    return factory()  # type: ignore[operator]
