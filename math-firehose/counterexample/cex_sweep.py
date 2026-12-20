"""Phase 9 counterexample sweep: compiled CDCL (PySAT CaDiCaL) + nauty.

Targets
-------
``erdos64``
    Erdos #64 (falsifiable): every finite graph with minimum degree >= 3 has
    a cycle of length 2^k (k >= 2). We search for a counterexample with
    incremental CDCL: degree>=3 and all 4-cycles are encoded up front, then
    8/16/32-cycles found in a model are blocked lazily (CEGAR) until UNSAT or
    a time limit. Sharded over n (``n % shards == shard``).
``erdos64-geng``
    The same property exhaustively over nauty ``geng`` graphs (``-c -d3``),
    sharded with geng's own ``res/mod`` split: a ground-truth check of the
    SAT results on small n and a real exhaustion count.
``erdos64-plantri``
    Maximal planar graphs from ``plantri`` (min degree >= 3 automatic),
    sharded by ``res/mod`` where supported.
``efl``
    Erdos #19 (decidable, already proved in the literature): find an
    EFLConfig whose union graph is not n-colourable. This is harness
    validation -- a witness would contradict a published theorem, so the
    expected outcome is no witness. Uses PySAT for the colouring check.
``ramsey-c9`` / ``ramsey-c10``
    Erdos #556 (Bondy-Erdos) probes for the 3-colour Ramsey number of
    C_9 / C_10 via the lazy CEGAR encoding in ``ramsey_c9``. A SAT answer
    is a colouring of K_n with no monochromatic C_L (re-validated before
    it is written); UNSAT proves ``R(C_L; 3) <= n``. Needs ``--n``.

Every reported witness is re-verified with the pure-Python predicate
(``counterexample.predicates``) before it is written.

Dependencies are imported lazily: the module (and its tests) load without
``pysat``/``nauty``; on the Linux CI sweep they are installed
(``pip install python-sat``, ``apt-get install nauty``).

Usage
-----
    python cex_sweep.py --target erdos64 --shard 0 --shards 20 \
        --n-min 20 --n-max 26 --time-limit 900
    python cex_sweep.py --target erdos64-geng --shard 3 --shards 20 --n 11
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

# Make the counterexample package importable when run as a script.
_HERE = Path(__file__).resolve().parent
_PARENT = _HERE.parent
if str(_PARENT) not in sys.path:
    sys.path.insert(0, str(_PARENT))

from counterexample.harness import SearchResult, write_witness  # noqa: E402
from counterexample.predicates import (  # noqa: E402
    Erdos19Predicate,
    Erdos64Predicate,
)

__all__ = [
    "cegar_erdos64",
    "decode_graph6",
    "find_pow2_cycle",
    "geng_shard",
    "has_pysat",
    "plantri_shard",
    "run_target",
    "TARGETS",
]

POW2_LENGTHS = (4, 8, 16, 32, 64)


# ---------------------------------------------------------------------------
# Generic graph helpers (no external deps)
# ---------------------------------------------------------------------------

def find_pow2_cycle(n: int, edges, lengths=POW2_LENGTHS,
                    node_budget: int = 2_000_000) -> tuple | None:
    """Edge tuple of a simple cycle whose length is in ``lengths``, or None.

    Bounded DFS (only vertices greater than the start are expanded, so each
    cycle is seen once). Returns None when no cycle exists *or* when the node
    budget was exhausted -- callers that need certainty must check
    ``budget_exhausted`` via the exception-free return of ``_find_cycle_budget``.
    """
    cycle, _exhausted = _find_cycle_budget(n, edges, lengths, node_budget)
    return cycle


def _find_cycle_budget(n, edges, lengths, node_budget):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    lengths = {L for L in lengths if L <= n}
    if not lengths:
        return None, False
    max_len = max(lengths)
    nodes = 0
    for start in range(n):
        stack = [(start, (start,))]
        while stack:
            vertex, path = stack.pop()
            nodes += 1
            if nodes > node_budget:
                return None, True
            for nxt in adj[vertex]:
                if nxt == start and len(path) in lengths:
                    return tuple(
                        (min(path[i], path[(i + 1) % len(path)]),
                         max(path[i], path[(i + 1) % len(path)]))
                        for i in range(len(path))
                    ), False
                if (nxt > start and nxt not in path
                        and len(path) < max_len):
                    stack.append((nxt, path + (nxt,)))
    return None, False


def decode_graph6(text: str) -> tuple[int, tuple]:
    """Decode a graph6 string -> ``(n, sorted edge tuple)``.

    Bit order is nauty's: ``(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),...``
    (column-major upper triangle), 6 bits per character, zero padded.
    """
    values = [ord(char) - 63 for char in text.strip()]
    if not values:
        raise ValueError("empty graph6 string")
    n = values[0]
    if n > 62:
        raise ValueError("graph6 n > 62 needs multi-byte header (unsupported)")
    bits = []
    for value in values[1:]:
        bits.extend((value >> shift) & 1 for shift in range(5, -1, -1))
    edges = []
    index = 0
    for j in range(1, n):
        for i in range(j):
            if index >= len(bits):
                raise ValueError("truncated graph6 payload")
            if bits[index]:
                edges.append((i, j))
            index += 1
    return n, tuple(sorted(edges))


def has_pysat() -> bool:
    try:
        import pysat  # noqa: F401
    except ImportError:
        return False
    return True


def _solver(name="cadical195"):
    from pysat.solvers import Solver
    return Solver(name=name, use_timer=True)


# ---------------------------------------------------------------------------
# Erdos #64 via incremental CDCL + CEGAR
# ---------------------------------------------------------------------------

def _erdos64_degree_and_c4(n):
    """CNF as a list of clauses (1-based edge vars) + edge list.

    Edge (u, v) with u < v gets variable index ``1 + position`` in the
    lexicographic edge order. Clauses: minimum degree >= 3 (for every vertex:
    every set of (deg-2) incident edges has one present) and every 4-cycle has
    a missing edge.
    """
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    var = {edge: index + 1 for index, edge in enumerate(edges)}
    clauses = []
    for vertex in range(n):
        neighbours = [u for u in range(n) if u != vertex]
        # at least 3 present among n-1  <=>  no (n-3) absent
        #   <=> for each (n-2)-subset, at least one present
        for subset in itertools.combinations(neighbours, len(neighbours) - 2):
            clauses.append([var[(min(vertex, a), max(vertex, a))]
                            for a in subset])
    for quad in itertools.combinations(range(n), 4):
        # Three distinct 4-cycles on a 4-set.
        a, b, c, d = quad
        for cycle in (((a, b), (b, c), (c, d), (d, a)),
                      ((a, b), (b, d), (d, c), (c, a)),
                      ((a, c), (c, b), (b, d), (d, a))):
            clauses.append([-var[(min(u, v), max(u, v))] for u, v in cycle])
    return edges, var, clauses


def _collect_cycles(n, edges, length, max_cycles=20, node_budget=500_000):
    """Up to ``max_cycles`` distinct simple ``length``-cycles (edge tuples)."""
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    found: list[tuple] = []
    seen: set[frozenset] = set()
    nodes = 0
    for start in range(n):
        stack = [(start, (start,))]
        while stack:
            vertex, path = stack.pop()
            nodes += 1
            if nodes > node_budget or len(found) >= max_cycles:
                return found
            for nxt in adj[vertex]:
                if nxt == start and len(path) == length:
                    cycle = frozenset(
                        (min(path[i], path[(i + 1) % length]),
                         max(path[i], path[(i + 1) % length]))
                        for i in range(length))
                    if cycle not in seen:
                        seen.add(cycle)
                        found.append(tuple(sorted(cycle)))
                elif (nxt > start and nxt not in path
                      and len(path) < length):
                    stack.append((nxt, path + (nxt,)))
    return found


def cegar_erdos64(n: int, time_limit_s: float = 600.0, log=None) -> dict:
    """SAT/UNSAT/UNKNOWN search for an Erdos #64 counterexample at size n."""
    log = log or (lambda message: None)
    start = time.monotonic()
    edges, var, clauses = _erdos64_degree_and_c4(n)
    solver = _solver()
    for clause in clauses:
        solver.add_clause(clause)
    index_to_edge = {index + 1: edge for index, edge in enumerate(edges)}
    blocked = 0
    rounds = 0
    try:
        while time.monotonic() - start < time_limit_s:
            rounds += 1
            if not solver.solve():
                return {"target": "erdos64", "n": n, "status": "unsat",
                        "rounds": rounds, "blocked_cycles": blocked,
                        "elapsed_s": round(time.monotonic() - start, 2)}
            model = solver.get_model() or []
            graph = tuple(index_to_edge[lit] for lit in model if lit > 0)
            predicate = Erdos64Predicate(n)
            if not predicate.holds((n, graph)):
                # Encoding guarantees min degree >= 3; confirm no pow2 cycle
                # within the DFS budget before claiming a counterexample.
                cycle, exhausted = _find_cycle_budget(
                    n, graph, POW2_LENGTHS, 2_000_000)
                if cycle is not None:  # pragma: no cover - defensive
                    solver.add_clause(
                        [-var[(min(u, v), max(u, v))] for u, v in cycle])
                    blocked += 1
                    continue
                if exhausted:
                    return {"target": "erdos64", "n": n,
                            "status": "unknown",
                            "reason": "cycle DFS budget exhausted",
                            "rounds": rounds, "elapsed_s":
                                round(time.monotonic() - start, 2)}
                return {"target": "erdos64", "n": n, "status": "witness",
                        "edges": [list(edge) for edge in graph],
                        "rounds": rounds, "blocked_cycles": blocked,
                        "elapsed_s": round(time.monotonic() - start, 2)}
            # Model has forbidden cycles: block a batch of them per length
            # (many clauses per round converges far faster than one).
            found = 0
            for length in POW2_LENGTHS:
                for cycle in _collect_cycles(n, graph, length):
                    solver.add_clause(
                        [-var[(min(u, v), max(u, v))] for u, v in cycle])
                    blocked += 1
                    found += 1
            if found == 0:  # pragma: no cover - defensive
                return {"target": "erdos64", "n": n,
                        "status": "unknown", "reason": "model check mismatch",
                        "rounds": rounds, "elapsed_s":
                            round(time.monotonic() - start, 2)}
            log(f"n={n} round {rounds}: blocked {found} cycle(s)")
        return {"target": "erdos64", "n": n, "status": "timeout",
                "rounds": rounds, "blocked_cycles": blocked,
                "elapsed_s": round(time.monotonic() - start, 2)}
    finally:
        solver.delete()


# ---------------------------------------------------------------------------
# nauty / plantri graph enumeration
# ---------------------------------------------------------------------------

def _stream_graphs(command, n, predicate, shard, shards, time_limit_s,
                   counter_name):
    """Run a graph generator, check each graph; stop at the first witness."""
    start = time.monotonic()
    checked = 0
    proc = subprocess.Popen(command, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True)
    try:
        assert proc.stdout is not None
        for line in proc.stdout:
            if time.monotonic() - start > time_limit_s:
                proc.kill()
                return {"target": counter_name, "n": n, "shard": shard,
                        "shards": shards, "status": "timeout",
                        "graphs_checked": checked,
                        "elapsed_s": round(time.monotonic() - start, 2)}
            line = line.strip()
            if not line or line.startswith(">"):
                continue
            n_graph, edges = decode_graph6(line)
            checked += 1
            if not predicate.holds((n_graph, edges)):
                return {"target": counter_name, "n": n, "shard": shard,
                        "shards": shards, "status": "witness",
                        "edges": [list(edge) for edge in edges],
                        "graphs_checked": checked,
                        "elapsed_s": round(time.monotonic() - start, 2)}
    finally:
        proc.kill()
        stderr = proc.stderr.read() if proc.stderr else ""
        proc.wait()
    if proc.returncode != 0:
        return {"target": counter_name, "n": n, "shard": shard,
                "shards": shards, "status": "error",
                "graphs_checked": checked, "error": stderr[-800:]}
    return {"target": counter_name, "n": n, "shard": shard, "shards": shards,
            "status": "exhausted", "graphs_checked": checked,
            "elapsed_s": round(time.monotonic() - start, 2)}


def _find_exe(*names):
    """First executable found on PATH (Debian ships geng as nauty-geng)."""
    for name in names:
        path = shutil.which(name)
        if path:
            return path
    return None


def geng_shard(n, shard, shards, time_limit_s=900, flags=("-c", "-d3")):
    binary = _find_exe("geng", "nauty-geng")
    if binary is None:
        return {"target": "erdos64-geng", "n": n, "shard": shard,
                "status": "unsupported", "error": "nauty geng not installed"}
    command = [binary, "-q", *flags, str(n), f"{shard}/{shards}"]
    return _stream_graphs(command, n, Erdos64Predicate(n), shard, shards,
                          time_limit_s, "erdos64-geng")


def plantri_shard(n, shard, shards, time_limit_s=900):
    binary = _find_exe("plantri")
    if binary is None:
        return {"target": "erdos64-plantri", "n": n, "shard": shard,
                "status": "unsupported", "error": "plantri not installed"}
    # -q quiet, -g graph6 output; res/mod split as in nauty.
    command = [binary, "-q", "-g", str(n), f"{shard}/{shards}"]
    return _stream_graphs(command, n, Erdos64Predicate(n), shard, shards,
                          time_limit_s, "erdos64-plantri")


# ---------------------------------------------------------------------------
# Erdos #19 (EFL) harness validation with PySAT
# ---------------------------------------------------------------------------

def efl_random_shard(shard, shards, time_limit_s=300, seed=0, trials=200):
    """Random EFLConfigs; a witness would contradict a published theorem."""
    import random

    rng = random.Random(seed * 100003 + shard)
    predicate = Erdos19Predicate()
    start = time.monotonic()
    checked = 0
    for _ in range(trials):
        if time.monotonic() - start > time_limit_s:
            return {"target": "efl", "shard": shard, "shards": shards,
                    "status": "timeout", "configs_checked": checked}
        instance = next(predicate.random_instances(rng, 1))
        try:
            ok = predicate.holds(instance)
        except ValueError:
            continue  # malformed random config: not a mathematical witness
        checked += 1
        if not ok:
            return {"target": "efl", "shard": shard, "shards": shards,
                    "status": "witness",
                    "instance": predicate.to_jsonable(instance),
                    "configs_checked": checked,
                    "elapsed_s": round(time.monotonic() - start, 2)}
    return {"target": "efl", "shard": shard, "shards": shards,
            "status": "exhausted", "configs_checked": checked,
            "elapsed_s": round(time.monotonic() - start, 2)}


TARGETS = {
    "erdos64": {
        "requires": ("pysat",),
        "description": "Erdos #64 SAT CEGAR over n (CaDiCaL195)",
    },
    "erdos64-geng": {
        "requires": ("nauty",),
        "description": "Erdos #64 exhaustively over geng graphs",
    },
    "erdos64-plantri": {
        "requires": ("plantri",),
        "description": "Erdos #64 over maximal planar graphs",
    },
    "efl": {
        "requires": ("pysat",),
        "description": "Erdos #19 EFL colouring harness validation",
    },
    "ramsey-c9": {
        "requires": ("pysat",),
        "description": "Erdos #556 R(C_9; 3) probe at K_n (lazy CEGAR)",
    },
    "ramsey-c10": {
        "requires": ("pysat",),
        "description": "Erdos #556 R(C_10; 3) probe at K_n (lazy CEGAR)",
    },
}


def run_target(target: str, shard: int, shards: int, *, n=None,
               n_min=20, n_max=26, time_limit_s=600.0, witness_dir=None,
               seed=0, rainbow_triangle=False, log=None) -> dict:
    """Dispatch one shard; returns the summary dict (also writes witnesses)."""
    if target not in TARGETS:
        raise ValueError(f"unknown target {target!r}; known: {sorted(TARGETS)}")
    if shards < 1 or not (0 <= shard < shards):
        raise ValueError(f"bad shard {shard}/{shards}")
    log = log or (lambda message: None)

    if target == "erdos64":
        if not has_pysat():
            return {"target": target, "shard": shard, "status": "unsupported",
                    "error": "python-sat not installed"}
        results = []
        for size in range(n_min, n_max + 1):
            if size % shards != shard:
                continue
            result = cegar_erdos64(size, time_limit_s=time_limit_s, log=log)
            results.append(result)
            if result.get("status") == "witness":
                _persist_witness(result, witness_dir, seed, shard)
                break
        return {"target": target, "shard": shard, "shards": shards,
                "results": results}

    if target in ("erdos64-geng", "erdos64-plantri"):
        if n is None:
            raise ValueError(f"{target} needs --n")
        if target == "erdos64-geng":
            result = geng_shard(n, shard, shards, time_limit_s)
        else:
            result = plantri_shard(n, shard, shards, time_limit_s)
        if result.get("status") == "witness":
            _persist_witness(result, witness_dir, seed, shard)
        return result

    if target == "efl":
        if not has_pysat():
            return {"target": target, "shard": shard, "status": "unsupported",
                    "error": "python-sat not installed"}
        result = efl_random_shard(shard, shards, time_limit_s, seed)
        if result.get("status") == "witness":
            _persist_witness(result, witness_dir, seed, shard)
        return result

    if target in ("ramsey-c9", "ramsey-c10"):
        if not has_pysat():
            return {"target": target, "shard": shard, "status": "unsupported",
                    "error": "python-sat not installed"}
        if n is None:
            raise ValueError(f"{target} needs --n")
        # Local import: only this target needs the Ramsey encoder.
        from counterexample import ramsey_c9
        cycle_length = 9 if target == "ramsey-c9" else 10
        # Optional budget override (benchmarking the compiled cycle scanner):
        # the default 5M-node scan budget is what stops the CEGAR loop now.
        budget = os.environ.get("FIREHOSE_NODE_BUDGET")
        extra = {"node_budget": int(budget)} if budget else {}
        result = ramsey_c9.solve(
            n=n, cycle_length=cycle_length, solver_name="cadical195",
            time_limit_s=time_limit_s, symmetry=True,
            rainbow_triangle=rainbow_triangle, log=log, **extra)
        result["target"] = target
        result["shard"] = shard
        result["shards"] = shards
        # SAT is only persisted after an independent re-validation.
        if result.get("status") == "sat":
            _persist_witness(result, witness_dir, seed, shard)
        return result

    raise ValueError(target)  # pragma: no cover - TARGETS guards this


def _persist_witness(result: dict, witness_dir, seed, shard) -> None:
    """Re-verify with the pure predicate, then write via harness.write_witness."""
    if witness_dir is None:
        return
    if result.get("target", "").startswith("erdos64"):
        n = result["n"]
        edges = tuple(tuple(edge) for edge in result["edges"])
        instance = (n, edges)
        predicate = Erdos64Predicate(n)
        if predicate.holds(instance):
            raise ValueError("refusing to persist a non-counterexample")
        write_witness(
            SearchResult(predicate_name="erdos64", instances_checked=0,
                         witness=predicate.to_jsonable(instance), seed=seed,
                         elapsed_s=0.0, workers=1, exhausted_space=False),
            witness_dir, predicate=predicate)
    elif result.get("target") in ("ramsey-c9", "ramsey-c10"):
        # Independent re-validation: never write a colouring the pure
        # checker does not confirm (the SAT summary alone is not trusted).
        from counterexample import ramsey_c9
        coloring = [tuple(entry) for entry in result["coloring"]]
        ok, reason, _cycle = ramsey_c9.validate_witness(
            result["n"], coloring, colors=result.get("colors", 3),
            cycle_length=result["cycle_length"])
        if not ok:
            raise ValueError(
                f"refusing to persist an invalid Ramsey witness: {reason}")
        canonical = ramsey_c9.normalize_coloring(coloring)
        payload = dict(result)
        payload["coloring"] = [[i, j, c] for (i, j, c) in canonical]
        payload["witness_validated"] = True
        out = Path(witness_dir)
        out.mkdir(parents=True, exist_ok=True)
        (out / f"{result['target']}-shard{shard}.json").write_text(
            json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    else:
        out = Path(witness_dir)
        out.mkdir(parents=True, exist_ok=True)
        (out / f"{result['target']}-shard{shard}.json").write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf-8")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--target", required=True, choices=sorted(TARGETS))
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--n", type=int, default=None)
    parser.add_argument("--n-min", type=int, default=20)
    parser.add_argument("--n-max", type=int, default=26)
    parser.add_argument("--time-limit", type=float, default=600.0)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--witness-dir", default=None)
    parser.add_argument("--rainbow-triangle", action="store_true",
                        help="Ramsey search only: pin the triangle 0,1,2 to be "
                             "rainbow (SAT answers stay valid; UNSAT is then "
                             "heuristic, never a proof)")
    parser.add_argument("--out", default=None, help="write summary JSON here")
    args = parser.parse_args(argv)
    summary = run_target(
        args.target, args.shard, args.shards, n=args.n,
        n_min=args.n_min, n_max=args.n_max, time_limit_s=args.time_limit,
        witness_dir=args.witness_dir, seed=args.seed,
        rainbow_triangle=args.rainbow_triangle, log=print)
    payload = json.dumps(summary, ensure_ascii=False)
    if args.out:
        Path(args.out).write_text(payload + "\n", encoding="utf-8")
    print(payload)
    # unsupported (missing dependency) and error are workflow problems;
    # witness/exhausted/timeout are all normal sweep outcomes.
    return 2 if summary.get("status") in ("unsupported", "error") else 0


if __name__ == "__main__":
    raise SystemExit(main())
