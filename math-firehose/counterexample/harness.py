"""Search harness: serial + parallel counterexample search and witnesses.

Design
------
``search(predicate, ...)`` walks instances of a predicate (see
``predicates`` module) and stops at the first *witness* -- an instance
with ``holds(instance) is False`` -- or when its instance cap, time
budget, or (exhaustive mode) the whole bounded space is exhausted.

Modes
-----
``mode="exhaustive"``
    Serial enumeration in the predicate's canonical order.  Always
    deterministic; ``exhausted_space`` is True only if the iterator
    ran to completion with no witness.
``mode="random"``
    Instances drawn from a ``random.Random(seed)`` stream.
    ``exhausted_space`` is always False (a random sample proves nothing
    about unsearched instances).

Parallel random search (``workers > 1``, random mode only)
-----------------------------------------------------------
Work is split into chunks of ``_CHUNK_SIZE`` instances, submitted in
rounds of at most ``workers`` chunks to a
``concurrent.futures.ProcessPoolExecutor``.  Each chunk gets its own
seed drawn in order from ``random.Random(seed)`` (chunk seeds are
therefore deterministic for a given master seed), and each worker
checks its chunk with a fresh predicate instance looked up by name in
the registry -- workers receive only plain data (name, seed, count) so
nothing unpicklable crosses the process boundary.

Fallback: Windows process pools use *spawn*, which can fail (import
errors in the child, broken pipe, restricted environments).  Any pool
failure discards the partial parallel tally and re-runs the identical
search serially with the same seed; a ``parallel_fallback`` JSONL event
records the reason and the result's ``workers`` field reports the
*effective* worker count (1 after fallback).  Exhaustive mode is always
serial (canonical order matters), reported the same way when
``workers > 1`` is requested.

Progress logging
----------------
One JSONL event per line is appended to
``<scratch>/<predicate_name>-<seed>.jsonl`` where ``<scratch>`` is
``scratch_dir`` if given, else ``$FIREHOSE_SCRATCH/cex``, else
``R:\\firehose\\cex``.  Logging failures (e.g. no ``R:`` drive) never
abort a search.  Nothing outside the scratch directory is written by
``search``; the only other write path is ``write_witness``.

Witnesses
---------
``write_witness`` re-verifies a result before writing: it rebuilds the
predicate from the registry by ``result.predicate_name``, converts the
JSON witness back to canonical form, and raises ``ValueError`` unless
``holds(witness) is False``.  Tampered or stale witnesses are never
written.
"""

from __future__ import annotations

import json
import os
import random
import time
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from pathlib import Path

try:  # package import (normal) -- counterexample.harness
    from .predicates import PREDICATES, get_predicate
except ImportError:  # top-level import (script dir on sys.path)
    from predicates import PREDICATES, get_predicate  # type: ignore[no-redef]

__all__ = [
    "DEFAULT_RANDOM_MAX_INSTANCES",
    "SearchResult",
    "default_scratch_dir",
    "resolve_predicate",
    "search",
    "write_witness",
]

DEFAULT_RANDOM_MAX_INSTANCES = 10_000
_CHUNK_SIZE = 512
_PROGRESS_EVERY = 1024
_DEADLINE_CHECK_EVERY = 256


@dataclass
class SearchResult:
    """Outcome of one ``search`` run.

    ``witness`` is JSON-serialisable plain data (lists) or ``None``.
    ``workers`` is the effective worker count actually used.
    ``exhausted_space`` is True only when an exhaustive search covered
    the predicate's whole bounded space without finding a witness.
    """

    predicate_name: str
    instances_checked: int
    witness: object | None
    seed: int
    elapsed_s: float
    workers: int
    exhausted_space: bool


def default_scratch_dir() -> Path:
    """Scratch root: ``$FIREHOSE_SCRATCH`` else ``R:\\firehose``, + ``cex``."""
    root = os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose"
    return Path(root) / "cex"


def resolve_predicate(predicate):
    """Accept a predicate instance or a registered name; return an instance."""
    if isinstance(predicate, str):
        return get_predicate(predicate)
    for attr in ("name", "holds", "exhaustive_instances", "random_instances"):
        if not hasattr(predicate, attr):
            raise TypeError(f"predicate object lacks {attr!r}: {predicate!r}")
    return predicate


class _JsonlLogger:
    """Append-only JSONL progress log; silently disables itself on OSError."""

    def __init__(self, path: Path) -> None:
        self._fh = None
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            self._fh = open(path, "a", encoding="utf-8")
        except OSError:
            self._fh = None

    def emit(self, event: dict) -> None:
        if self._fh is None:
            return
        try:
            self._fh.write(json.dumps(event) + "\n")
            self._fh.flush()
        except OSError:
            self._fh = None

    def close(self) -> None:
        if self._fh is not None:
            try:
                self._fh.close()
            finally:
                self._fh = None


def _search_random_chunk(task):
    """Worker entry point (top-level so ProcessPoolExecutor can pickle it).

    ``task`` is ``(predicate_name, chunk_seed, count)``; returns
    ``(witness_jsonable_or_None, instances_checked_in_chunk)``.
    """
    predicate_name, chunk_seed, count = task
    predicate = get_predicate(predicate_name)
    rng = random.Random(chunk_seed)
    checked = 0
    for instance in predicate.random_instances(rng, count):
        checked += 1
        if not predicate.holds(instance):
            return predicate.to_jsonable(instance), checked
    return None, checked


def _search_serial(predicate, mode, seed, max_instances, deadline, logger, start):
    """Serial core; returns ``(witness, checked, exhausted_space)``."""
    if mode == "exhaustive":
        instances = predicate.exhaustive_instances()
    else:
        instances = predicate.random_instances(random.Random(seed), max_instances)

    checked = 0
    exhausted = False
    iterator = iter(instances)
    while True:
        try:
            instance = next(iterator)
        except StopIteration:
            exhausted = mode == "exhaustive"
            break
        if max_instances is not None and checked >= max_instances:
            break
        if (
            deadline is not None
            and checked > 0
            and checked % _DEADLINE_CHECK_EVERY == 0
            and time.monotonic() >= deadline
        ):
            break
        checked += 1
        if not predicate.holds(instance):
            return predicate.to_jsonable(instance), checked, False
        if checked % _PROGRESS_EVERY == 0:
            logger.emit(
                {
                    "event": "progress",
                    "instances_checked": checked,
                    "elapsed_s": time.monotonic() - start,
                }
            )
    return None, checked, exhausted


def _search_parallel_random(
    predicate_name, seed, max_instances, deadline, logger, start, workers
):
    """Parallel random core; returns ``(witness, checked)`` or raises.

    Raises whatever the pool raises so the caller can fall back to the
    serial path (see module docstring for the fallback contract).
    """
    seed_rng = random.Random(seed)
    checked = 0
    witness = None
    remaining = max_instances  # None means "until the deadline"
    executor = ProcessPoolExecutor(max_workers=workers)
    try:
        while witness is None:
            if remaining is not None and remaining <= 0:
                break
            if deadline is not None and time.monotonic() >= deadline:
                break
            futures = []
            for _ in range(workers):
                if remaining is not None and remaining <= 0:
                    break
                n_chunk = _CHUNK_SIZE if remaining is None else min(_CHUNK_SIZE, remaining)
                chunk_seed = seed_rng.getrandbits(63)
                futures.append(
                    executor.submit(
                        _search_random_chunk, (predicate_name, chunk_seed, n_chunk)
                    )
                )
                if remaining is not None:
                    remaining -= n_chunk
            if not futures:
                break
            for future in futures:
                chunk_witness, chunk_checked = future.result()
                checked += chunk_checked
                if chunk_witness is not None:
                    witness = chunk_witness
                    break
            logger.emit(
                {
                    "event": "progress",
                    "instances_checked": checked,
                    "elapsed_s": time.monotonic() - start,
                }
            )
    finally:
        try:
            executor.shutdown(wait=True, cancel_futures=True)
        except TypeError:  # very old Python without cancel_futures
            executor.shutdown(wait=True)
    return witness, checked


def search(
    predicate,
    mode: str = "random",
    seed: int = 0,
    max_instances: int | None = None,
    time_budget_s: float | None = None,
    workers: int = 1,
    scratch_dir=None,
) -> SearchResult:
    """Search ``predicate``'s instance space for a counterexample.

    ``predicate`` may be a predicate instance or a registered name.
    Random mode with neither ``max_instances`` nor ``time_budget_s``
    defaults to ``DEFAULT_RANDOM_MAX_INSTANCES`` instances so a bare
    call always terminates.  See the module docstring for parallel
    chunking, Windows-spawn fallback, and logging behaviour.
    """
    if mode not in ("random", "exhaustive"):
        raise ValueError(f"mode must be 'random' or 'exhaustive', got {mode!r}")
    if workers < 1:
        raise ValueError(f"workers must be >= 1, got {workers}")
    if max_instances is not None and max_instances < 0:
        raise ValueError(f"max_instances must be >= 0, got {max_instances}")
    if time_budget_s is not None and time_budget_s < 0:
        raise ValueError(f"time_budget_s must be >= 0, got {time_budget_s}")

    pred = resolve_predicate(predicate)
    if mode == "random" and max_instances is None and time_budget_s is None:
        max_instances = DEFAULT_RANDOM_MAX_INSTANCES

    scratch = Path(scratch_dir) if scratch_dir is not None else default_scratch_dir()
    logger = _JsonlLogger(scratch / f"{pred.name}-{seed}.jsonl")
    start = time.monotonic()
    deadline = None if time_budget_s is None else start + time_budget_s
    effective_workers = 1
    witness = None
    checked = 0
    exhausted = False
    try:
        logger.emit(
            {
                "event": "start",
                "predicate": pred.name,
                "mode": mode,
                "seed": seed,
                "workers_requested": workers,
                "max_instances": max_instances,
                "time_budget_s": time_budget_s,
            }
        )
        if workers > 1 and mode == "random":
            try:
                witness, checked = _search_parallel_random(
                    pred.name, seed, max_instances, deadline, logger, start, workers
                )
                effective_workers = workers
            except Exception as exc:  # Windows spawn / pool failure: go serial
                logger.emit(
                    {
                        "event": "parallel_fallback",
                        "reason": f"{type(exc).__name__}: {exc}"[:300],
                        "fallback": "serial, same seed",
                    }
                )
                witness, checked, exhausted = _search_serial(
                    pred, mode, seed, max_instances, deadline, logger, start
                )
                effective_workers = 1
        else:
            if workers > 1:  # exhaustive mode is serial by design
                logger.emit(
                    {
                        "event": "parallel_fallback",
                        "reason": "exhaustive mode runs serially in canonical order",
                        "fallback": "serial",
                    }
                )
            witness, checked, exhausted = _search_serial(
                pred, mode, seed, max_instances, deadline, logger, start
            )

        elapsed = time.monotonic() - start
        if witness is not None:
            logger.emit(
                {
                    "event": "witness_found",
                    "instances_checked": checked,
                    "witness": witness,
                    "elapsed_s": elapsed,
                }
            )
        logger.emit(
            {
                "event": "complete",
                "predicate": pred.name,
                "instances_checked": checked,
                "witness_found": witness is not None,
                "exhausted_space": exhausted,
                "workers_effective": effective_workers,
                "elapsed_s": elapsed,
            }
        )
        return SearchResult(
            predicate_name=pred.name,
            instances_checked=checked,
            witness=witness,
            seed=seed,
            elapsed_s=elapsed,
            workers=effective_workers,
            exhausted_space=exhausted,
        )
    finally:
        logger.close()


def write_witness(result: SearchResult, out_dir, predicate=None):
    """Re-verify ``result.witness`` and write it as JSON; return the path.

    Returns ``None`` when there is no witness.  Raises ``ValueError``
    if the predicate name is unknown or if re-verification fails
    (``holds(witness)`` is not False) -- unverified witnesses are never
    written.  ``predicate`` may override registry resolution (useful
    for unregistered predicate instances); ``result.predicate_name``
    still names the written file and checker string.
    """
    if result.witness is None:
        return None
    if predicate is None:
        if result.predicate_name not in PREDICATES:
            raise ValueError(
                f"unknown predicate {result.predicate_name!r}; known: {sorted(PREDICATES)}"
            )
        pred = get_predicate(result.predicate_name)
    else:
        pred = resolve_predicate(predicate)
    try:
        canonical = pred.from_jsonable(result.witness)
        reverified = pred.holds(canonical)
    except Exception as exc:
        raise ValueError(f"witness cannot be re-checked: {exc}") from exc
    if reverified:
        raise ValueError(
            f"witness re-verification failed for {result.predicate_name!r}: "
            "holds(witness) is True, so it is not a counterexample"
        )
    payload = {
        "predicate": result.predicate_name,
        "witness": pred.to_jsonable(canonical),
        "instances_checked": result.instances_checked,
        "seed": result.seed,
        "workers": result.workers,
        "elapsed_s": result.elapsed_s,
        "checker": f"predicates.{result.predicate_name}.holds",
    }
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    path = out / f"{result.predicate_name}-seed{result.seed}.json"
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return path
