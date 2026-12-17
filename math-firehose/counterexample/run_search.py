"""CLI for one counterexample search salvo.

Examples
--------
    python math-firehose/counterexample/run_search.py --predicate ramsey --n 5 \
        --mode random --seconds 10 --workers 4 --seed 1 \
        --witness-dir math-firehose/witnesses
    python math-firehose/counterexample/run_search.py \
        --predicate ramsey6exhaustive --mode exhaustive --seed 0
    python math-firehose/counterexample/run_search.py --predicate sidon12 \
        --mode random --seconds 5 --workers 2 --seed 7 \
        --witness-dir R:\firehose\cex-witnesses

Prints exactly one JSON summary line to stdout (diagnostics, if any,
go to stderr) and exits 0 when the search completes, whether or not a
witness was found.  ``--n`` selects the K_n size for
``--predicate ramsey`` only and defaults to 5; the named predicates
(``ramsey5``, ``ramsey6exhaustive``, ``sidon12``, ``sumfree10``) have
fixed domains.  ``--seconds`` is the random-mode time budget
(ignored in exhaustive mode, which is bounded by the space size or
``--max-instances``).  A witness file is written (after
re-verification in ``harness.write_witness``) only when a witness is
found; search progress logs always go to the scratch directory
(``$FIREHOSE_SCRATCH/cex`` else ``R:\\firehose\\cex``).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

# Make the ``counterexample`` package importable when run as a script
# from any cwd (script dir goes on sys.path, its parent may not).
_HERE = Path(__file__).resolve().parent
_PARENT = _HERE.parent
if str(_PARENT) not in sys.path:
    sys.path.insert(0, str(_PARENT))

from counterexample.harness import search, write_witness  # noqa: E402
from counterexample.predicates import PREDICATES, get_predicate, make_ramsey  # noqa: E402


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--predicate",
        required=True,
        choices=sorted(PREDICATES),
        help="registered predicate name (see counterexample.predicates)",
    )
    parser.add_argument(
        "--n",
        type=int,
        default=None,
        help="K_n size for --predicate ramsey (default 5); ignored otherwise",
    )
    parser.add_argument(
        "--mode", choices=["random", "exhaustive"], default="random"
    )
    parser.add_argument(
        "--seconds",
        type=float,
        default=10.0,
        help="random-mode time budget in seconds (default 10)",
    )
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument(
        "--max-instances",
        type=int,
        default=None,
        help="instance cap (random mode: overrides an unbounded run)",
    )
    parser.add_argument(
        "--witness-dir",
        default="math-firehose/witnesses",
        help="directory for a re-verified witness file (default: %(default)s)",
    )
    return parser


def main(argv=None) -> int:
    args = _build_parser().parse_args(argv)

    if args.predicate == "ramsey":
        predicate = make_ramsey(args.n if args.n is not None else 5)
    else:
        predicate = get_predicate(args.predicate)
        if args.n is not None:
            print(
                f"warning: --n ignored for fixed predicate {args.predicate!r}",
                file=sys.stderr,
            )

    result = search(
        predicate,
        mode=args.mode,
        seed=args.seed,
        max_instances=args.max_instances,
        time_budget_s=args.seconds if args.mode == "random" else None,
        workers=args.workers,
    )

    witness_path = None
    if result.witness is not None:
        witness_path = write_witness(result, args.witness_dir)

    summary = {
        "predicate": result.predicate_name,
        "mode": args.mode,
        "instances_checked": result.instances_checked,
        "witness": result.witness,
        "seed": result.seed,
        "workers": result.workers,
        "elapsed_s": result.elapsed_s,
        "exhausted_space": result.exhausted_space,
        "witness_path": str(witness_path) if witness_path is not None else None,
    }
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
