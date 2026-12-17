"""Stage vendored OMA submission libraries into the math-firehose Lake project.

This mirrors what ``tools/check.sh`` of ``lefttosolve2/open-math-agents`` does
before compiling a submission (``configure_library`` / ``copy_library``):

* ``lean/oma/reductions/<X>.R<n>.lean`` -> ``OMAReductions/R_<san>.lean``
* ``lean/oma/statements/<id>.lean``     -> ``OMAStatements/S_<san>.lean``

where ``san`` keeps ``[A-Za-z0-9]`` and maps every other character to ``_``
(``mo-301039.R1`` -> ``R_mo_301039_R1``). The staged directories are generated
output: they are cleaned on every run and are gitignored.

Usage:
    python math-firehose/stage_oma.py [--lean-dir math-firehose/lean]
"""

from __future__ import annotations

import argparse
import re
import shutil
import sys
from pathlib import Path

LIBS = (
    # (source subdirectory, module prefix, Lake library, metadata key)
    ("statements", "S_", "OMAStatements"),
    ("reductions", "R_", "OMAReductions"),
)


def san(name: str) -> str:
    """Module-name sanitiser used by upstream tools/check.sh."""
    return re.sub(r"[^A-Za-z0-9]", "_", name)


def stage(lean_dir: str | Path) -> dict[str, list[str]]:
    """Regenerate OMAStatements/ and OMAReductions/ under ``lean_dir``.

    Returns ``{library: [staged module names]}``. Raises OSError on copy
    failure; a missing source directory stages an empty library.
    """
    root = Path(lean_dir)
    staged: dict[str, list[str]] = {}
    for subdir, prefix, library in LIBS:
        source = root / "oma" / subdir
        target = root / library
        if target.exists():
            shutil.rmtree(target)
        target.mkdir(parents=True)
        modules: list[str] = []
        if source.is_dir():
            for path in sorted(source.glob("*.lean")):
                module = f"{prefix}{san(path.stem)}.lean"
                shutil.copyfile(path, target / module)
                modules.append(module)
        staged[library] = modules
    return staged


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--lean-dir",
        default=str(Path(__file__).resolve().parent / "lean"),
        help="Lake project directory (default: math-firehose/lean)",
    )
    args = parser.parse_args(argv)
    try:
        staged = stage(args.lean_dir)
    except OSError as exc:
        print(f"stage_oma: {exc}", file=sys.stderr)
        return 1
    for library, modules in staged.items():
        print(f"{library}: {len(modules)} module(s) staged")
        for module in modules:
            print(f"  {module}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
