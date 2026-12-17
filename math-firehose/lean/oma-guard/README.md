Vendored upstream `tools/oma_guard.lean` (lefttosolve2/open-math-agents).

The trusted statement guard inserted after a submission's imports by
`math-firehose/lean/verify_candidate.py`: it reads the submitted theorem and
the catalogue's statement from the environment, builds the expected type
from constants, and has the kernel type-check `theorem _ : <expected> :=
@<solution>` under a fixed heartbeat budget.

Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/tools/oma_guard.lean
Fetched: 2026-12-18 (byte-exact copy; do not edit). License: as the upstream
repository. Also see the related `tools/oma_audit.lean` upstream, used there
for value ("it asks for a value") problems.
