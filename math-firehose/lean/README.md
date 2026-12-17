# math-firehose/lean — CI-only exact-format verification project

This Lake project exists so `.github/workflows/math-firehose.yml` can
kernel-check **the exact files the upstream OMA flow would submit** (not
helper files):

- `proofs/<id>.lean`:
  `theorem OMA.solution : type_of% @<id> := by ...` (or `OMA.disproof`)
- `proofs/<X>.R<n>.H<k>.lean`:
  `theorem OMA.solution : OMA.R_<X>_R<n>.H<k> := by ...`
- `reductions/<X>.R<n>.lean`: `namespace OMA.R_<X>_R<n>` with
  `def H1 : Prop := ...` and `theorem main : H1 → ... → type_of% @<X>`

It mirrors `tools/check.sh` of `lefttosolve2/open-math-agents`:

- Toolchain: `leanprover/lean4:v4.33.1` (matches
  `formal-conjectures@9097e2f90e66…/lean-toolchain`).
- Dependency: `google-deepmind/formal-conjectures` at rev
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Merged submission libraries `OMAStatements` (`S_<san>` modules) and
  `OMAReductions` (`R_<san>` modules), staged from
  `math-firehose/lean/oma/{statements,reductions}/` by
  `math-firehose/stage_oma.py` (generated, gitignored, `autoImplicit` as in
  `check.sh`).
- The trusted `#oma_guard` statement guard (`oma-guard/oma_guard.lean`,
  vendored from the upstream `tools/oma_guard.lean`) is inserted after the
  submission's imports, and only the submitted theorem's `#print axioms`
  report is audited (`{propext, Classical.choice, Quot.sound}`).

CI flow (`math-firehose/lean/verify_candidate.py`): stage libraries ->
`lake build <each non-Mathlib import>` -> guard + compile the submission ->
require `OMA guard: ok` and the axiom allowlist.

**Do not build this locally by default.** Per the Frontier storage/compute
rules, Mathlib/formal-conjectures builds belong on GitHub Actions runners.
A local attempt on 2026-12-18 (12 GB RAM host) was aborted: a full mathlib
clone exhausted memory in git index-pack, and the local v4.33.1 toolchain
install was corrupt until reinstalled. Lean verification is CI-only.
