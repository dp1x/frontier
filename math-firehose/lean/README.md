# math-firehose/lean — CI-only verification project

This Lake project exists so `.github/workflows/math-firehose.yml` can
kernel-check staged candidates (`math-firehose/candidates/*.lean`) against
the **pinned** upstream statements:

- Toolchain: `leanprover/lean4:v4.33.1` (matches
  `formal-conjectures@9097e2f90e66…/lean-toolchain`, verified 2026-12-18).
- Dependency: `google-deepmind/formal-conjectures` at rev
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (the Left-to-Solve upstream
  pin from `data/catalog.json` / `/api/problems`).

CI flow: `lake update` -> `lake exe cache get!` (Mathlib oleans) ->
`lake build <module>` for every module imported by a candidate -> 
`lake env lean <candidate>` -> `#print axioms` allowlist gate
(`propext`, `Classical.choice`, `Quot.sound` only).

**Do not build this locally by default.** Per the Frontier storage/compute
rules, Mathlib/formal-conjectures builds belong on GitHub Actions runners;
a local build pulls ~10 GB and must never run in parallel on this host.
The one serialized local exception requires >= 15 GB free on `C:` and a
single shared cache (`LAKE_ARTIFACT_CACHE=true`,
`LAKE_CACHE_DIR=C:\LeanCache\lake`), and must be deleted in-session.
