# Mathlib PR facts — Brauer–Nesbitt (`Q4958227`)

Collected 2026-12-24 via `gh api` / loogle (`curl`, ≤3 req/30 s).

- `Q4958227` in mathlib4 `docs/1000.yaml`: `title: Brauer–Nesbitt theorem` only (no decl/decls/url).
- PR search `Brauer Nesbitt type:pr`: 0 open PRs.
- `CompositionSeries (X) [Lattice X] [JordanHolderLattice X]`: 38 loogle hits; `CompositionSeries.Equivalent`, `.length_eq`, `jordan_holder` exist. Accessor: `s.toFun : Fin (s.length+1) → X` (RelSeries `CoeFun`).
- `Algebra.lsmul (R) (B) (M) : A →ₐ[R] (M →ₗ[R] M)` requires `[SMulCommClass A B M]`; here `B = k`. Module `Mathlib/Algebra/Algebra/Tower.lean`.
- `IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing`: 3 code hits (Artin–Wedderburn decomposition).
- `IsSemisimpleRing`: 16 code hits. Jacobson+nilpotent: 14 hits (exact lemma names to pin during formalization).
