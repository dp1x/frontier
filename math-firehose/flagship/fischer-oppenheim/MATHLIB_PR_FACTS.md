# Mathlib upstream facts — Fischer and Oppenheim determinant inequalities

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: no Fischer or Oppenheim
  determinant-inequality entry (7 matches only: Riesz–Fischer, Minkowski's
  lattice/second/Hlawka theorems, Sylvester's law of inertia for quadratic
  forms, Hasse–Minkowski, Brunn–Minkowski).
- `mathlib4` recursive tree API at `master` (`3b6ff0bc4f55`, 9,596 blob
  paths, `truncated: false`): no Haynsworth/Fischer/Oppenheim/Minkowski matrix
  paths (10 `inertia` paths are all `RamificationInertia`).
- `mathlib4` code search (`search/code`): `Fischer determinant` 1
  (`docs/1000.yaml` only), `Oppenheim hadamard` 0; no result list truncated.
- `mathlib4` open PRs and issues (`search/issues`, 12 queries over Haynsworth,
  Fischer determinant, Oppenheim hadamard, Minkowski determinant, Hadamard
  product determinant, matrix inertia): all total counts 0.
- No complete Lean 4 proof of the locked conjunction was found in `mathlib4`
  or an open `mathlib4` PR. Related Mathlib infrastructure exists: the
  Hermitian spectral theorem, `PosSemidef` Schur-complement lemmas, and
  `Matrix.PosSemidef.hadamard` (Schur product theorem); our proof also uses
  `CFC.sqrt` for matrix monotonicity.

## Live 4-check absence gate (2026-12-27)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and
open-math-agents are `truncated: true`; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `TauCetiProject/TauCeti` (tree 53,064 paths, `truncated: true`; code search
  Fischer determinant 17, Oppenheim hadamard 1): **external overlaps
  disclosed**:
  `TauCeti/Analysis/Matrix/PosSemidef/Oppenheim.lean` (145 lines, 0 banned
  tokens; `PosSemidef.det_mul_prod_diag_le_det_hadamard`, exact Oppenheim
  inequality over `RCLike`),
  `TauCeti/Analysis/Matrix/PosSemidef/Determinant.lean` (664 lines, 0 banned;
  `PosSemidef.det_fromBlocks_le`, `det_mul_det_le_det_fromBlocks_add`,
  `det_toBlock_le_mul`), and
  `TauCeti/Analysis/InnerProductSpace/Gram/Fischer.lean` (85 lines, 0 banned;
  Gram Hadamard–Fischer/Koteljanskii).
- `LeanPool/lean-pool` (tree 54,307, `truncated: true`; code search Fischer
  determinant 13, Oppenheim hadamard 0): no target hit for Oppenheim.
- `math-proof/lemma` (tree 38,880, `truncated: true`; code search Fischer
  determinant 1, Oppenheim hadamard 0): no target proof.
- `facebookresearch/atlas-lean` (tree 67,277, `truncated: true`): all path
  and code search counts 0.
- `lefttosolve2/open-math-agents` (tree 56,653, `truncated: true`; code search
  Fischer determinant 6, Oppenheim hadamard 2 unrelated): no target proof.
- Tree truncation flags and per-query counts are recorded in
  `VERIFICATION.json` (`absence_gate_summary`); absence in truncated
  retrievals is not proof of absence.

## Formal declaration

The locked statement is in `Challenge.lean` (with `open scoped Matrix ComplexOrder`
added because Mathlib v4.36.0 requires `ComplexOrder` for `PosSemidef` over `ℂ`):

```lean
open scoped Matrix ComplexOrder

theorem fischer_and_oppenheim :
    (∀ {m n : ℕ}
      (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
      (C : Matrix (Fin n) (Fin n) ℂ),
      (Matrix.fromBlocks A B Bᴴ C).PosSemidef →
      ((Matrix.fromBlocks A B Bᴴ C).det).re ≤ (A.det).re * (C.det).re) ∧
    (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ),
      A.PosSemidef → B.PosSemidef →
      (A.det).re * ∏ i : Fin n, (B i i).re ≤ ((A.hadamard B).det).re)
```

Scope: all `m n : ℕ` (including singular and `0×0` matrices), complex
positive semidefinite blocks, real parts of determinants; no positive
definiteness or invertibility hypothesis.

## Proof method (summary)

1. `SchurProduct.lean` proves determinant realness/nonnegativity from the
   Hermitian spectral theorem, `psd_ker_iff`, `Matrix.PosSemidef.hadamard`,
   a determinant lower bound for `T - 1` PSD using eigenvector norm
   normalization, and determinant monotonicity under a PSD difference via
   `CFC.sqrt` congruence.
2. `Fischer.lean` handles singular `A` with the kernel test vector and
   invertible `A` by the Schur congruence
   `Pᴴ (fromBlocks A B Bᴴ C) P = fromBlocks A 0 0 (C - Bᴴ A⁻¹ B)` with
   `det P = 1`, then combines block determinant factorization with the
   congruence determinant bound.
3. `DetBlock.lean` proves the block Hadamard-product lemma and a last-entry
   determinant linearity formula on `Fin (n+1)`.
4. `Oppenheim.lean` inducts on `n`, splits indices with `finSumFinEquiv`,
   applies the Schur complement `S = α - aᴴ A₀⁻¹ a`, decomposes
   `A' = A₁' + A₂'`, updates the final determinant entry, and uses the
   induction hypothesis and scalar nonnegativity.
5. `Main.lean` packages the two theorems in the locked conjunction.

## External-overlap / attribution caveat

- TauCeti has an exact Oppenheim Hadamard-product inequality over `RCLike`
  (`Analysis/Matrix/PosSemidef/Oppenheim.lean`, 145 lines, 0 banned tokens),
  block determinant lemmas (`Analysis/Matrix/PosSemidef/Determinant.lean`, 664
  lines, 0 banned), and Gram Fischer/Koteljanskii material
  (`Analysis/InnerProductSpace/Gram/Fischer.lean`, 85 lines, 0 banned); these
  are disclosed and are not in Mathlib.
- No proof text from these external repositories was copied; this project
  proves the locked complex statement from Mathlib APIs.
- Statement note: `open scoped Matrix ComplexOrder` was added to `Challenge.lean`
  because `PosSemidef` on `Matrix ... ℂ` requires the scoped `ComplexOrder`
  instance in Mathlib v4.36.0; the theorem statement itself is unchanged.

## CI facts

- Certified at commit `c02b1d8fb70c15d394fbfe209609a0e3b7731d22` by run <https://github.com/dp1x/frontier/actions/runs/52108208429>.
- Reject-sorry smoke run: dispatch 52103811016 (<https://github.com/dp1x/frontier/actions/runs/52103811016>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,264 (build log)
- comparator Solution build jobs: 18,261 (comparator log)
- lean4lean checked declarations: 39,266
- con-leche accepted declarations: 39,265
- con-ron accepted declarations: 39,265
- build log warning lines: 6
- comparator log warning lines: 6
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports,
  the intentional `Challenge.lean` `sorry`, and one unused-simp-argument
  linter notice in `Oppenheim.lean`; no proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
