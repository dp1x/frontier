# Mathlib upstream facts — Minkowski determinant inequality

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: no Minkowski
  determinant-inequality entry (7 matches only: Riesz–Fischer, Minkowski's
  lattice/second/Hlawka theorems, Sylvester's law of inertia for quadratic
  forms, Hasse–Minkowski, Brunn–Minkowski).
- `mathlib4` recursive tree API at `master` (`3b6ff0bc4f55`, 9,596 blob
  paths, `truncated: false`): no Haynsworth/Fischer/Oppenheim/Minkowski matrix
  paths (10 `inertia` paths are all `RamificationInertia`).
- `mathlib4` code search (`search/code`): `minkowski_det` 0,
  `Minkowski PosSemidef` 0, `Minkowski determinant` 5 (unrelated); no result
  list truncated.
- `mathlib4` open PRs and issues (`search/issues`, 12 queries over Haynsworth,
  Fischer determinant, Oppenheim hadamard, Minkowski determinant, Hadamard
  product determinant, matrix inertia): all total counts 0.
- No complete Lean 4 proof of the locked complex statement was found in
  `mathlib4` or an open `mathlib4` PR. Related Mathlib infrastructure exists:
  the Hermitian spectral theorem, `PosSemidef` determinant/order lemmas,
  `CFC.sqrt`, and `Real.geom_mean_le_arith_mean`.

## Live 4-check absence gate (2026-12-27)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and
open-math-agents are `truncated: true`; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `TauCetiProject/TauCeti` (tree 53,064 paths, `truncated: true`; code search
  `minkowski_det` 0, `Minkowski PosSemidef` 9, `Minkowski determinant` 48):
  **external overlap disclosed**: `TauCeti/Analysis/Matrix/MinkowskiDeterminant.lean`
  (164 lines, 0 banned tokens) proves `PosSemidef.det_rpow_add_det_rpow_le`
  for `Matrix n n ℝ`, plus `IsPositive.det_rpow_add_det_rpow_le` for linear
  maps and `concaveOn_det_rpow`; this is real-only and not in Mathlib.
  `TauCeti/LinearAlgebra/IntegralLattice/PosDef/Minkowski.lean` (295 lines,
  0 banned) is the lattice second-theorem material.
- `LeanPool/lean-pool` (tree 54,307, `truncated: true`; code search
  `minkowski_det` 1, `Minkowski PosSemidef` 11, `Minkowski determinant` 41):
  unrelated Minkowski-named geometry/number-theory files.
- `math-proof/lemma` (tree 38,880, `truncated: true`; code search
  `minkowski_det` 0, `Minkowski PosSemidef` 0, `Minkowski determinant` 5):
  unrelated convex/arithmetic geometry files.
- `facebookresearch/atlas-lean` (tree 67,277, `truncated: true`): all path
  and code search counts 0.
- `lefttosolve2/open-math-agents` (tree 56,653, `truncated: true`; code search
  `minkowski_det` 0, `Minkowski PosSemidef` 8, `Minkowski determinant` 138
  with returned list truncated): `minkowski-product-linear-forms` files are
  unrelated integer linear-forms work.
- Tree truncation flags and per-query counts are recorded in
  `VERIFICATION.json` (`absence_gate_summary`); absence in truncated
  retrievals is not proof of absence.

## Formal declaration

The locked statement is in `Challenge.lean` (with `open scoped Matrix ComplexOrder`
added because Mathlib v4.36.0 requires `ComplexOrder` for `PosSemidef` over `ℂ`):

```lean
open scoped Matrix ComplexOrder

theorem minkowski_det_inequality {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.det).re ^ ((n : ℝ)⁻¹) + (B.det).re ^ ((n : ℝ)⁻¹) ≤
      ((A + B).det).re ^ ((n : ℝ)⁻¹)
```

Scope: all `n > 0`, complex positive semidefinite `A` and `B` (including
singular matrices), with real parts of determinants raised to the real power
`1/n`.

## Proof method (summary)

1. `PSD.lean` establishes determinant realness/nonnegativity from the
   Hermitian spectral theorem, the `T - 1` determinant lower bound, and
   monotonicity `Y.det.re <= X.det.re` when `X - Y` is PSD, using a
   `CFC.sqrt` congruence and eigenvector norm computations.
2. `GeomMean.lean` proves the finite AM-GM specialization and Chrystal's
   inequality `1 + (∏ xᵢ)^(1/n) <= (∏ (1 + xᵢ))^(1/n)` by applying AM-GM to
   `yᵢ = (1 + xᵢ)⁻¹` and `1 - yᵢ` and summing the two geometric-mean bounds.
3. `Main.lean` splits on `det(A).re = 0`: in the singular case, PSD
   determinant monotonicity gives `det(B).re <= det(A + B).re` and
   `rpow_le_rpow` finishes. Otherwise `A` is invertible; write `S = CFC.sqrt A`,
   `T = S⁻¹ B S⁻¹`, prove `A + B = S (1 + T) S` and the determinant identities
   `det A = det(S)²`, `det B = det(S)² det T`, `det(A+B) = det(S)² det(1+T)`,
   diagonalize `T` via the spectral theorem to get
   `det(1+T) = ∏ (1 + λᵢ)`, and apply Chrystal's inequality together with
   `Real.mul_rpow`.
4. `Solution.lean` restates the root-namespace theorem.

## External-overlap / attribution caveat

- TauCeti has a real-matrix version
  `TauCeti/Analysis/Matrix/MinkowskiDeterminant.lean` (164 lines, 0 banned
  tokens; `PosSemidef.det_rpow_add_det_rpow_le`, `concaveOn_det_rpow`) and
  lattice second-theorem files; these are disclosed and are not in Mathlib.
- No proof text from TauCeti was copied; this project proves the locked
  complex statement from Mathlib APIs.
- Statement note: `open scoped Matrix ComplexOrder` was added to `Challenge.lean`
  because `PosSemidef` on `Matrix ... ℂ` requires the scoped `ComplexOrder`
  instance in Mathlib v4.36.0; the theorem statement itself is unchanged.

## CI facts

- Certified at commit `106997dd2d5a00c99cf1014e974a4c4552d12b70` by run <https://github.com/dp1x/frontier/actions/runs/52110987412>.
- Reject-sorry smoke run: dispatch 52109408476 (<https://github.com/dp1x/frontier/actions/runs/52109408476>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,260 (build log)
- comparator Solution build jobs: 18,257 (comparator log)
- lean4lean checked declarations: 38,396
- con-leche accepted declarations: 38,395
- con-ron accepted declarations: 38,395
- build log warning lines: 7
- comparator log warning lines: 7
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge`, `GeomMean`, `PSD`) plus the intentional `Challenge.lean`
  `sorry`; no proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
