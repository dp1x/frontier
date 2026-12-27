# Minkowski determinant inequality

Flagship Lean project for Minkowski's determinant inequality for complex
positive semidefinite matrices: for `n > 0` and `A, B` positive semidefinite,
`det(A.re)^(1/n) + det(B.re)^(1/n) <= det((A + B).re)^(1/n)`. Valid for all
`n > 0`, including singular `A` and `B`.

```lean
open scoped Matrix ComplexOrder

theorem minkowski_det_inequality {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.det).re ^ ((n : ℝ)⁻¹) + (B.det).re ^ ((n : ℝ)⁻¹) ≤
      ((A + B).det).re ^ ((n : ℝ)⁻¹)
```

**Statement note (prompt inaccuracy):** the supplied statement used
`PosSemidef` on `Matrix ... ℂ`, which in Mathlib v4.36.0 requires the scoped
order instance `ComplexOrder`; `open scoped Matrix ComplexOrder` was added in
`Challenge.lean` and `Solution.lean` without changing the theorem statement.

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/Minkowski/PSD.lean` (143 lines): positive-semidefinite determinant realness/nonnegativity and eigenvalue-product lemmas from the Hermitian spectral theorem, the `T - 1` determinant lower bound, and the `CFC.sqrt` congruence determinant monotonicity `psd_sub_det_le`.
- `Solution/Minkowski/GeomMean.lean` (85 lines): AM-GM specialization `geom_mean_le_arith_mean_fin` and Chrystal's product inequality `chrystal_prod` for nonnegative reals via weighted AM-GM on `y i = (1 + x i)⁻¹` and `1 - y i`.
- `Solution/Minkowski/Main.lean` (162 lines): spectral determinant identity `det (1 + T) = ∏ (1 + λᵢ)`, singular-determinant monotonicity branch, `A = S²` factorization via `CFC.sqrt`, `T = S⁻¹ B S⁻¹` positive semidefiniteness, determinant identities for `A`, `B`, and `A + B`, and reduction to Chrystal's inequality with `Real.rpow`.
- `Solution.lean` (11 lines): root-namespace wrapper matching `Challenge.lean`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52110987412> certifies commit
`106997dd2d5a00c99cf1014e974a4c4552d12b70` on `feat/math-firehose`:

- lake build jobs: 18,260 (build log)
- comparator Solution build jobs: 18,257 (comparator log)
- lean4lean checked declarations: 38,396
- con-leche accepted declarations: 38,395
- con-ron accepted declarations: 38,395
- build log warning lines: 7
- comparator log warning lines: 7
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are only module-system
  notices for the umbrella `Mathlib` imports (`Challenge.lean`,
  `Solution/Minkowski/GeomMean.lean`, `Solution/Minkowski/PSD.lean`) and the
  intentional `Challenge.lean` `sorry` declaration (build/comparator logs each
  have 7 warning lines).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-minkowski-det.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is run dispatch 52109408476
(<https://github.com/dp1x/frontier/actions/runs/52109408476>): the comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`. The scaffold push (run `52109371868`)
ran the default-accept comparator and failed as expected before the smoke
dispatch; the workflow caller is registered and usable for accept dispatches.

## Live absence gate (2026-12-27T10:27:30Z–10:40:32Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence.

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`):
  path hit `minkowski` 0; code search `minkowski_det` 0, `Minkowski PosSemidef`
  0, `Minkowski determinant` 5 (unrelated geometry/analysis hits); no rows
  truncated. Open PR/issue searches for 12 queries (including Haynsworth,
  Fischer determinant, Oppenheim hadamard, Minkowski determinant, Hadamard
  product determinant, matrix inertia) all returned 0.
- `docs/1000.yaml` at `v4.36.0` and `master`: 7 matching entries, none is the
  determinant inequality: Riesz–Fischer theorem, Minkowski's theorem
  (lattice), Sylvester's law of inertia
  (`QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared`),
  Hasse–Minkowski theorem, Brunn–Minkowski theorem, Minkowski's second
  theorem, Minkowski–Hlawka theorem.
- `TauCetiProject/TauCeti` head `89598ff73186` (tree 53,064 paths,
  `truncated: true`): path hits `minkowski` 19; code search `minkowski_det` 0,
  `Minkowski PosSemidef` 9, `Minkowski determinant` 48. **External overlap
  disclosed:** `TauCeti/Analysis/Matrix/MinkowskiDeterminant.lean` (164 lines,
  0 banned tokens) proves `PosSemidef.det_rpow_add_det_rpow_le` for
  `Matrix n n ℝ` (plus a linear-map version and `concaveOn_det_rpow`); it is
  the real-matrix version, not the complex-matrix statement and not in
  Mathlib. `TauCeti/LinearAlgebra/IntegralLattice/PosDef/Minkowski.lean`
  (295 lines, 0 banned) is the lattice second-theorem material.
- `LeanPool/lean-pool` head `ede55b0455a0` (tree 54,307 paths,
  `truncated: true`): path hits `minkowski` 10; code search `minkowski_det` 1,
  `Minkowski PosSemidef` 11, `Minkowski determinant` 41; unrelated hits
  (Beal conjecture, Minkowski second theorem, Blaschke–Lebesgue, etc.).
- `math-proof/lemma` head `cbe7b5551e5a` (tree 38,880 paths,
  `truncated: true`): path hits `minkowski` 16; code search `minkowski_det` 0,
  `Minkowski PosSemidef` 0, `Minkowski determinant` 5; unrelated convex
  geometry/arithmetic geometry files.
- `facebookresearch/atlas-lean` head `59c15124e53a` (tree 67,277 paths,
  `truncated: true`): all path and code search counts 0.
- `lefttosolve2/open-math-agents` head `cd553fe86307` (tree 56,653 paths,
  `truncated: true`): path hits `minkowski` 8; code search `minkowski_det` 0,
  `Minkowski PosSemidef` 8, `Minkowski determinant` 138 (returned list
  truncated); the `minkowski-product-linear-forms` files are unrelated
  integer-matrix/linear-forms work.

Full per-repo flags and counts are in `VERIFICATION.json` under
`absence_gate_summary`; no complex Minkowski determinant-inequality proof or
open Mathlib PR was found in `mathlib4`. The TauCeti real formalization is
external and not in Mathlib; no proof text from it was copied.

## References

- The project brief attributes the determinant inequality to H. Minkowski;
  bibliographic details were not independently verified in this workspace.
