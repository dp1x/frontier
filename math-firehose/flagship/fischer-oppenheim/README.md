# Fischer's and Oppenheim's determinant inequalities (1908, 1930)

Flagship Lean project for two positive-semidefinite determinant inequalities
over `ℂ`: Fischer's block-determinant inequality for `M = fromBlocks A B Bᴴ C`,
`det(M).re <= det(A).re * det(C).re`, and Oppenheim's Hadamard-product bound
`det(A).re * ∏ i, (B i i).re <= det(A.hadamard B).re`. Valid for all
`m n : ℕ`, including singular and `0×0` matrices.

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

**Statement note (prompt inaccuracy):** the supplied statement used
`PosSemidef` on `Matrix ... ℂ`, which in Mathlib v4.36.0 requires the scoped
order instance `ComplexOrder`; `open scoped Matrix ComplexOrder` was added in
`Challenge.lean` and `Solution.lean` without changing the theorem statement.

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/FischerOppenheim/SchurProduct.lean` (153 lines): determinant real/nonneg and eigenvalue-product lemmas from the Hermitian spectral theorem, `psd_ker_iff`, closure of `PosSemidef` under Hadamard product via Mathlib's `Matrix.PosSemidef.hadamard`, the congruence determinant bound `psd_sub_det_le` via `CFC.sqrt`, and the eigenvalue lower bound `1 <= det.re`.
- `Solution/FischerOppenheim/Fischer.lean` (120 lines): Schur-complement congruence `Pᴴ M P = fromBlocks A 0 0 (C - Bᴴ A⁻¹ B)` with `det P = 1`, singular-`A` kernel case, block submatrix extraction, and Fischer's determinant inequality.
- `Solution/FischerOppenheim/DetBlock.lean` (77 lines): Hadamard product of block matrices, `add_hadamard_left`, `zero_hadamard`, and the last-entry determinant linearity lemma `det_add_last_entry` using `updateRow` and `Pi.single`.
- `Solution/FischerOppenheim/Oppenheim.lean` (269 lines): induction on `n` with `finSumFinEquiv` block decomposition, Schur complement `S = α - aᴴ A₀⁻¹ a`, decomposition `A' = A₁' + A₂'`, last-entry determinant update, and Oppenheim's determinant inequality.
- `Solution/FischerOppenheim/Main.lean` (23 lines): combines the Fischer and Oppenheim proofs into the locked conjunction.
- `Solution.lean` (15 lines): root-namespace wrapper matching `Challenge.lean`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52108208429> certifies commit
`c02b1d8fb70c15d394fbfe209609a0e3b7731d22` on `feat/math-firehose`:

- lake build jobs: 18,264 (build log)
- comparator Solution build jobs: 18,261 (comparator log)
- lean4lean checked declarations: 39,266
- con-leche accepted declarations: 39,265
- con-ron accepted declarations: 39,265
- build log warning lines: 6
- comparator log warning lines: 6
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`,
  `Solution/FischerOppenheim/SchurProduct.lean`), the intentional
  `Challenge.lean` `sorry` declaration, and one unused-simp-argument linter
  notice in `Oppenheim.lean` (build/comparator logs each have
  6 warning lines).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-fischer-oppenheim.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is run dispatch 52103811016
(<https://github.com/dp1x/frontier/actions/runs/52103811016>): the comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`. The first scaffold push ran the
default-accept comparator and failed as expected (run `52103793410`); the
workflow caller is registered and usable for accept dispatches.

## Live absence gate (2026-12-27T10:27:30Z–10:40:32Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence.

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`):
  path hits Fischer 0, Oppenheim 0, Haynsworth 0, Minkowski 0. Code search:
  Fischer determinant 1 (`docs/1000.yaml` only), Oppenheim hadamard 0; no rows
  truncated. Open PR/issue searches for 12 queries (including Haynsworth,
  Fischer determinant, Oppenheim hadamard, Minkowski determinant, Hadamard
  product determinant, matrix inertia) all returned 0.
- `docs/1000.yaml` at `v4.36.0` and `master`: 7 matching entries, none is
  Fischer/Oppenheim determinant inequality: Riesz–Fischer theorem,
  Minkowski's theorem (lattice), Sylvester's law of inertia
  (`QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared`),
  Hasse–Minkowski theorem, Brunn–Minkowski theorem, Minkowski's second
  theorem, Minkowski–Hlawka theorem.
- `TauCetiProject/TauCeti` head `89598ff73186` (tree 53,064 paths,
  `truncated: true`): path hits Fischer 9, Oppenheim 1. Code search Fischer
  determinant 17, Oppenheim hadamard 1. **External overlaps disclosed:**
  `TauCeti/Analysis/Matrix/PosSemidef/Oppenheim.lean` (145 lines, 0 banned
  tokens; `PosSemidef.det_mul_prod_diag_le_det_hadamard`, the exact Oppenheim
  Hadamard-product inequality over `RCLike`),
  `TauCeti/Analysis/Matrix/PosSemidef/Determinant.lean` (664 lines, 0 banned;
  `PosSemidef.det_fromBlocks_le`, `det_mul_det_le_det_fromBlocks_add`,
  `det_toBlock_le_mul`), and
  `TauCeti/Analysis/InnerProductSpace/Gram/Fischer.lean` (85 lines, 0 banned;
  Gram Hadamard–Fischer/Koteljanskii).
- `LeanPool/lean-pool` head `ede55b0455a0` (tree 54,307 paths,
  `truncated: true`): path hits Fischer 1, Oppenheim 0; code search Fischer
  determinant 13, Oppenheim hadamard 0.
- `math-proof/lemma` head `cbe7b5551e5a` (tree 38,880 paths,
  `truncated: true`): path hits Fischer 1, Oppenheim 1; code search Fischer
  determinant 1, Oppenheim hadamard 0.
- `facebookresearch/atlas-lean` head `59c15124e53a` (tree 67,277 paths,
  `truncated: true`): all path and code search counts 0.
- `lefttosolve2/open-math-agents` head `cd553fe86307` (tree 56,653 paths,
  `truncated: true`): path hits Fischer 0, Oppenheim 0; code search Fischer
  determinant 6, Oppenheim hadamard 2 (unrelated files).

Full per-repo flags and counts are in `VERIFICATION.json` under
`absence_gate_summary`; no Fischer/Oppenheim proof or open Mathlib PR was found
in `mathlib4`. The TauCeti formalizations are external and not in Mathlib; no
proof text from them was copied.

## References

- The brief attributes Fischer's inequality to E. Fischer (1908) and
  Oppenheim's inequality to A. Oppenheim (1930); bibliographic details were
  not independently verified in this workspace.
