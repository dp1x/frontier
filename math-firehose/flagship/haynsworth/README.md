# Haynsworth inertia additivity theorem (1968)

Flagship Lean project for the Haynsworth inertia additivity theorem for complex
Hermitian block matrices: for `M = fromBlocks A B Bᴴ C` with `A` invertible,
`S = C - Bᴴ A⁻¹ B`, the inertia triples `(n₊, n₋, n₀)` of `M`, `A`, and `S`
satisfy `In(M) = In(A) + In(S)`. Valid for all `m n : ℕ`, including `m = 0`,
`n = 0`, and singular `S`.

```lean
theorem haynsworth_inertia {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hC : C.IsHermitian) (hAinv : IsUnit A.det) :
    let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
      Matrix.fromBlocks A B Bᴴ C
    let S : Matrix (Fin n) (Fin n) ℂ := C - Bᴴ * A⁻¹ * B
    ∃ (hM : M.IsHermitian) (hS : S.IsHermitian),
      posInertia M hM = posInertia A hA + posInertia S hS ∧
      negInertia M hM = negInertia A hA + negInertia S hS ∧
      zeroInertia M hM = zeroInertia A hA + zeroInertia S hS
```

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/Haynsworth/Quad.lean` (164 lines): root inertia definitions, `quadR`, spectral formula `quadR_eq_sum_eigenvalues`, eigenbasis unitary identities, support maps.
- `Solution/Haynsworth/Subspaces.lean` (246 lines): existence of maximal positive/negative and complementary nonpositive/nonnegative subspaces, and disjoint-subspace finrank bounds.
- `Solution/Haynsworth/Congruence.lean` (215 lines): quadratic-form congruence invariance, `mulVecEquiv`, positive/negative/zero inertia invariance, inertia partition identity.
- `Solution/Haynsworth/Blocks.lean` (205 lines): block-diagonal quadratic-form additivity, `combineMap`, and additivity of `posInertia`, `negInertia`, `zeroInertia`.
- `Solution/Haynsworth/Main.lean` (81 lines): Schur-complement congruence `Pᴴ M P = fromBlocks A 0 0 S` and final Haynsworth theorem.
- `Solution.lean` (17 lines): root-namespace wrapper matching `Challenge.lean`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52101818225> certifies commit
`4f35cd40098994c560738edcc737f732fa3863f9` on `feat/math-firehose`:

- lake build jobs: 18,264 (build log)
- comparator Solution build jobs: 18,261 (comparator log)
- lean4lean checked declarations: 60,028
- con-leche accepted declarations: 60,027
- con-ron accepted declarations: 60,027
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are only module-system
  notices for the umbrella `Mathlib` imports and the intentional
  `Challenge.lean` `sorry` (build/comparator logs each have 5 warning lines).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-haynsworth.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is run dispatch 52096292257
(<https://github.com/dp1x/frontier/actions/runs/52096292257>): the comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`. The scaffold commit `bf68598` used
`[skip ci]`; this repository's GitHub workflow registration did not expose the
new caller until a non-skipped push landed (`4be1cbc`), whose default-accept
push run (`52096262567`) failed at the comparator gate as expected.

## Live absence gate (2026-12-27T10:27:30Z–10:40:32Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence.

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`):
  path hits Haynsworth 0, Fischer 0, Oppenheim 0, Minkowski 0, inertia 10
  (all ramification-inertia files). Code search: Haynsworth 0, posInertia 0,
  inertia 38, Fischer determinant 1 (`docs/1000.yaml` only), Oppenheim
  hadamard 0, minkowski_det 0, Minkowski PosSemidef 0, Minkowski determinant
  5 (unrelated geometry/analysis hits); no rows truncated. Open PR/issue
  searches for 6 terms (Haynsworth, Fischer determinant, Oppenheim hadamard,
  Minkowski determinant, Hadamard product determinant, matrix inertia) all
  returned 0.
- `docs/1000.yaml` at `v4.36.0` and `master`: 7 matching entries, none is
  Haynsworth or these determinant inequalities: Riesz–Fischer theorem,
  Minkowski's theorem (lattice), Sylvester's law of inertia
  (`QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared`),
  Hasse–Minkowski theorem, Brunn–Minkowski theorem, Minkowski's second
  theorem, Minkowski–Hlawka theorem.
- `TauCetiProject/TauCeti` head `89598ff73186` (tree 53,064 paths,
  `truncated: true`): path hits Haynsworth 0, inertia 20, Fischer 9,
  Oppenheim 1, Minkowski 19. Code search Haynsworth 4, posInertia 0, inertia
  1,072 (returned 100, truncated), Fischer determinant 17, Oppenheim hadamard
  1, minkowski_det 0, Minkowski PosSemidef 9, Minkowski determinant 48.
  **External overlaps disclosed:** `TauCeti/LinearAlgebra/Matrix/SchurComplement/Inertia.lean`
  (70 lines, 0 banned tokens; `sigPos_sigNeg_fromBlocks_of_mul_eq` and
  `sigPos_sigNeg_fromBlocks` for real quadratic-form signature, not complex
  Hermitian eigenvalues/zero inertia), `TauCeti/Examples/LinearAlgebra/Matrix/SchurComplement/Inertia.lean`
  (72 lines, 0 banned), `TauCeti/Analysis/InnerProductSpace/Spectral/Inertia.lean`
  (173 lines, 0 banned), and `TauCeti/Analysis/Matrix/Eigenvalues/Inertia.lean`
  (309 lines, 0 banned; subspace/eigenvalue inertia infrastructure).
- `LeanPool/lean-pool` head `ede55b0455a0` (tree 54,307 paths,
  `truncated: true`): path hits Haynsworth 0, inertia 12, Fischer 1,
  Oppenheim 0, Minkowski 10. Code search Haynsworth 0, posInertia 0, inertia
  307 (returned 100, truncated), Fischer determinant 13, Oppenheim hadamard
  0, minkowski_det 1, Minkowski PosSemidef 11, Minkowski determinant 41; no
  Haynsworth hit.
- `math-proof/lemma` head `cbe7b5551e5a` (tree 38,880 paths,
  `truncated: true`): path hits Haynsworth 0, inertia 30, Fischer 1,
  Oppenheim 1, Minkowski 16. Code search Haynsworth 0, posInertia 0, inertia
  423 (returned 100, truncated), Fischer determinant 1, Oppenheim hadamard 0,
  minkowski_det 0, Minkowski PosSemidef 0, Minkowski determinant 5; external
  Sylvester-law files `Lemma/Matrix/SylvesterInertia.lean` (218 lines),
  `Theorem/Matrix/SylvesterInertia.lean` (214 lines), and
  `Theorem/MathlibExtTest/LinearAlgebra/Matrix/SylvesterInertia.lean` (113
  lines), all 0 banned tokens, are Sylvester inertia rather than Haynsworth
  additivity.
- `facebookresearch/atlas-lean` head `59c15124e53a` (tree 67,277 paths,
  `truncated: true`): all path hit counts 0 and all code search counts 0.
- `lefttosolve2/open-math-agents` head `cd553fe86307` (tree 56,653 paths,
  `truncated: true`): path hits Haynsworth 0, inertia 1, Fischer 0,
  Oppenheim 0, Minkowski 8. Code search Haynsworth 0, posInertia 0, inertia
  474 (returned 100, truncated), Fischer determinant 6, Oppenheim hadamard 2
  (unrelated files), minkowski_det 0, Minkowski PosSemidef 8, Minkowski
  determinant 138 (returned 100, truncated); no Haynsworth target.

Full per-repo flags and counts are in `VERIFICATION.json` under
`absence_gate_summary`; no exact Haynsworth proof or open Mathlib PR was found.

## References

- E. V. Haynsworth, inertia additivity theorem for Schur complements (1968),
  as attributed in the project brief; bibliographic details were not
  independently verified in this workspace.
