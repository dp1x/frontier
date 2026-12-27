# Mathlib upstream facts — Haynsworth inertia additivity theorem

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: no Haynsworth entry
  and no determinant-inequality entries for these targets (7 matches only:
  Riesz–Fischer, Minkowski's lattice/second/Hlawka theorems, Sylvester's law
  of inertia for quadratic forms, Hasse–Minkowski, Brunn–Minkowski).
- `mathlib4` recursive tree API at `master` (`3b6ff0bc4f55`, 9,596 blob
  paths, `truncated: false`): no Haynsworth/Fischer/Oppenheim/Minkowski
  matrix paths; 10 `inertia` paths are all `RamificationInertia`.
- `mathlib4` code search (`search/code`): `Haynsworth` 0, `posInertia` 0,
  `inertia` 38 (ramification/ideal theory plus `QuadraticForm/Real.lean` and
  `QuadraticForm/Signature.lean`), `Fischer determinant` 1 (`docs/1000.yaml`),
  `Oppenheim hadamard` 0, `minkowski_det` 0, `Minkowski PosSemidef` 0,
  `Minkowski determinant` 5 (no relevant target); no result list truncated.
- `mathlib4` open PRs and issues (`search/issues`, 12 queries over Haynsworth,
  Fischer determinant, Oppenheim hadamard, Minkowski determinant, Hadamard
  product determinant, matrix inertia): all total counts 0.
- No complete Lean 4 proof of the locked Haynsworth statement was found in
  `mathlib4` or an open `mathlib4` PR. Related Mathlib infrastructure exists:
  spectral theorem for Hermitian matrices, `QuadraticForm.Signature`, and
  `PosSemidef`/`PosDef` Schur-complement lemmas; our proof uses the spectral
  theorem and elementary subspace dimension counting.

## Live 4-check absence gate (2026-12-27)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and
open-math-agents are `truncated: true`; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `TauCetiProject/TauCeti` (tree 53,064 paths, `truncated: true`; code search
  Haynsworth 4, posInertia 0, inertia 1,072 with 100 returned/truncated):
  **external overlaps disclosed**:
  `TauCeti/LinearAlgebra/Matrix/SchurComplement/Inertia.lean` (70 lines,
  0 banned tokens) proves `sigPos_sigNeg_fromBlocks_of_mul_eq` and
  `sigPos_sigNeg_fromBlocks` for real symmetric block matrices over linearly
  ordered fields using quadratic-form signature (no complex Hermitian
  eigenvalues, zero inertia, or `Bᴴ`/`A⁻¹` complex statement);
  `TauCeti/Examples/LinearAlgebra/Matrix/SchurComplement/Inertia.lean`
  (72 lines, 0 banned); `TauCeti/Analysis/InnerProductSpace/Spectral/Inertia.lean`
  (173 lines, 0 banned); `TauCeti/Analysis/Matrix/Eigenvalues/Inertia.lean`
  (309 lines, 0 banned).
- `LeanPool/lean-pool` (tree 54,307, `truncated: true`; code search
  Haynsworth 0, posInertia 0, inertia 307 with 100 returned/truncated): no
  Haynsworth result.
- `math-proof/lemma` (tree 38,880, `truncated: true`; code search Haynsworth
  0, posInertia 0, inertia 423 with 100 returned/truncated): external
  Sylvester-law files `Lemma/Matrix/SylvesterInertia.lean` (218 lines),
  `Theorem/Matrix/SylvesterInertia.lean` (214 lines),
  `Theorem/MathlibExtTest/LinearAlgebra/Matrix/SylvesterInertia.lean` (113
  lines), all 0 banned tokens; Sylvester inertia, not Haynsworth additivity.
- `facebookresearch/atlas-lean` (tree 67,277, `truncated: true`): all path
  and code search counts 0.
- `lefttosolve2/open-math-agents` (tree 56,653, `truncated: true`; code
  search Haynsworth 0, posInertia 0, inertia 474 with 100 returned/truncated):
  no Haynsworth target.
- Tree truncation flags and per-query counts are recorded in
  `VERIFICATION.json` (`absence_gate_summary`); absence in truncated
  retrievals is not proof of absence.

## Formal declaration

The locked statement is in `Challenge.lean`:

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

Scope: all `m n : ℕ` (including `m = 0`, `n = 0`), complex Hermitian blocks
`A, B, Bᴴ, C`, `A.det` a unit (`A` invertible), and singular `S` allowed.

## Proof method (summary)

1. `Quad.lean` defines the real quadratic form `quadR M v = Re(vᴴ M v)`,
   proves its spectral expansion
   `∑ i, λᵢ ‖(Uᴴ v)ᵢ‖²` via Mathlib's Hermitian spectral theorem, and builds
   support subspaces from eigenvectors.
2. `Subspaces.lean` constructs maximal positive/negative-definite subspaces
   and complementary nonpositive/nonnegative subspaces from positive/negative
   eigenvalue supports, then bounds dimensions by disjointness.
3. `Congruence.lean` proves `quadR (Pᴴ M P) v = quadR M (P v)`, constructs the
   invertible `mulVecEquiv`, and derives invariance of `posInertia` and
   `negInertia`; the total-count partition gives `zeroInertia` invariance.
4. `Blocks.lean` proves block-diagonal additivity for the inertia triple by
   combining subspace bounds via `combineMap`.
5. `Main.lean` proves `A⁻¹` Hermitian, `M` and `S` Hermitian, and the Schur
   congruence `Pᴴ M P = fromBlocks A 0 0 S` with `P = [[1, -A⁻¹B], [0, 1]]`
   and `det P = 1`, then combines congruence and block-additivity results.

## External-overlap / attribution caveat

- TauCeti has real quadratic-form signature versions of Haynsworth's inertia
  formula (`TauCeti/LinearAlgebra/Matrix/SchurComplement/Inertia.lean`, 70
  lines, 0 banned tokens) and related inertia-subspace infrastructure; these
  are disclosed above and are not in Mathlib.
- `math-proof/lemma` has Sylvester-law files (218/214/113 lines, 0 banned
  tokens) but no Haynsworth additivity target.
- No proof text from these external repositories was copied; this project
  proves the locked complex Hermitian statement with the spectral-subspace
  argument.

## CI facts

- Certified at commit `4f35cd40098994c560738edcc737f732fa3863f9` by run <https://github.com/dp1x/frontier/actions/runs/52101818225>.
- Reject-sorry smoke run: dispatch 52096292257 (<https://github.com/dp1x/frontier/actions/runs/52096292257>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,264 (build log)
- comparator Solution build jobs: 18,261 (comparator log)
- lean4lean checked declarations: 60,028
- con-leche accepted declarations: 60,027
- con-ron accepted declarations: 60,027
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports plus
  the intentional `Challenge.lean` `sorry`; no proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
