# Hoffman–Wielandt inequality (1953) — normal-matrix spectral perturbation

Flagship Lean project for the Hoffman–Wielandt inequality: if complex matrices
`A` and `B` are given by unitary diagonalizations
`A = U * diagonal lam * Uᴴ` and `B = V * diagonal mu * Vᴴ` with
`U, V : Matrix.unitaryGroup (Fin n) ℂ`, then there exists a permutation
`σ : Equiv.Perm (Fin n)` matching the eigenvalues such that

```lean
theorem hoffman_wielandt {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (lam mu : Fin n → ℂ)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam *
      Matrix.conjTranspose (U : Matrix (Fin n) (Fin n) ℂ))
    (hB : B = (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal mu *
      Matrix.conjTranspose (V : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, ‖lam i - mu (σ i)‖ ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, ‖A i j - B i j‖ ^ 2
```

The statement includes all `n : ℕ` (including `n = 0`).

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/HoffmanWielandt/Frobenius.lean` (106 lines): `frobSq M` as
  `∑ i, ∑ j, ‖M i j‖^2`; identification with `(trace (Mᴴ * M)).re`; invariance
  under left/right unitary multiplication; row-sum and column-sum formulas for
  the squared-modulus matrix of a unitary matrix; and
  `mem_doublyStochastic_of_unitary` proving that `fun i j => ‖W i j‖^2` is
  doubly stochastic.
- `Solution/HoffmanWielandt/Main.lean` (179 lines): extracts the unitary
  identities from `U.2`/`V.2` and `star_mul_self`; sets `W = Uᴴ * V` and proves
  `Uᴴ * (A - B) * V = diagonal lam * W - W * diagonal mu`; takes the Frobenius
  norm squared to obtain `∑ i, ∑ j, ‖lam i - mu j‖^2 * ‖W i j‖^2`; writes the
  doubly stochastic matrix `S i j = ‖W i j‖^2` as a convex combination of
  permutation matrices by Birkhoff's theorem
  (`exists_eq_sum_perm_of_mem_doublyStochastic`); chooses a minimizing
  permutation `σ₀` by `Finset.exists_min_image`; and uses convexity of the
  linear functional `L M = ∑ i, ∑ j, ‖lam i - mu j‖^2 * M i j` to conclude
  `E σ₀ ≤ L S = frobSq (A - B)`.
- `Solution.lean` (15 lines): root-namespace wrapper matching `Challenge.lean`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52034023184> certifies commit
`22a17000a027b675a06cac5d9ff18b5709c65e14` on `feat/math-firehose`:

- `lake build` successful (18,258 jobs);
- `lake comparator --config comparator.json --paranoid` exit 0;
- all six kernels accept: Lean paranoid, `lean4lean` (13,966 declarations),
  `nanoda`, `con-leche` (13,965 declarations, `--verified`), `con-ron`
  (13,965 declarations, `--verified`), and Lean default;
- exported constants contain only the permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`; no `sorry` or introduced axiom in the
  Solution;
- 9 warning lines in the build/comparator log: module-system notices for
  umbrella `Mathlib` imports, the intentional `Challenge.lean` sorry, one style
  suggestion, and unused-simp-argument notices; zero proof-logic warnings.

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-hoffman-wielandt.yml --ref feat/math-firehose -f expect=accept
```

## Step 0 live absence findings (2026-12-26/27)

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: no Hoffman or
  Wielandt entry.
- `mathlib4` tree API at `master` (9,594 blob paths) and `v4.36.0` (9,498
  paths): `truncated: false`; code search `Hoffman` 0, `Wielandt` 6 (group
  action Jordan theorem and references only); open PRs/issue searches:
  Hoffman–Wielandt 0; `Wielandt` PRs are Perron–Frobenius/Collatz–Wielandt
  (#39919, #39917, #39920) and one group-action issue (#45977).
- Live gate: `TauCetiProject/TauCeti` (tree truncated at 53,034 paths; code
  search Hoffman 72, Wielandt 42) contains external Lean 4 proofs in
  `TauCeti/Analysis/Matrix/HoffmanWielandt.lean` (131 lines, 0 banned tokens)
  and `TauCeti/Analysis/InnerProductSpace/HoffmanWielandt/` (`Basic.lean` 116,
  `Normal.lean` 132, `Singular.lean` 141 lines, 0 banned tokens); disclosed as
  external duplicates. `LeanPool/lean-pool` (54,262 paths, truncated) has
  `LeanPool/DavisKahan/ForTauCeti/Analysis/InnerProductSpace/HoffmanWielandt.lean`
  (235 lines, 0 banned tokens); `math-proof/lemma` (38,732, truncated) has
  `Theorem/Analysis/InnerProductSpace/HoffmanWielandt.lean` (500 lines, 0
  banned, `hoffman_wielandt_hermitian`);
  `facebookresearch/atlas-lean` (67,277, truncated) and
  `lefttosolve2/open-math-agents` (58,052, truncated) were queried with
  targeted code search; no proof matching this locked complex unitary statement
  was identified besides the disclosed external formalizations.

## References

- A. J. Hoffman and H. W. Wielandt, *The variation of the spectrum of a normal
  matrix*, Duke Mathematical Journal 20 (1953), 37–39.
