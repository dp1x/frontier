# Mathlib upstream facts — Hoffman–Wielandt inequality

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-26/27 via `gh api` / `curl.exe` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` (checked at `v4.36.0`, commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and at `master`): no Hoffman or
  Wielandt entry.
- `mathlib4` recursive tree API at `master` (`8c9d7de22f76…`, 9,594 blob paths)
  and at `v4.36.0` (9,498 blob paths): both `truncated: false`; no
  Hoffman–Wielandt path.
- `mathlib4` code search (`search/code`, `incomplete_results: false`):
  - `Hoffman`: 0 hits.
  - `Wielandt`: 6 hits, all group-action files (`Jordan`, `Primitive`, `Blocks`,
    `MultipleTransitivity`) or `docs/references.bib`; none is the matrix
    inequality.
- `mathlib4` open PRs (`search/issues`, `is:pr is:open`):
  - `Hoffman-Wielandt`: 0; `Hoffman Wielandt`: 0; `Hoffman`: 0.
  - `Wielandt`: 3 results, all Perron–Frobenius/Collatz–Wielandt PRs
    (#39919, #39917, #39920); none is Hoffman–Wielandt.
- `mathlib4` issues:
  - `Hoffman-Wielandt`: 0; `Hoffman`: 0.
  - `Wielandt`: 1 result, #45977 (group-action `IsPreprimitive` counterexample);
    none is Hoffman–Wielandt.
- No complete Lean 4 proof of the Hoffman–Wielandt inequality was found in
  `mathlib4` or an open `mathlib4` PR.

## Live 4-check absence gate (2026-12-26/27)

Tree API results for the six repositories are recorded in the Cartan–Dieudonné
facts file (`truncated: true` for all except `mathlib4`). Because five of six
trees were truncated, targeted `search/code` queries were run per repository:

- `TauCetiProject/TauCeti`: code search `Hoffman` 72 hits, `Wielandt` 42 hits.
  **External duplicate disclosed:** `TauCeti/Analysis/Matrix/HoffmanWielandt.lean`
  (131 lines, 0 banned tokens), `TauCeti/Analysis/InnerProductSpace/HoffmanWielandt/Basic.lean`
  (116 lines, 0 banned), `Normal.lean` (132 lines, 0 banned), `Singular.lean`
  (141 lines, 0 banned), and `EigenvalueInequalities/Wielandt.lean`; these give
  the Hoffman–Wielandt inequality for Hermitian, normal, and singular-value
  settings. Not in Mathlib; no Mathlib PR; tree truncated at 53,034 paths.
- `LeanPool/lean-pool`: code search `Hoffman` 1,022 hits, `Wielandt` 67 hits.
  Path hit `LeanPool/DavisKahan/ForTauCeti/Analysis/InnerProductSpace/HoffmanWielandt.lean`
  (235 lines, 0 banned tokens) builds Hoffman–Wielandt prerequisites (not a
  complete standalone theorem statement for the locked form). Tree truncated at
  54,262 paths.
- `math-proof/lemma`: code search `Hoffman` 72 hits, `Wielandt` 9 hits;
  `Theorem/Analysis/InnerProductSpace/HoffmanWielandt.lean` (500 lines, 0 banned
  tokens) proves `hoffman_wielandt_hermitian`; `Theorem/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Background_Hoffman_Wielandt.lean`
  (28 lines, 0 banned tokens). External Hermitian formulation; tree truncated at
  38,732 paths.
- `facebookresearch/atlas-lean`: code search `Hoffman` 0, `Wielandt` 0; tree
  truncated at 67,277 paths.
- `lefttosolve2/open-math-agents`: code search `Hoffman` 41, `Wielandt` 17;
  tree truncated at 58,052 paths (0 path hits). No exact proof of the locked
  matrix inequality was identified in the retrieved hits.

## Formal declaration

The locked statement is in `Challenge.lean`:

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

Scope: all `n : ℕ` (including `n = 0`), all complex matrices `A, B` equipped
with unitary diagonalizations (`U, V : Matrix.unitaryGroup (Fin n) ℂ`), and the
existence of a permutation `σ` with the squared-eigenvalue-matching inequality.

## Proof method (summary)

1. `Frobenius.lean` identifies the squared Frobenius norm `frobSq M` with
   `(trace (Mᴴ * M)).re`, proves left/right invariance under unitary matrices,
   and shows `S i j = ‖W i j‖^2` is doubly stochastic for a unitary `W`.
2. `Main.lean` puts `W = Uᴴ * V` and obtains
   `Uᴴ * (A - B) * V = diagonal lam * W - W * diagonal mu`, whose Frobenius norm
   squared is `∑ i, ∑ j, ‖lam i - mu j‖^2 * S i j`.
3. Birkhoff's theorem `Matrix.exists_eq_sum_perm_of_mem_doublyStochastic`
   writes `S` as a convex combination of permutation matrices `σ.permMatrix ℝ`.
4. A permutation `σ₀` minimizing `∑ i, ‖lam i - mu (σ i)‖^2` is chosen by
   `Finset.exists_min_image`; convexity of the linear functional on the
   permutation matrices yields the inequality.

## External-overlap / attribution caveat

- TauCeti, math-proof/lemma, and LeanPool contain independent public Lean 4
  formalizations of the Hoffman–Wielandt inequality (Hermitian, normal, and
  singular-value formulations), disclosed above; none is in Mathlib and no
  Mathlib PR is open for it.
- No proof text from these external repositories was copied; this project
  proves the locked complex unitary-diagonalization statement with the
  Birkhoff convex-combination argument.

## CI facts

- Certified at commit `22a17000a027b675a06cac5d9ff18b5709c65e14` by run
  <https://github.com/dp1x/frontier/actions/runs/52034023184> (`lake build`
  successful, 18,258 jobs).
- `lake comparator --config comparator.json --paranoid` exit 0; all six kernels
  accepted: Lean paranoid, `lean4lean` (13,966 declarations), `nanoda`,
  `con-leche` (13,965 declarations, `--verified`), `con-ron` (13,965
  declarations, `--verified`), Lean default.
- Comparator export lists only permitted axioms `propext`, `Classical.choice`,
  `Quot.sound`; zero `sorry` or introduced axioms in the Solution.
- Build/comparator log has 9 warning lines: Mathlib module-system notices,
  the intentional `Challenge.lean` sorry, one style suggestion and
  unused-simp-argument linter notices; zero proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
- The public TauCeti, math-proof/lemma, and LeanPool proofs/formalizations were
  disclosed as external overlaps; no proof text was copied and no Mathlib PR has
  been opened.
