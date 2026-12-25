# Mathlib upstream facts — Muirhead's inequality

**Facts only. This is not PR text.** A human must write any Mathlib PR,
review, or Zulip prose and make any attribution or placement decision.

Collected 2026-12-25 via `gh api` / `curl` (no web search tool).

## Target and absence

- `docs/1000.yaml` at `v4.36.0`: 84,163 bytes, no `Muirhead` entry
  (case-insensitive search).
- `mathlib4` GitHub code search `Muirhead` (default branch): 0 hits.
- `mathlib4` open PR search `Muirhead`: 0; issue search: 0.
- LTS proofs index (`lefttosolve2/open-math-agents` recursive tree at
  `main`, 63,015 paths, 60,410 under `proofs/`): 0 `muirhead` hits.
- `peakpoint/muirhead`: Lean 3 only; `leanpkg.toml` pins
  `leanprover-community/lean:3.50.2` and Mathlib rev
  `8acf2263798568a24cc02ad7a22 673b359b42bc3` (line-wrapped in file).

## External Lean 4 proofs found during the live gate (disclosed)

These are public Lean 4 formalizations of related statements, not Mathlib
declarations and not Mathlib PRs. The exact locked `Challenge.lean` theorem
(full IFF for arbitrary real exponent vectors plus the complete equality
characterization) was not found locally upstream or in LTS.

- `TauCetiProject/TauCeti` `TauCeti/Analysis/Convex/Muirhead.lean`
  (182 lines, 0 `sorry`/`axiom`/`native_decide`/`unsafe`): defines
  `muirheadSum`, proves convexity, `Majorizes.muirheadSum_le`, and
  `majorizes_iff_forall_muirheadSum_le` for real exponent vectors on a
  finite type with positive coordinates. It does **not** state or prove the
  equality characterization (`PermEq` vs constant variables), and its
  `Majorizes` uses maximum subset sums via `TauCeti`'s `Majorization` API.
- `LeanPool/lean-pool` `LeanPool/SumOfSquares/Toolkit/Inequalities/Muirhead.lean`
  (452 lines, 0 banned tokens): natural-exponent `SoS.Derives.muirhead`
  and transfer inequalities over `MvPolynomial`; variables are nonnegative
  and exponents are `ℕ`, not arbitrary real exponent vectors.
- Other code-search hits (`DavidRitzwoller/EconometricsLeanUtilities`
  `ELU/Literature/Muirhead/Statement.lean`, `google-deepmind/formal-papers`,
  `TauCeti` Wishart files) mention Muirhead only in statements/comments;
  no full matching proof.

## Formal declaration

The locked statement is in `Challenge.lean`:

```lean
noncomputable def symmMean {n : ℕ} (z p : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, z i ^ p (σ i)

def Majorizes {n : ℕ} (q p : Fin n → ℝ) : Prop :=
  ∃ (σp σq : Equiv.Perm (Fin n)),
    Antitone (p ∘ σp) ∧ Antitone (q ∘ σq) ∧
    (∀ k : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), q (σq i)) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), p (σp i))) ∧
    (∑ i : Fin n, q i = ∑ i : Fin n, p i)

theorem muirhead_full {n : ℕ} (q p : Fin n → ℝ) :
    ((∀ z : Fin n → ℝ, (∀ i, 0 < z i) → symmMean z q ≤ symmMean z p) ↔ Majorizes q p) ∧
    (Majorizes q p → ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      (symmMean z q = symmMean z p ↔ PermEq q p ∨ ∀ i j, z i = z j))
```

## Proof method

Self-contained T-transform proof with no Birkhoff/Hall theorem, no convex
hull machinery, and no analytic limits:

1. Stable descending rearrangements (`Tuple.sortDesc`) reduce majorization
   to antitone vectors; permutation invariance of `symmMean` handles
   reorderings.
2. Pairing permutation terms under `σ ↦ σ * Equiv.swap j k` gives the exact
   factorization for a two-coordinate `tTransform`; monotonicity of real
   `rpow` on positive bases gives nonstrict and strict inequalities.
3. A descent construction chooses the first index `k` where `p k < q k` and
   the last index `j < k` where `q j < p j`, sets
   `ε = min (p j - q j) (q k - p k)` and `t = ε / (p j - p k)`, and proves
   antitone preservation, majorization preservation, and strict decrease of
   `diffCount q p`. Strong induction proves sufficiency; a strict step
   gives the equality case.
4. Necessity tests constant vectors `2` and `1/2` for sum equality, then
   step vectors `t^(∑_{i<K} u i)` with
   `t = (n! + 1)^(1/(M_q - M_p))` to contradict a strict prefix excess.

## CI facts

- Certified at commit `81c7f7c2f79410b51a70e07f9fd7fbca93e5ad03` by
  <https://github.com/dp1x/frontier/actions/runs/51785335182>.
- `lake build` succeeded (18,267 jobs).
- `lake comparator --config comparator.json --paranoid` exit 0; all six
  kernels accepted (Lean paranoid, `lean4lean` 17,352 declarations,
  `nanoda`, `con-leche` 17,351 declarations `--verified`, `con-ron`
  17,351 declarations `--verified`, Lean default).
- Comparator export lists only permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`.
- 19 build-log warnings: 18 module-system notices for umbrella `Mathlib`
  imports plus the intentional `Challenge.lean` sorry.
- Verification was CI-only; no local Lean build is evidence.
