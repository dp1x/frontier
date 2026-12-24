# Flagship proof plan: Sinkhorn's theorem

Status: **complete.** Phase 26. Branch `feat/math-firehose`; location
`math-firehose/flagship/sinkhorn/`. This is a staging directory inside
`dp1x/frontier`; no standalone GitHub repository is created.

Result: `lake comparator --config comparator.json --paranoid` exits 0 on all six kernels
(run <https://github.com/dp1x/frontier/actions/runs/51568451800>, commit `796fb72`), axioms
exactly `{propext, Classical.choice, Quot.sound}`.  The Solution is `sorry`-free.

## 1. Target theorem

`docs/1000.yaml` entry: **Q7524563** *Sinkhorn's theorem* (mathlib4 `docs/1000.yaml`, title
only, no `decl`/`decls`/`url` — verified against `leanprover-community/mathlib4` master
2026-12-24 via `gh api`). Wikidata Q7524563; Sinkhorn 1964, "A relationship between
autocorrelation and the eigenvalues of a symmetric matrix" lineage and the 1964 matrix-scaling
paper (R. Sinkhorn, *Ann. Math. Statist.* 35 (1964), 876–879).

Informal statement (Sinkhorn 1964): every square matrix with strictly positive entries can be
scaled by positive diagonal matrices on both sides to a doubly stochastic matrix, and the
scaling is unique up to `(r, s) ↦ (c • r, c⁻¹ • s)`.

Exact Lean statement (`Challenge.lean`, locked before the proof):

```lean
theorem sinkhorn {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ (r s : Fin n → ℝ), (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧
      (Matrix.diagonal r * A * Matrix.diagonal s ∈ doublyStochastic ℝ (Fin n)) ∧
      (∀ r' s' : Fin n → ℝ, (∀ i, 0 < r' i) → (∀ j, 0 < s' j) →
        Matrix.diagonal r' * A * Matrix.diagonal s' ∈ doublyStochastic ℝ (Fin n) →
        ∃ c : ℝ, 0 < c ∧ (∀ i, r' i = c * r i) ∧ (∀ j, s' j = c⁻¹ * s j))
```

Statement audit:

- `doublyStochastic ℝ (Fin n)` exists at the pin `v4.36.0`
  (`Mathlib.Analysis.Convex.DoublyStochasticMatrix`: `doublyStochastic (R) (n) [Fintype n]
  [DecidableEq n] [Semiring R] [PartialOrder R] [IsOrderedRing R] : Submonoid (Matrix n n R)`),
  and `mem_doublyStochastic_iff_sum` characterizes membership by nonnegativity + all row sums
  1 + all column sums 1 (`sum_row_of_mem_doublyStochastic`, `sum_col_of_mem_doublyStochastic`).
  Using the Mathlib predicate keeps the statement canonical; the proof goes through the
  `iff_sum` characterization.
- `n = 1`: `A = [[a]]`, `a > 0`; take `r = [1/a]`, `s = [1]`; any other scaling
  `(r', s')` has `r' a s' = 1`, so `c := r' a` gives `r' = c • r`, `s' = c⁻¹ • s`. Consistent.
- `n = 2`: the general proof below specializes directly; no separate case is needed.
- No Banach fixed-point theorem and no Hilbert projective metric are used.

## 2. Absence gate (2026-12-24)

| check | query | verdict |
|---|---|---|
| GitHub repositories | `search/repositories?q=sinkhorn+lean` | 1 hit, unrelated: `77ig/foregger-sinkhorn-tie-point-disproof` (a Foregger–Sinkhorn tie-point *disproof*, not the theorem); `sinkhorn+theorem+prover`: 1 unrelated hit |
| mathlib4 code | `repo:leanprover-community/mathlib4 sinkhorn` and `Sinkhorn` | 1 hit each: `docs/1000.yaml` (the target list itself); Loogle `Sinkhorn`: "unknown identifier" |
| mathlib4 open PRs | `repo:leanprover-community/mathlib4 is:pr is:open sinkhorn` | `total=0` |
| LTS proofs index | `repo:lefttosolve2/open-math-agents sinkhorn` (code search) | `total=0` |

Parked `lefttosolve` PR (read-only check): `#331869` (LovaszConjecture dense variant)
**open**, `merged_at: null`, updated 2026-12-23.

The gate passes; no pivot to Artin–Zorn `Q2558669` or Aztec diamond `Q4832965` is needed.

## 3. Proof architecture

Two independent halves in `Solution/Sinkhorn/`:

- `Uniqueness.lean`
- `Existence.lean`
- `Main.lean` assembles the root-namespace theorem `sinkhorn`.

### 3.1 Uniqueness (elementary, ~40 lines)

Let `B := diagonal r * A * diagonal s` with `B i j = r i * A i j * s j > 0`, row and column
sums 1. Given a second scaling `(r', s')` with `B' i j = r' i * A i j * s' j` doubly
stochastic, set `p i := r' i / r i > 0` and `q j := s' j / s j > 0`, so
`B' i j = p i * B i j * q j`. Pick `i_max` maximizing `p` (`Finset.exists_max_image` on
`Finset.univ`, nonempty since `0 < n`) and `j_min` minimizing `q`
(`Finset.exists_min_image`).

- Row `i_max`: `1 = ∑ j, p_max * B i_max j * q j ≥ ∑ j, p_max * B i_max j * q_min
  = p_max * q_min` (every `B > 0`, every `q j ≥ q_min`, `Finset.sum_le_sum`).
- Column `j_min`: `1 = ∑ i, p i * B i j_min * q_min ≤ ∑ i, p_max * B i j_min * q_min
  = p_max * q_min`.

Hence `p_max * q_min = 1`. Subtracting, `∑ j, (p_max * B i_max j * q j - p_max * B i_max j *
q_min) = 0` with every term `≥ 0`; `Finset.sum_eq_zero_iff_of_nonneg` plus `B > 0` forces
`q j = q_min` for all `j`. Symmetrically the column equality forces `p i = p_max` for all
`i`. Take `c := p_max > 0`: `r' i = c * r i` and `q_min = c⁻¹`, so `s' j = c⁻¹ * s j`.

### 3.2 Existence (log-sum-exp convex minimization)

Define on `(Fin n → ℝ) × (Fin n → ℝ)`:

```
F (u, v) := (∑ i, ∑ j, A i j * Real.exp (u i + v j)) - (∑ i, u i) - (∑ j, v j)
```

`F` is continuous (`Real.continuous_exp` composed with sums; `fun_prop`-style continuity of
finite sums of continuous functions).

**Translation invariance.** `F (u + c, v - c) = F (u, v)` for constant `c`: each exponent
`u i + c + (v j - c) = u i + v j`, and `-∑ (u i + c) - ∑ (v j - c) = -∑ u - ∑ v`. In Lean,
the normalized representative of `(u, v)` is `(Function.update u i₀ 0 - u i₀, v + u i₀)`
for a fixed index `i₀ = ⟨0, hn⟩`, i.e. `u' i = u i - u i₀`, `v' j = v j + u i₀`; it satisfies
`u' i₀ = 0` and `F (u', v') = F (u, v)` by the same computation
(`Finset.sum_sub_distrib`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`).

**Coercivity trap (one-dimensional, explicit).** Let `m := min_{i,j} A i j > 0`
(`Finset.exists_min_image` twice, or `Finset.inf'`; `m ≤ A i j` for all `i j`) and
`S₀ := F (0, 0) = ∑ i, ∑ j, A i j`. Write `F (u, v) = ∑ i, ∑ j, τ_ij` with
`τ_ij := A i j * exp (u i + v j) - (u i + v j) / n` (since
`∑ i, ∑ j, (u i + v j) / n = ∑ u + ∑ v`). For `ψ (t) := m * exp t - t / n`:

- `τ_ij ≥ ψ (u i + v j)` because `m ≤ A i j` and `exp t > 0`.
- `ψ` is bounded below by `c₀ := -1 / (m * n^2)`: for `t < 0`,
  `ψ t ≥ -t / n > 0 ≥ c₀`; for `t ≥ 0`, `exp t ≥ (t/2)^2` (from
  `Real.add_one_le_exp : t ≤ exp t` applied at `t/2`, squared via `Real.exp_add`), so
  `ψ t ≥ m * t^2 / 4 - t / n = m * (t/2 - 1/(m*n))^2 - 1/(m*n^2) ≥ c₀`.
- Hence every term satisfies `τ_ij ≤ S₀ - (n^2 - 1) * c₀ =: U₁` whenever `F (u, v) ≤ S₀`
  (subtract the other `n^2 - 1` terms, each `≥ c₀`, via `Finset.single_le_sum`-style
  bookkeeping on `Finset.univ ×ˢ Finset.univ` or a double-sum splitting lemma), and
  `ψ (u i + v j) ≤ U₁` as well.
- Trap for `w := u i + v j`: if `w < 0` then `ψ w ≥ -w / n`, so `w ≥ -n * U₁`. If
  `w ≥ 8 / (m * n)` (hence `w ≥ 0`), quadratic domination gives
  `ψ w ≥ m * w^2 / 4 - w / n ≥ w / n`, so `w ≤ n * U₁`. With
  `R := 8 / (m * n) + n * U₁ ≥ 0` (note `U₁ ≥ S₀ > 0`), every case gives `|w| ≤ R`.

On the gauge slice `u i₀ = 0`: `|v j| = |u i₀ + v j| ≤ R`, and
`|u i| ≤ |u i + v j| + |v j| ≤ 2R` (any `j`). So every `(u, v)` with `F (u, v) ≤ F (0, 0)`
has its normalized representative in the compact box
`K := {p | (∀ i, |p.1 i| ≤ 2R) ∧ (∀ j, |p.2 j| ≤ R) ∧ p.1 i₀ = 0}`, a closed subset of the
compact product of intervals `Set.univ.pi (fun _ => Set.Icc (-2R) (2R)) ×ˢ
Set.univ.pi (fun _ => Set.Icc (-R) R)` (`isCompact_univ_pi`, `isCompact_Icc`,
`IsCompact.inter_right` with the closed hyperplane `{p | p.1 i₀ = 0}`, continuity of
evaluation `Continuous.apply`).

**Minimizer.** `(0, 0) ∈ K` and `K` is compact and nonempty, so `IsCompact.exists_isMinOn`
with `F` continuous on `K` gives `(u*, v*) ∈ K` minimizing `F` over `K`. For arbitrary
`(u, v)`, the normalized representative lies in `K` when `F (u, v) ≤ S₀` and has equal `F`
value; when `F (u, v) > S₀ ≥ F (u*, v*)` there is nothing to check. Hence `(u*, v*)` is a
**global** minimizer of `F` on all of `(Fin n → ℝ) × (Fin n → ℝ)`.

**First-order optimality.** Fix `i`. The function
`t ↦ F (Function.update u* i (u* i + t), v*)` has a global (hence local) minimum at `t = 0`.
Splitting the `i`-row out of both sums (`Finset.add_sum_erase` on `Finset.univ`, with
`Function.update_self` / `Function.update_noteq`), it equals
`(∑ j, A i j * exp (u* i + t + v* j)) - (u* i + t) + C` for a `t`-independent constant `C`.
Differentiating termwise (`HasDerivAt.exp`, `HasDerivAt.const_mul`, `HasDerivAt.sum`,
`hasDerivAt_id`) gives derivative `(∑ j, A i j * exp (u* i + v* j)) - 1` at `0`; a local
minimum has derivative `0` (`IsLocalMin.hasDerivAt_eq_zero`), so
`∑ j, A i j * exp (u* i + v* j) = 1`. The column identity
`∑ i, A i j * exp (u* i + v* j) = 1` is identical with the roles swapped.

**Conclusion.** Set `r i := exp (u* i) > 0`, `s j := exp (v* j) > 0`. Then
`(diagonal r * A * diagonal s) i j = A i j * exp (u* i + v* j)` (`Matrix.diagonal_mul`,
`Matrix.mul_diagonal`, `Real.exp_add`), all entries positive, row sums and column sums 1 —
doubly stochastic by `mem_doublyStochastic_iff_sum`.

## 4. Files

| File | Content |
|---|---|
| `Challenge.lean` | target statement (the only `sorry`, locked before the proof) |
| `Solution.lean` | imports `Solution.Sinkhorn.Main` |
| `Solution/Sinkhorn/Uniqueness.lean` | §3.1 |
| `Solution/Sinkhorn/Existence.lean` | §3.2 |
| `Solution/Sinkhorn/Main.lean` | root-namespace theorem assembling §3.1 + §3.2 |

Pin: `leanprover/lean4:v4.36.0` + Mathlib `v4.36.0`, CI on GitHub Actions `ubuntu-latest`
(`.github/workflows/flagship-sinkhorn.yml`, `lake comparator --config comparator.json
--paranoid`, six kernels). No local `lean`/`lake` is ever run in this workspace.

## 5. Risks and fallbacks

| risk | mitigation |
|---|---|
| API drift vs. the pin (`exists_max_image` form, `HasDerivAt` constructors, `continuous_finset_sum` absence) | every name checked against the v4.36.0 sources / Loogle before use; CI is the final check |
| no local Lean: slow feedback | project split into 3 files so a CI failure points at one layer; the uniqueness half is independent of the existence half |
| derivative-of-update computation | isolate it as one lemma per orientation (row/column) with the sum split stated explicitly |
| coercivity bookkeeping | the trap (§3.2) uses only `exp t ≥ (t/2)^2` for `t ≥ 0` and `exp t > 0` for `t < 0`; no case analysis on `u`, `v` separately beyond the gauge slice |
| statement too strong / false edge case | edge cases audited in §1; if the comparator or kernel rejects, the exact blocker is recorded rather than weakening `Challenge.lean` |
