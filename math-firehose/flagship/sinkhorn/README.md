# Sinkhorn's theorem

Flagship Lean project for target **Q7524563** (Sinkhorn's matrix-scaling theorem), staged
inside `dp1x/frontier` on branch `feat/math-firehose`.  No standalone GitHub repository is
created.

## Statement (as locked in `Challenge.lean`)

For a square real matrix `A` with strictly positive entries (`0 < n`):

```lean
theorem sinkhorn {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ (r s : Fin n → ℝ), (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧
      (Matrix.diagonal r * A * Matrix.diagonal s ∈ doublyStochastic ℝ (Fin n)) ∧
      (∀ r' s' : Fin n → ℝ, (∀ i, 0 < r' i) → (∀ j, 0 < s' j) →
        Matrix.diagonal r' * A * Matrix.diagonal s' ∈ doublyStochastic ℝ (Fin n) →
        ∃ c : ℝ, 0 < c ∧ (∀ i, r' i = c * r i) ∧ (∀ j, s' j = c⁻¹ * s j))
```

Read: positive diagonal scalings exist taking `A` to a doubly stochastic matrix, and the
scaling is unique up to `(r, s) ↦ (c • r, c⁻¹ • s)`.  `doublyStochastic ℝ (Fin n)` is
Mathlib's predicate (`Mathlib.Analysis.Convex.DoublyStochasticMatrix`); the proof goes
through `mem_doublyStochastic_iff_sum` (nonnegativity + row sums 1 + column sums 1).

Edge cases audited before locking: `n = 1` (`A = [[a]]`, `r = [1/a]`, `s = [1]`, unique up to
`(c/a, c⁻¹)` ✓), `n = 2` (specializes directly ✓).

## Proof outline

Two independent halves; no fixed-point theorem and no Hilbert projective metric anywhere.

1. **Uniqueness** (`Uniqueness.lean`, `Sinkhorn.uniqueness`).  Let
   `B i j = r i * A i j * s j > 0` be doubly stochastic and `(r', s')` a second scaling.
   With `p i = r' i / r i`, `q j = s' j / s j`, the second scaled matrix is
   `p i * B i j * q j`.  Let `i_max` maximize `p` and `j_min` minimize `q`.  Row `i_max`
   gives `1 ≥ p_max * q_min`; column `j_min` gives `1 ≤ p_max * q_min`.  Hence
   `p_max * q_min = 1`, and because every `B i j > 0`, equality in both sums forces
   `p ≡ p_max` and `q ≡ q_min = p_max⁻¹` (`Finset.sum_eq_zero_iff_of_nonneg` on the
   subtracted sums).  Take `c = p_max`.
2. **Existence** (`Existence.lean`, `Sinkhorn.exists_scaling`).  Minimize the log-sum-exp
   cost `F (u, v) = (∑ i, ∑ j, A i j * exp (u i + v j)) - (∑ i, u i) - (∑ j, v j)`.
   - *Translation invariance:* `F (u - c, v + c) = F (u, v)`, so normalize to the gauge
     slice `u i₀ = 0` (`i₀ = ⟨0, hn⟩`).
   - *Coercivity trap* (`Sinkhorn.trap`): with `m = min A i j > 0`, write `F` as a sum of
     terms `τ_ij = A i j * exp (u i + v j) - (u i + v j) / n ≥ ψ (u i + v j)` where
     `ψ t = m * exp t - t / n ≥ -1 / (m * n²)` (`Sinkhorn.psi_lower`, using
     `exp t ≥ (t/2)²` for `t ≥ 0`).  On `F ≤ F (0, 0)` every `τ_ij ≤ U₁`, hence
     `ψ (u i + v j) ≤ U₁`; quadratic domination for large `t`
     (`Sinkhorn.psi_ge_of_large`) traps every `u i + v j` in `[-R, R]`, and on the gauge
     slice `|v j| ≤ R`, `|u i| ≤ 2R`.
   - *Minimizer* (`Sinkhorn.exists_minimizer`): `F` continuous on the compact slice
     (`IsCompact.exists_isMinOn`); normalization + translation invariance promote the slice
     minimizer to a global minimizer of `F`.
   - *First-order optimality* (`Sinkhorn.first_order_row`, `Sinkhorn.first_order_col`):
     `t ↦ F (update u* i (u* i + t), v*)` is minimized at `t = 0`; `IsLocalMin` forces its
     derivative `(∑ j, A i j * exp (u* i + v* j)) - 1` to vanish.  Same for columns.
     Set `r i = exp (u* i)`, `s j = exp (v* j)`.

`Sinkhorn/Main.lean` assembles the root-namespace theorem `sinkhorn`.

## File / line summary (Lean sources)

| File | Lines | Content |
|---|---:|---|
| `Challenge.lean` | 14 | target statement (the only `sorry`) |
| `Solution.lean` | 1 | imports `Solution.Sinkhorn.Main` |
| `Solution/Sinkhorn/Basic.lean` | 1 | umbrella `import Mathlib` |
| `Solution/Sinkhorn/Uniqueness.lean` | 155 | entry formula, elementary uniqueness |
| `Solution/Sinkhorn/Existence.lean` | 563 | cost, trap, minimizer, first-order optimality, existence |
| `Solution/Sinkhorn/Main.lean` | 17 | the root-namespace theorem |

`Solution/` has 4 files and 736 lines; 0 `sorry` and 0 banned tokens
(`math-firehose/lint.py`: `0 violation(s) in 4 file(s) checked`).

## Pin

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
  (Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## CI / comparator verdict

- Run: <https://github.com/dp1x/frontier/actions/runs/51568451800>
  (`flagship-sinkhorn`, commit `796fb72`, branch `feat/math-firehose`, success).
  The scaffold smoke test (run 51565497677, commit `3094401`) first confirmed
  `lake build` succeeds and the comparator rejects the `sorry` stub
  (`expect: reject-sorry`).
- `lake comparator --config comparator.json --paranoid` → exit 0,
  **all six kernels accept**: Lean paranoid, `lean4lean` (20686 declarations), `nanoda`,
  `con-leche` (20685 declarations), `con-ron` (20685 declarations), Lean default.
  Verbatim tail: `Your solution is okay!`
- Axioms of `sinkhorn`: exactly `{propext, Classical.choice, Quot.sound}` (no `sorryAx`);
  the comparator export line lists precisely these three axioms.
- Build warnings: 5 in the `lake build` step, all cosmetic or structural:
  4 × module-system notice for the umbrella `import Mathlib`
  (`Challenge.lean` and `Solution/Sinkhorn/Basic.lean`, each built twice),
  1 × the intentional `declaration uses sorry` in `Challenge.lean`.  Zero warnings from
  `Solution/Sinkhorn/{Uniqueness,Existence,Main}.lean`.

## Reproducing

Local `lake build` is prohibited in this workspace (heavy build trees must not persist
locally).  Run the CI job instead:

```bash
gh workflow run flagship-sinkhorn.yml --ref feat/math-firehose -f expect=accept
```

The workflow runs `lake update`, `lake exe cache get`, `lake build` and
`lake comparator --config comparator.json --paranoid` on `ubuntu-latest`, and uploads both logs
as artifacts.

Static banned-token pre-filter (no Lean needed):

```bash
python math-firehose/lint.py $(find math-firehose/flagship/sinkhorn/Solution -name '*.lean')
```
