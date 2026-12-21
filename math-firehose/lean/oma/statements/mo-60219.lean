import Mathlib

/-!
# Lower bounds for sums of S-units with explicit dependence on the number of terms

Source: MathOverflow question 60219, https://mathoverflow.net/questions/60219

Let `S` be a fixed finite set of places of `ℚ` containing the archimedean one. A rational number
`x` is an `S`-unit if `|x|_v = 1` for every place `v ∉ S`. For `S`-units `x_0, …, x_n` put
`N = ∏_{v ∈ S} |x_0 + ⋯ + x_n|_v` and `H = ∏_{v ∈ S} max(|x_0|_v, …, |x_n|_v)`. It is known
(Evertse) that if no subsum of `x_0 + ⋯ + x_n` vanishes, then for every `ε > 0` one has
`N > c H ^ (1 - ε)` with `c > 0` depending only on `ε`, `n` (and `S`). The question asks for an
explicit dependence on `n`, and in particular whether there is a lower bound of the form
`N > C ^ (-n ^ k) H ^ (1 - δ)` for some constants `C, k, δ > 0`; since `S` is fixed, these
constants may depend on `S`. `main` states that such a bound exists.

Formalization. The finite places in `S` are given by a finite set `S` of primes, and the
archimedean place is always included. `IsSUnit S x` says `x ≠ 0` and `v_p(x) = 0` for every prime
`p ∉ S`. `sumN S x` and `heightH S x` are the quantities `N` and `H` above, with `|·|_p` the
`p`-adic absolute value `padicNorm p`. The hypothesis that no subsum vanishes is required for
every nonempty set of indices. The bound is required for sums of at least two terms (`n ≥ 1`):
for a single `S`-unit the product formula gives `N = H = 1`, so the displayed inequality with
`n = 0` fails for every choice of constants, and the question is about sums. The exponent `δ` is
required to satisfy `δ < 1`: by the product formula `N ≥ 1` always, so with `δ ≥ 1` the bound
would hold trivially.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_60219

def IsSUnit (S : Finset ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p x = 0

noncomputable def sumN (S : Finset ℕ) {n : ℕ} (x : Fin (n + 1) → ℚ) : ℝ :=
  |((∑ i, x i : ℚ) : ℝ)| * ∏ p ∈ S, ((padicNorm p (∑ i, x i) : ℚ) : ℝ)

noncomputable def heightH (S : Finset ℕ) {n : ℕ} (x : Fin (n + 1) → ℚ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i => |((x i : ℚ) : ℝ)|) *
    ∏ p ∈ S, Finset.univ.sup' Finset.univ_nonempty fun i => ((padicNorm p (x i) : ℚ) : ℝ)

theorem main :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∃ C k δ : ℝ, 0 < C ∧ 0 < k ∧ 0 < δ ∧ δ < 1 ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : Fin (n + 1) → ℚ, (∀ i, IsSUnit S (x i)) →
          (∀ I : Finset (Fin (n + 1)), I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
            C ^ (-((n : ℝ) ^ k)) * heightH S x ^ (1 - δ) < sumN S x := by
  sorry

end OMA.S_mo_60219
