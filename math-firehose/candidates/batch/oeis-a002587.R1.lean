import OMAStatements.S_oeis_a002587

/-!
# Reduction of oeis-a002587 via the abc conjecture and Granville's theorem

As noted in OEIS A002587, Granville proved that under the Masser-Oesterle abc
conjecture the largest prime factor of 2^n + 1 satisfies P(2^n + 1) >> n^2
infinitely often. This reduction separates:
* H1: the Masser-Oesterle abc conjecture;
* H2: Granville's conditional implication from abc to the quadratic lower bound
  on largestPrimeFactor (2^n + 1).
-/

namespace OMA.R_oeis_a002587_R1

open OMA.S_oeis_a002587

/-- The Masser-Oesterle abc conjecture: for every eps > 0 there exists K > 0 such that
every coprime positive triple a + b = c satisfies c <= K * rad(a * b * c)^(1 + eps). -/
def H1 : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)) ^ (1 + eps)

/-- Granville's conditional theorem: the abc conjecture implies
largestPrimeFactor (2^n + 1) >= c * n^2 infinitely often for some c > 0. -/
def H2 : Prop :=
  (∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)) ^ (1 + eps)) →
  ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * (n : ℝ) ^ 2 ≤ (largestPrimeFactor (2 ^ n + 1) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002587.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_oeis_a002587_R1
