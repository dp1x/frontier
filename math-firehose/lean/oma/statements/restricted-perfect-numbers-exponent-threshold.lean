import Mathlib.NumberTheory.Divisors

/-!
# No perfect numbers for divisor sums restricted to high prime exponents

Source: Ahmed Gaber, *ℓ-abundant numbers and extremal divisor sums*,
Definitions 2.1–2.2 and Conjecture 3.5,
https://arxiv.org/html/2611.32068v1#S3.Thmtheorem5.

For a positive integer `n` and a threshold `ell`, sum the divisors `d` of `n`
whose every prime divisor occurs in `d` with exponent at least `ell`.
For each prime `p` dividing `d`, this exponent condition means that `p ^ ell`
 divides `d`. The divisor `1` qualifies because it has no prime divisors.
The conjecture states that for `ell ≥ 2` this sum never equals `2 * n`.
-/

namespace OMA.S_restricted_perfect_numbers_exponent_threshold

/-- Every prime divisor of `d` occurs with exponent at least `ell`. -/
def IsFull (ell d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → p ^ ell ∣ d

/-- Sum of the `ell`-full divisors of `n`. -/
noncomputable def restrictedSum (ell n : ℕ) : ℕ := by
  classical
  exact ∑ d ∈ n.divisors.filter (IsFull ell), d

/-- Gaber's Conjecture 3.5: no positive integer is `ell`-perfect for `ell ≥ 2`. -/
theorem main : ∀ ell n : ℕ, 2 ≤ ell → 0 < n → restrictedSum ell n ≠ 2 * n := by
  sorry

end OMA.S_restricted_perfect_numbers_exponent_threshold
