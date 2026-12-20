import FormalConjectures.Wikipedia.PerfectNumbers
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @bigdegenenergy
namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2

open Nat
open scoped BigOperators

/-- A factor of 3 occurring exactly once forces the divisor sum to be a multiple of 4. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ∣ n → ¬ 9 ∣ n → ¬ Perfect n

/-- Both bounds in the complementary case. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → Perfect n → (¬ 3 ∣ n ∨ 9 ∣ n) →
    n > 10^1500 ∧ n.primeFactorsList.length ≥ 101

lemma h1_proof : H1 := by
  intro n hn h3 h9 hp
  obtain ⟨m, hm⟩ := h3
  have hc : Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    rintro ⟨k, hk⟩
    exact h9 ⟨k, by rw [hm, hk, ← Nat.mul_assoc]⟩)
  have hsum3 : (∑ d ∈ (3 : ℕ).divisors, d) = 4 := by
    rw [Nat.prime_three.divisors]
    simp [Finset.sum_insert]
  have hpos : 0 < n := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hsum := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hp
  have heq : 2 * n = 4 * (∑ d ∈ m.divisors, d) := by
    rw [← hsum, hm, hc.sum_divisors_mul, hsum3]
  obtain ⟨k, hk⟩ := hn
  omega

theorem main : H1 → H2 → type_of% @PerfectNumbers.odd_perfect_number.lower_bound := by
  intro h1 h2 n hn hp
  by_cases h3 : 3 ∣ n
  · by_cases h9 : 9 ∣ n
    · exact h2 n hn hp (Or.inr h9)
    · exact (h1 n hn h3 h9 hp).elim
  · exact h2 n hn hp (Or.inl h3)

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2
