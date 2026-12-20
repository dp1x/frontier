import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduction of `PerfectNumbers.odd_perfect_number.lower_bound.R2.H2`

The step asks, for an odd perfect `n` such that `3` does not divide `n` exactly
once, for both `n > 10 ^ 1500` and `n.primeFactorsList.length >= 101`.

The shared structure is Euler's decomposition of an odd perfect number:
`n = q ^ k * m ^ 2` with `q` prime, `q % 4 = 1`, `k % 4 = 1` and `q` not
dividing `m`.  The reduction isolates that structural theorem (`H1`) and states
the two bounds on the components: `H2` is the size of the product and `H3` is
the exponent count.

The decomposition is unique: `k` is odd, so `q` is the only prime whose
exponent in `n` is odd, and `m` is determined by `n = q ^ k * m ^ 2`.  Hence,
once `H1` is available, `H2` and `H3` are exactly the two target bounds and not
strengthenings of them.

`main` reassembles the target.  The size bound is `H2` after substituting
`n = q ^ k * m ^ 2`.  The factor-count bound is `H3` together with
`cardFactors (q ^ k * m ^ 2) = k + 2 * cardFactors m`, which is proved from the
multiplicativity of `cardFactors` (the Euler prime contributes `k` factors and
every factor of the square part is counted twice).
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1

open Nat

/-- Euler's decomposition of an odd perfect number: `n = q ^ k * m ^ 2`, where
`q` is a prime with `q % 4 = 1`, the exponent satisfies `k % 4 = 1`, and `q`
does not divide `m`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → Perfect n →
    ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ ¬ q ∣ m ∧ n = q ^ k * m ^ 2

/-- The size bound, read on the Euler components: `q ^ k * m ^ 2 > 10 ^ 1500`. -/
def H2 : Prop :=
  ∀ n q k m : ℕ, Odd n → Perfect n → (¬ 3 ∣ n ∨ 9 ∣ n) → q.Prime → q % 4 = 1 →
    k % 4 = 1 → ¬ q ∣ m → n = q ^ k * m ^ 2 → 10 ^ 1500 < q ^ k * m ^ 2

/-- The factor-count bound, read on the Euler components: the Euler prime
contributes `k` factors and the square part contributes each of its factors
twice, so `k + 2 * m.primeFactorsList.length >= 101`. -/
def H3 : Prop :=
  ∀ n q k m : ℕ, Odd n → Perfect n → (¬ 3 ∣ n ∨ 9 ∣ n) → q.Prime → q % 4 = 1 →
    k % 4 = 1 → ¬ q ∣ m → n = q ^ k * m ^ 2 →
      101 ≤ k + 2 * m.primeFactorsList.length

theorem main : H1 → H2 → H3 →
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2.H2 := by
  intro h1 h2 h3 n hn hp h3n
  obtain ⟨q, k, m, hq, hq4, hk4, hqm, hn_eq⟩ := h1 n hn hp
  have hsize := h2 n q k m hn hp h3n hq hq4 hk4 hqm hn_eq
  have hcount := h3 n q k m hn hp h3n hq hq4 hk4 hqm hn_eq
  have hm0 : m ≠ 0 := by
    intro hm
    have h02 : (0 : ℕ) ^ 2 = 0 := by norm_num
    rw [hm, h02, mul_zero] at hn_eq
    obtain ⟨t, ht⟩ := hn
    omega
  have hcard : (q ^ k * m ^ 2).primeFactorsList.length
      = k + 2 * m.primeFactorsList.length := by
    rw [← ArithmeticFunction.cardFactors_apply]
    rw [ArithmeticFunction.cardFactors_mul (pow_pos hq.pos k).ne'
        (pow_pos (Nat.pos_of_ne_zero hm0) 2).ne',
      ArithmeticFunction.cardFactors_apply_prime_pow hq,
      ArithmeticFunction.cardFactors_pow,
      ArithmeticFunction.cardFactors_apply]
    try ring
  exact ⟨by rw [hn_eq]; exact hsize, by rw [hn_eq, hcard]; exact hcount⟩

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1
