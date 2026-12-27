import Mathlib
import Solution.Bonse.General

open scoped BigOperators

namespace Bonse

lemma bonse_nth_succ_le_two_mul (i : ℕ) :
    Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := by
  have hpinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hpi : Nat.Prime (Nat.nth Nat.Prime i) := Nat.prime_nth_prime i
  obtain ⟨q, hqprime, hlt, hle⟩ := Nat.bertrand (Nat.nth Nat.Prime i) hpi.ne_zero
  have hleq : Nat.nth Nat.Prime (i + 1) ≤ q :=
    (Nat.nth_add_one_le_iff (p := Nat.Prime) hpinf hqprime).2 hlt
  exact le_trans hleq hle

lemma bonse_nth_five_le : Nat.nth Nat.Prime 5 ≤ 22 := by
  have h := bonse_nth_succ_le_two_mul 4
  have h4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_prime_four_eq_eleven
  have h' : Nat.nth Nat.Prime 5 ≤ 2 * 11 := by simpa [h4] using h
  norm_num at h'
  exact h'

lemma bonse_small_four : (Nat.nth Nat.Prime 4) ^ 2 <
    ∏ i ∈ Finset.range 4, Nat.nth Nat.Prime i := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  norm_num

lemma bonse_small_five : (Nat.nth Nat.Prime 5) ^ 2 <
    ∏ i ∈ Finset.range 5, Nat.nth Nat.Prime i := by
  have hle := bonse_nth_five_le
  have hsq : (Nat.nth Nat.Prime 5) ^ 2 ≤ 484 := by
    have hpow : (Nat.nth Nat.Prime 5) ^ 2 ≤ 22 ^ 2 :=
      pow_le_pow_left₀ (Nat.zero_le _) hle 2
    norm_num at hpow
    exact hpow
  have hprod4 : (∏ i ∈ Finset.range 4, Nat.nth Nat.Prime i) = 210 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_three_eq_seven]
    norm_num
  have hprod5 : (∏ i ∈ Finset.range 5, Nat.nth Nat.Prime i) = 2310 := by
    rw [Finset.prod_range_succ, hprod4, Nat.nth_prime_four_eq_eleven]
    norm_num
  rw [hprod5]
  exact lt_of_le_of_lt hsq (by norm_num)

lemma bonse_primes_part : ∀ n : ℕ, 4 ≤ n →
    (Nat.nth Nat.Prime n) ^ 2 < ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
  intro n hn
  by_cases h4 : n = 4
  · subst n
    exact bonse_small_four
  · by_cases h5 : n = 5
    · subst n
      exact bonse_small_five
    · have hn6 : 6 ≤ n := by omega
      have hgen := (bonse_general_part (2 : ℝ) 2 (by norm_num) le_rfl
        (fun i : ℕ => (Nat.nth Nat.Prime i : ℝ))
        (by norm_num [Nat.nth_prime_zero_eq_two])
        (fun i j hij => by
          dsimp only
          exact_mod_cast (Nat.nth_monotone (p := Nat.Prime) Nat.infinite_setOfPred_prime hij))
        (fun i => by
          dsimp only
          exact_mod_cast bonse_nth_succ_le_two_mul i)
        n).2
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hK : (2 : ℝ) + 3 * (Real.log 2 / Real.log 2) = 5 := by
        rw [div_self hlog2]
        norm_num
      have hKlt : (2 : ℝ) + 3 * (Real.log 2 / Real.log 2) < (n : ℝ) := by
        rw [hK]
        exact_mod_cast (show 5 < n by omega)
      have hreal : (Nat.nth Nat.Prime n : ℝ) ^ 2 <
          ∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℝ) := hgen hKlt
      have hnat : (Nat.nth Nat.Prime n) ^ 2 <
          ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
        exact_mod_cast hreal
      exact hnat

lemma bonse_equality_witness :
    ∃ a : ℕ → ℝ, a 0 = 2 ∧ Monotone a ∧ (∀ i : ℕ, a (i + 1) ≤ 2 * a i) ∧
      a 5 ^ 2 = ∏ i ∈ Finset.range 5, a i := by
  refine ⟨fun i : ℕ => (2 : ℝ) ^ max 1 (i - 2), ?_, ?_, ?_, ?_⟩
  · norm_num
  · intro i j hij
    dsimp only
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (max_le_max le_rfl (Nat.sub_le_sub_right hij 2))
  · intro i
    dsimp only
    have hexp : max 1 (i + 1 - 2) ≤ max 1 (i - 2) + 1 := by
      by_cases h : i ≤ 2
      · have hleft : max 1 (i + 1 - 2) = 1 := max_eq_left (by omega)
        have hright : 1 ≤ max 1 (i - 2) := le_max_left 1 (i - 2)
        rw [hleft]
        omega
      · have hi3 : 3 ≤ i := by omega
        have hleft : max 1 (i + 1 - 2) = i - 1 := by
          rw [show i + 1 - 2 = i - 1 by omega]
          exact max_eq_right (by omega)
        have hright : max 1 (i - 2) = i - 2 := max_eq_right (by omega)
        rw [hleft, hright]
        omega
    calc (2 : ℝ) ^ max 1 (i + 1 - 2)
        ≤ (2 : ℝ) ^ (max 1 (i - 2) + 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
      _ = 2 * (2 : ℝ) ^ max 1 (i - 2) := by rw [pow_succ]; ring
  · norm_num [Finset.prod_range_succ]

theorem bonse_generalized_and_primes_aux :
    (∀ (μ lam : ℝ), 1 < μ → μ ≤ lam →
      ∀ (a : ℕ → ℝ), a 0 = μ → Monotone a → (∀ i : ℕ, a (i + 1) ≤ lam * a i) →
      ∀ n : ℕ,
        let K : ℝ := 2 + 3 * (Real.log lam / Real.log μ)
        (K ≤ (n : ℝ) → a n ^ 2 ≤ ∏ i ∈ Finset.range n, a i) ∧
        (K < (n : ℝ) → a n ^ 2 < ∏ i ∈ Finset.range n, a i)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (Nat.nth Nat.Prime n) ^ 2 < ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) := by
  exact ⟨bonse_general_part, bonse_primes_part⟩

end Bonse
