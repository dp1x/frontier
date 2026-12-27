import Solution.RadoPopoviciu.Popoviciu
import Solution.RadoPopoviciu.Rado

open scoped BigOperators

namespace RadoPopoviciu

theorem rado_and_popoviciu_amgm_aux (x : ℕ → ℝ) (hx : ∀ i : ℕ, 0 < x i) :
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (amPrefix x n - gmPrefix x n) ≤
        ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ∧
      ((n : ℝ) * (amPrefix x n - gmPrefix x n) =
        ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ↔
          x n = gmPrefix x n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (amPrefix x n / gmPrefix x n) ^ n ≤
        (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ∧
      ((amPrefix x n / gmPrefix x n) ^ n =
        (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ↔
          x n = amPrefix x n)) ∧
    (∀ n : ℕ, 1 ≤ n → gmPrefix x n ≤ amPrefix x n) := by
  have hrado : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (amPrefix x n - gmPrefix x n) ≤
        ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ∧
      ((n : ℝ) * (amPrefix x n - gmPrefix x n) =
        ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ↔
          x n = gmPrefix x n) := by
    intro n hn
    exact rado_step x hx hn
  have hpop : ∀ n : ℕ, 1 ≤ n →
      (amPrefix x n / gmPrefix x n) ^ n ≤
        (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ∧
      ((amPrefix x n / gmPrefix x n) ^ n =
        (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ↔
          x n = amPrefix x n) := by
    intro n hn
    exact popoviciu_step x hx hn
  have hamgm_succ : ∀ k : ℕ, gmPrefix x (k + 1) ≤ amPrefix x (k + 1) := by
    intro k
    induction k with
    | zero =>
        have hgm1 : gmPrefix x 1 = x 0 := by
          unfold gmPrefix
          rw [Finset.prod_range_one]
          simp only [Nat.cast_one, inv_one]
          rw [Real.rpow_one]
        have ham1 : amPrefix x 1 = x 0 := by
          unfold amPrefix
          rw [Finset.sum_range_one, Nat.cast_one, div_one]
        rw [hgm1, ham1]
        exact le_rfl
    | succ k ih =>
        have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hrado_k := (hrado (k + 1) hn1).1
        have hnonneg : 0 ≤ (k + 1 : ℝ) * (amPrefix x (k + 1) - gmPrefix x (k + 1)) := by
          apply mul_nonneg
          · exact Nat.cast_nonneg (k + 1)
          · linarith
        have hstep_nonneg : 0 ≤ ((k + 1 + 1 : ℕ) : ℝ) *
            (amPrefix x (k + 1 + 1) - gmPrefix x (k + 1 + 1)) := by
          exact le_trans hnonneg hrado_k
        have hpos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos (k + 1)
        have hdiff_nonneg : 0 ≤ amPrefix x (k + 1 + 1) - gmPrefix x (k + 1 + 1) := by
          by_contra hneg
          have hneg' : amPrefix x (k + 1 + 1) - gmPrefix x (k + 1 + 1) < 0 :=
            lt_of_not_ge hneg
          have hprod_neg : ((k + 1 + 1 : ℕ) : ℝ) *
              (amPrefix x (k + 1 + 1) - gmPrefix x (k + 1 + 1)) < 0 :=
            mul_neg_of_pos_of_neg hpos hneg'
          linarith
        linarith
  have hamgm : ∀ n : ℕ, 1 ≤ n → gmPrefix x n ≤ amPrefix x n := by
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simpa using hamgm_succ k
  exact ⟨hrado, hpop, hamgm⟩

end RadoPopoviciu
