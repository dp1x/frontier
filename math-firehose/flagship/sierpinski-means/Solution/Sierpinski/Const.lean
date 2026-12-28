import Solution.Sierpinski.Helpers

open scoped BigOperators

namespace Sierpinski

lemma R_one (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) :
    spA x 1 ^ (1 - 1) * spH x 1 / spG x 1 ^ 1 = 1 := by
  have hA : spA x 1 = x 0 := by simp [spA]
  have hH : spH x 1 = x 0 := by simp [spH]
  have hG : spG x 1 = x 0 := by simp [spG]
  rw [hA, hH, hG]
  have hx0 : x 0 ≠ 0 := ne_of_gt (hx 0)
  simp [hx0]

lemma R_two (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) :
    spA x 2 ^ (2 - 1) * spH x 2 / spG x 2 ^ 2 = 1 := by
  have hA : spA x 2 = (x 0 + x 1) / 2 := by
    unfold spA
    norm_num [Finset.sum_range_succ]
  have hG : spG x 2 ^ 2 = x 0 * x 1 := by
    rw [spG_pow x hx (by norm_num : 0 < 2)]
    norm_num [Finset.prod_range_succ]
  have hH : spH x 2 = 2 / ((x 0)⁻¹ + (x 1)⁻¹) := by
    unfold spH
    norm_num [Finset.sum_range_succ]
  have hx0 : x 0 ≠ 0 := ne_of_gt (hx 0)
  have hx1 : x 1 ≠ 0 := ne_of_gt (hx 1)
  have hxsum : x 0 + x 1 ≠ 0 := by
    have h0 := hx 0
    have h1 := hx 1
    linarith
  rw [hA, hG, hH]
  norm_num
  field_simp [hx0, hx1, hxsum]
  rw [add_comm (x 1) (x 0)]
  exact div_self hxsum

lemma spA_eq_const_of_all (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {c : ℝ}
    (h : ∀ i < n, x i = c) : spA x n = c := by
  unfold spA
  have hsum : (∑ i ∈ Finset.range n, x i) = (n : ℝ) * c := by
    calc
      (∑ i ∈ Finset.range n, x i) = ∑ _i ∈ Finset.range n, c := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact h i (Finset.mem_range.mp hi)
      _ = (n : ℝ) * c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum, mul_comm ((n : ℝ)) c]
  exact mul_div_cancel_right₀ c (by exact_mod_cast Nat.ne_of_gt hn)

lemma spH_eq_const_of_all (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hc : 0 < c) (h : ∀ i < n, x i = c) : spH x n = c := by
  unfold spH
  have hsum : (∑ i ∈ Finset.range n, (x i)⁻¹) = (n : ℝ) * c⁻¹ := by
    calc
      (∑ i ∈ Finset.range n, (x i)⁻¹) = ∑ _i ∈ Finset.range n, c⁻¹ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h i (Finset.mem_range.mp hi)]
      _ = (n : ℝ) * c⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp [hnR, ne_of_gt hc]

lemma spG_eq_const_of_all (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) (h : ∀ i < n, x i = c) : spG x n = c := by
  have hprod : (∏ i ∈ Finset.range n, x i) = c ^ n := by
    calc
      (∏ i ∈ Finset.range n, x i) = ∏ _i ∈ Finset.range n, c := by
        refine Finset.prod_congr rfl fun i hi => ?_
        exact h i (Finset.mem_range.mp hi)
      _ = c ^ n := by rw [Finset.prod_const, Finset.card_range]
  unfold spG
  rw [hprod]
  exact Real.pow_rpow_inv_natCast (le_of_lt hc) (Nat.ne_of_gt hn)

end Sierpinski
