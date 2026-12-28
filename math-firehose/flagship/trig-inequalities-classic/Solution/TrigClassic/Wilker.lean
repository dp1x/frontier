import Solution.TrigClassic.Mitrinovic

open scoped BigOperators

namespace TrigClassic

theorem wilker_huygens :
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      2 < (Real.sin x / x) ^ 2 + Real.tan x / x) ∧
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      3 < 2 * (Real.sin x / x) + Real.tan x / x) := by
  constructor
  · intro x hx
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hcos_lt1 : Real.cos x < 1 := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := (0 : ℝ)) (y := x)
        (le_refl (0 : ℝ)) (le_trans hx.2.le (by linarith [Real.pi_pos])) hx.1
      simpa using h
    let u : ℝ := Real.cos x ^ ((1 : ℝ) / 3)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hcos_pos _
    have hu_lt1 : u < 1 := Real.rpow_lt_one hcos_pos.le hcos_lt1 (by norm_num)
    have hmit : u < Real.sin x / x := by
      simpa [u] using mitrinovic_adamovic x hx
    have hsq_lt : u ^ 2 < (Real.sin x / x) ^ 2 :=
      pow_lt_pow_left₀ hmit (le_of_lt hu_pos) (by norm_num)
    have ht := tan_div_x_gt_inv_u2 hx
    have hsum_lt : u ^ 2 + 1 / u ^ 2 < (Real.sin x / x) ^ 2 + Real.tan x / x :=
      add_lt_add hsq_lt ht
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero (ne_of_gt hu_pos)
    have hu2_ne1 : u ^ 2 ≠ 1 := by
      have hu2_lt1 : u ^ 2 < 1 := by
        have hprod : 0 < (1 - u) * (1 + u) := mul_pos (by linarith) (by linarith)
        nlinarith [hprod]
      exact ne_of_lt hu2_lt1
    have h3 : 2 < u ^ 2 + 1 / u ^ 2 := by
      have hEq : u ^ 2 + 1 / u ^ 2 - 2 = (u ^ 2 - 1) ^ 2 / u ^ 2 := by
        field_simp [ne_of_gt hu2_pos]
        ring
      have hpos : 0 < u ^ 2 + 1 / u ^ 2 - 2 := by
        rw [hEq]
        exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu2_ne1)) hu2_pos
      linarith
    exact lt_trans h3 hsum_lt
  · intro x hx
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hcos_lt1 : Real.cos x < 1 := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := (0 : ℝ)) (y := x)
        (le_refl (0 : ℝ)) (le_trans hx.2.le (by linarith [Real.pi_pos])) hx.1
      simpa using h
    let u : ℝ := Real.cos x ^ ((1 : ℝ) / 3)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hcos_pos _
    have hu_lt1 : u < 1 := Real.rpow_lt_one hcos_pos.le hcos_lt1 (by norm_num)
    have hmit : u < Real.sin x / x := by
      simpa [u] using mitrinovic_adamovic x hx
    have ht := tan_div_x_gt_inv_u2 hx
    have h2u_lt : 2 * u < 2 * (Real.sin x / x) :=
      mul_lt_mul_of_pos_left hmit (by norm_num)
    have hsum_lt : 2 * u + 1 / u ^ 2 < 2 * (Real.sin x / x) + Real.tan x / x :=
      add_lt_add h2u_lt ht
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero (ne_of_gt hu_pos)
    have h3 : 3 < 2 * u + 1 / u ^ 2 := by
      have hEq : 2 * u + 1 / u ^ 2 - 3 = (u - 1) ^ 2 * (2 * u + 1) / u ^ 2 := by
        field_simp [ne_of_gt hu2_pos]
        ring
      have hpos : 0 < 2 * u + 1 / u ^ 2 - 3 := by
        rw [hEq]
        exact div_pos
          (mul_pos (sq_pos_of_ne_zero (by linarith [hu_lt1])) (by linarith [hu_pos]))
          hu2_pos
      linarith
    exact lt_trans h3 hsum_lt


end TrigClassic
