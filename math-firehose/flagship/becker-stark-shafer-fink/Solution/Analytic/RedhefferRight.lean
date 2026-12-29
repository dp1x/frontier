import Solution.Analytic.RedhefferTaylor

open scoped BigOperators

namespace Analytic

set_option maxHeartbeats 400000 in
lemma redheffer_right_half {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hx2 : Real.pi / 2 < x) :
    (Real.pi ^ 2 - x ^ 2) / (Real.pi ^ 2 + x ^ 2) < Real.sin x / x := by
  have hxpos : 0 < x := hx.1
  have hden : 0 < Real.pi ^ 2 + x ^ 2 := by positivity
  let y : ℝ := Real.pi - x
  have hy_def : y = Real.pi - x := rfl
  have hx_eq : x = Real.pi - y := by linarith [hy_def]
  have hy0 : 0 < y := by linarith [hy_def, hx.2]
  have hy_lt_half : y < Real.pi / 2 := by linarith [hy_def, hx.1]
  have hy_le_158 : y ≤ 1.58 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    linarith [hy_def, hy_lt_half, Real.pi_pos]
  have hsinx : Real.sin x = Real.sin y := by
    rw [hx_eq, Real.sin_pi_sub]
  have hleft_eq : (Real.pi ^ 2 - x ^ 2) * x = y * x * (Real.pi + x) := by
    have hsub : Real.pi - x = y := by linarith [hy_def]
    calc
      (Real.pi ^ 2 - x ^ 2) * x = (Real.pi - x) * (Real.pi + x) * x := by ring
      _ = y * x * (Real.pi + x) := by rw [hsub]; ring
  let D : ℝ := Real.sin y * (Real.pi ^ 2 + x ^ 2) - y * x * (Real.pi + x)
  have hD_pos : 0 < D := by
    by_cases hy_small : y ≤ 0.8
    · let B3 : ℝ := Real.pi - (Real.pi ^ 2 / 3) * y + (Real.pi / 3) * y ^ 2 - y ^ 3 / 6
      have hpi_ge : 3.14 ≤ Real.pi := le_of_lt Real.pi_gt_d2
      have hpi2_hi : Real.pi ^ 2 ≤ 9.93 := by
        nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
      have hcoef1 : Real.pi ^ 2 / 3 ≤ 3.31 := by nlinarith [hpi2_hi]
      have hterm1 : (Real.pi ^ 2 / 3) * y ≤ 3.31 * 0.8 := by
        have h1 : (Real.pi ^ 2 / 3) * y ≤ 3.31 * y :=
          mul_le_mul_of_nonneg_right hcoef1 (le_of_lt hy0)
        have h2 : 3.31 * y ≤ 3.31 * 0.8 :=
          mul_le_mul_of_nonneg_left hy_small (by norm_num)
        linarith
      have hterm2 : 0 ≤ (Real.pi / 3) * y ^ 2 := by positivity
      have hy3_le : y ^ 3 ≤ (0.8 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hy0) hy_small 3
      have hterm3 : y ^ 3 / 6 ≤ (0.8 : ℝ) ^ 3 / 6 :=
        div_le_div_of_nonneg_right hy3_le (by norm_num)
      have hB3_low : 0.406 ≤ B3 := by
        dsimp [B3]
        norm_num at hterm1 hterm3 ⊢
        linarith [hpi_ge, hterm1, hterm2, hterm3]
      have hB3_pos : 0 < B3 := by linarith
      have hsin3 : y - y ^ 3 / 6 ≤ Real.sin y := Real.sin_ge_sub_cube (le_of_lt hy0)
      have hfac : 0 ≤ Real.pi ^ 2 + x ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hsin3 hfac
      have hD_low_eq : (y - y ^ 3 / 6) * (Real.pi ^ 2 + x ^ 2) -
          y * x * (Real.pi + x) = y ^ 2 * B3 := by
        rw [hx_eq]
        dsimp [B3]
        ring
      have hD_ge : (y - y ^ 3 / 6) * (Real.pi ^ 2 + x ^ 2) -
          y * x * (Real.pi + x) ≤ D := by
        dsimp [D]
        linarith [hmul]
      have hlow_pos : 0 < (y - y ^ 3 / 6) * (Real.pi ^ 2 + x ^ 2) -
          y * x * (Real.pi + x) := by
        rw [hD_low_eq]
        exact mul_pos (sq_pos_of_ne_zero (ne_of_gt hy0)) hB3_pos
      linarith [hD_ge, hlow_pos]
    · have hy_gt : 0.8 < y := lt_of_not_ge hy_small
      let T6 : ℝ := 1 - y ^ 2 / 6 + y ^ 4 / 130
      let B6 : ℝ := Real.pi - (Real.pi ^ 2 / 3) * y + (Real.pi / 3) * y ^ 2 +
        (Real.pi ^ 2 / 65 - 1 / 6) * y ^ 3 - (Real.pi / 65) * y ^ 4 + y ^ 5 / 130
      have hy2_lt : y ^ 2 < 42 / 13 := by
        have h1 : y ^ 2 ≤ (1.58 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hy0) hy_le_158 2
        norm_num at h1
        linarith
      have hdiff_T : (1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040) - T6 =
          y ^ 4 * (1 / 1560 - y ^ 2 / 5040) := by
        dsimp [T6]
        ring
      have hcoef_T : 0 ≤ 1 / 1560 - y ^ 2 / 5040 := by linarith [hy2_lt]
      have hT6_le_T7 : T6 ≤ 1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040 := by
        have hnonneg : 0 ≤ y ^ 4 * (1 / 1560 - y ^ 2 / 5040) :=
          mul_nonneg (pow_nonneg (le_of_lt hy0) 4) hcoef_T
        linarith [hdiff_T, hnonneg]
      have hsin7 : y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 ≤ Real.sin y :=
        sin_ge_taylor7 (le_of_lt hy0)
      have hyT7_eq : y * (1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040) =
          y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 := by ring
      have hyT7_le : y * (1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040) ≤
          Real.sin y := by
        rw [hyT7_eq]
        exact hsin7
      have hT6_le_sin : y * T6 ≤ Real.sin y := by
        have h1 : y * T6 ≤ y * (1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040) :=
          mul_le_mul_of_nonneg_left hT6_le_T7 (le_of_lt hy0)
        exact le_trans h1 hyT7_le
      have hpi_ge : 3.14 ≤ Real.pi := le_of_lt Real.pi_gt_d2
      have hpi_le : Real.pi ≤ 3.15 := le_of_lt Real.pi_lt_d2
      have hpi2_lo : 9.85 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
      have hpi2_hi : Real.pi ^ 2 < 9.93 := by nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
      have hcoef1 : Real.pi ^ 2 / 3 ≤ 3.31 := by nlinarith [hpi2_hi]
      have hlin1 : -(Real.pi ^ 2 / 3) * y ≥ -3.31 * y := by
        have h := mul_le_mul_of_nonneg_right hcoef1 (le_of_lt hy0)
        linarith
      have hcoef2 : 1.04 ≤ Real.pi / 3 := by nlinarith [hpi_ge]
      have hlin2 : (Real.pi / 3) * y ^ 2 ≥ 1.04 * y ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hcoef2 (sq_nonneg y)
        linarith
      have hcoef3 : -0.016 ≤ Real.pi ^ 2 / 65 - 1 / 6 := by
        have hdiv := div_le_div_of_nonneg_right (le_of_lt hpi2_lo)
          (by norm_num : (0 : ℝ) ≤ 65)
        norm_num at hdiv
        linarith
      have hlin3 : (Real.pi ^ 2 / 65 - 1 / 6) * y ^ 3 ≥ -0.016 * y ^ 3 :=
        mul_le_mul_of_nonneg_right hcoef3 (pow_nonneg (le_of_lt hy0) 3)
      have hcoef4 : Real.pi / 65 ≤ 0.049 := by
        have hdiv := div_le_div_of_nonneg_right hpi_le (by norm_num : (0 : ℝ) ≤ 65)
        norm_num at hdiv
        linarith
      have hlin4 : -(Real.pi / 65) * y ^ 4 ≥ -0.049 * y ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_right hcoef4 (pow_nonneg (le_of_lt hy0) 4)
        linarith
      have hlin5 : 0 ≤ y ^ 5 / 130 := by positivity
      have hquad_diff : (3.14 - 3.31 * y + 1.04 * y ^ 2) -
          (3.14 - 3.31 * 1.58 + 1.04 * (1.58 : ℝ) ^ 2) =
          (1.58 - y) * (3.31 - 1.04 * (y + 1.58)) := by ring
      have hfac_nonneg : 0 ≤ (1.58 - y) * (3.31 - 1.04 * (y + 1.58)) := by
        apply mul_nonneg
        · linarith
        · linarith [hy_le_158]
      have hquad : 0.506 ≤ 3.14 - 3.31 * y + 1.04 * y ^ 2 := by
        have hlow : 3.14 - 3.31 * 1.58 + 1.04 * (1.58 : ℝ) ^ 2 ≤
            3.14 - 3.31 * y + 1.04 * y ^ 2 := by
          linarith only [hquad_diff, hfac_nonneg]
        have hconst : (0.506 : ℝ) ≤ 3.14 - 3.31 * 1.58 + 1.04 * (1.58 : ℝ) ^ 2 := by
          norm_num
        linarith only [hlow, hconst]
      have hy3_le : y ^ 3 ≤ (1.58 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hy0) hy_le_158 3
      have hy4_le : y ^ 4 ≤ (1.58 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (le_of_lt hy0) hy_le_158 4
      have hneg3 : -0.0632 ≤ -0.016 * y ^ 3 := by
        norm_num at hy3_le
        linarith only [hy3_le]
      have hneg4 : -0.3055 ≤ -0.049 * y ^ 4 := by
        norm_num at hy4_le
        linarith only [hy4_le]
      have hB6_low : 0.137 ≤ B6 := by
        dsimp [B6]
        linarith only [hpi_ge, hlin1, hlin2, hquad, hlin3, hneg3, hlin4, hneg4, hlin5]
      have hB6_pos : 0 < B6 := by linarith only [hB6_low]
      have hfac : 0 ≤ Real.pi ^ 2 + x ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hT6_le_sin hfac
      let Dlow : ℝ := y * T6 * (Real.pi ^ 2 + x ^ 2) - y * x * (Real.pi + x)
      have hD_ge : Dlow ≤ D := by
        dsimp [Dlow, D]
        linarith only [hmul]
      have hDlow_eq : Dlow = y ^ 2 * B6 := by
        dsimp [Dlow, T6, B6]
        rw [hx_eq]
        ring
      have hDlow_pos : 0 < Dlow := by
        rw [hDlow_eq]
        exact mul_pos (sq_pos_of_ne_zero (ne_of_gt hy0)) hB6_pos
      linarith only [hD_ge, hDlow_pos]
  rw [div_lt_div_iff_pos hden hxpos, hleft_eq, hsinx]
  linarith only [hD_pos]

end Analytic
