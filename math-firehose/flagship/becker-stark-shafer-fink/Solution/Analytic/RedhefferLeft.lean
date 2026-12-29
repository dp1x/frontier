import Solution.Analytic.RedhefferTaylor

open scoped BigOperators

namespace Analytic

lemma redheffer_left_half {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hx2 : x ≤ Real.pi / 2) :
    (Real.pi ^ 2 - x ^ 2) / (Real.pi ^ 2 + x ^ 2) < Real.sin x / x := by
  have hxpos : 0 < x := hx.1
  let u : ℝ := x ^ 2
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hxlt : x < 1.58 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    linarith [Real.pi_pos]
  have hu_le : u ≤ 2.5 := by
    dsimp [u]
    have hsq : x ^ 2 < (1.58 : ℝ) ^ 2 := by
      nlinarith [hxpos, hxlt]
    norm_num at hsq
    linarith
  have hpi2_lo : 9.85 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
  have hpi2_hi : Real.pi ^ 2 < 9.93 := by nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
  let T : ℝ := 1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040
  have hsin := sin_ge_taylor7 (le_of_lt hxpos)
  have hlin_eq : x * T = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
    dsimp [T, u]
    ring
  have hxT_le : x * T ≤ Real.sin x := by
    rw [hlin_eq]
    exact hsin
  have hT_le : T ≤ Real.sin x / x := by
    rw [le_div_iff₀ hxpos]
    simpa [mul_comm] using hxT_le
  have hden : 0 < Real.pi ^ 2 + u := by positivity
  have hpoly : T * (Real.pi ^ 2 + u) - (Real.pi ^ 2 - u) =
      u * ((2 - Real.pi ^ 2 / 6) + (Real.pi ^ 2 / 120 - 1 / 6) * u +
        (1 / 120 - Real.pi ^ 2 / 5040) * u ^ 2 - u ^ 3 / 5040) := by
    dsimp [T]
    ring
  have hA : 0.345 ≤ 2 - Real.pi ^ 2 / 6 := by nlinarith [hpi2_hi]
  have hB : -0.09 ≤ Real.pi ^ 2 / 120 - 1 / 6 := by nlinarith [hpi2_lo]
  have hC : 0 ≤ 1 / 120 - Real.pi ^ 2 / 5040 := by nlinarith [hpi2_hi]
  have hBterm : -0.09 * u ≤ (Real.pi ^ 2 / 120 - 1 / 6) * u :=
    mul_le_mul_of_nonneg_right hB (le_of_lt hu0)
  have hBterm2 : -0.09 * 2.5 ≤ -0.09 * u :=
    mul_le_mul_of_nonpos_left hu_le (by norm_num)
  have hCterm : 0 ≤ (1 / 120 - Real.pi ^ 2 / 5040) * u ^ 2 :=
    mul_nonneg hC (sq_nonneg u)
  have hu3_le : u ^ 3 ≤ (2.5 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hu0) hu_le 3
  have hCube : -(15.625 : ℝ) / 5040 ≤ -u ^ 3 / 5040 := by
    norm_num at hu3_le ⊢
    have hdiv := div_le_div_of_nonneg_right hu3_le (by norm_num : (0 : ℝ) ≤ 5040)
    linarith
  have hinner_lo : 0.1168 ≤ (2 - Real.pi ^ 2 / 6) +
      (Real.pi ^ 2 / 120 - 1 / 6) * u +
      (1 / 120 - Real.pi ^ 2 / 5040) * u ^ 2 - u ^ 3 / 5040 := by
    nlinarith [hA, hBterm, hBterm2, hCterm, hCube]
  have hinner_pos : 0 < (2 - Real.pi ^ 2 / 6) +
      (Real.pi ^ 2 / 120 - 1 / 6) * u +
      (1 / 120 - Real.pi ^ 2 / 5040) * u ^ 2 - u ^ 3 / 5040 := by
    linarith
  have hpoly_pos : 0 < T * (Real.pi ^ 2 + u) - (Real.pi ^ 2 - u) := by
    rw [hpoly]
    exact mul_pos hu0 hinner_pos
  have hratio_lt : (Real.pi ^ 2 - u) / (Real.pi ^ 2 + u) < T := by
    rw [div_lt_iff₀ hden]
    linarith
  have hratio_eq : (Real.pi ^ 2 - x ^ 2) / (Real.pi ^ 2 + x ^ 2) =
      (Real.pi ^ 2 - u) / (Real.pi ^ 2 + u) := by rfl
  rw [hratio_eq]
  exact lt_of_lt_of_le hratio_lt hT_le

end Analytic
