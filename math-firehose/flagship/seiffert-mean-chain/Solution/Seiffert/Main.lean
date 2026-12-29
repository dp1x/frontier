import Solution.Seiffert.OneDTrig

namespace Seiffert

theorem seiffert_mean_chain_aux {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    smG a b < smL a b ∧
    smL a b < smP a b ∧
    smP a b < smA a b ∧
    smA a b < smT a b ∧
    smT a b < smQ a b := by
  have hb : 0 < b := lt_trans ha hab
  let A : ℝ := (a + b) / 2
  let x : ℝ := (b - a) / (b + a)
  have hA : 0 < A := by dsimp [A]; linarith
  have hsum : 0 < b + a := by linarith
  have hsum_ne : b + a ≠ 0 := ne_of_gt hsum
  have hx0 : 0 < x := by
    dsimp [x]
    exact div_pos (by linarith) hsum
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one hsum]
    linarith
  have hx : x ∈ Set.Ioo 0 1 := ⟨hx0, hx1⟩
  have ha_eq : a = A * (1 - x) := by
    dsimp [A, x]
    field_simp [hsum_ne]
    ring
  have hb_eq : b = A * (1 + x) := by
    dsimp [A, x]
    field_simp [hsum_ne]
    ring
  have hsub_eq : b - a = 2 * A * x := by
    dsimp [A, x]
    field_simp [hsum_ne]
    ring
  have hAeq : smA a b = A := rfl
  have hG : smG a b = A * Real.sqrt (1 - x ^ 2) := by
    unfold smG
    rw [ha_eq, hb_eq]
    have hprod : A * (1 - x) * (A * (1 + x)) = A ^ 2 * (1 - x ^ 2) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq (le_of_lt hA)]
  have hldiff_pos : 0 < ldiff x := by
    unfold ldiff
    have h1 : 0 < 1 - x := by linarith
    have h2 : 1 - x < 1 + x := by linarith
    linarith [Real.log_lt_log h1 h2]
  have hL : smL a b = A * (2 * x / ldiff x) := by
    unfold smL
    have hlogb : Real.log b = Real.log A + Real.log (1 + x) := by
      rw [hb_eq, Real.log_mul (ne_of_gt hA) (by linarith [hx0] : (1 + x) ≠ 0)]
    have hloga : Real.log a = Real.log A + Real.log (1 - x) := by
      rw [ha_eq, Real.log_mul (ne_of_gt hA) (by linarith [hx1] : (1 - x) ≠ 0)]
    rw [hsub_eq, hlogb, hloga]
    have hden_eq : (Real.log A + Real.log (1 + x)) - (Real.log A + Real.log (1 - x))
        = Real.log (1 + x) - Real.log (1 - x) := by ring
    rw [hden_eq]
    unfold ldiff
    have hne : Real.log (1 + x) - Real.log (1 - x) ≠ 0 := by
      have h := hldiff_pos
      unfold ldiff at h
      linarith
    field_simp [hne]
  have harc_pos : 0 < Real.arcsin x := Real.arcsin_pos.mpr hx0
  have hP : smP a b = A * (x / Real.arcsin x) := by
    unfold smP
    change (b - a) / (2 * Real.arcsin x) = A * (x / Real.arcsin x)
    rw [hsub_eq]
    have harc_ne : Real.arcsin x ≠ 0 := ne_of_gt harc_pos
    field_simp [harc_ne]
  have harctan_pos : 0 < Real.arctan x := Real.arctan_pos.mpr hx0
  have hT : smT a b = A * (x / Real.arctan x) := by
    unfold smT
    change (b - a) / (2 * Real.arctan x) = A * (x / Real.arctan x)
    rw [hsub_eq]
    have harctan_ne : Real.arctan x ≠ 0 := ne_of_gt harctan_pos
    field_simp [harctan_ne]
  have hQ : smQ a b = A * Real.sqrt (1 + x ^ 2) := by
    unfold smQ
    rw [ha_eq, hb_eq]
    have harg : ((A * (1 - x)) ^ 2 + (A * (1 + x)) ^ 2) / 2 =
        A ^ 2 * (1 + x ^ 2) := by
      field_simp
      ring
    rw [harg, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq (le_of_lt hA)]
  have hs0 : 0 < Real.sqrt (1 - x ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hx0, hx1])
  have h1 : smG a b < smL a b := by
    rw [hG, hL]
    refine mul_lt_mul_of_pos_left ?_ hA
    have hf1 := f1_pos hx
    have h' : ldiff x < 2 * x / Real.sqrt (1 - x ^ 2) := by
      dsimp [f1] at hf1
      linarith
    have h'' : ldiff x * Real.sqrt (1 - x ^ 2) < 2 * x := by
      rwa [lt_div_iff₀ hs0] at h'
    rw [lt_div_iff₀ hldiff_pos, mul_comm (Real.sqrt (1 - x ^ 2)) (ldiff x)]
    exact h''
  have h2 : smL a b < smP a b := by
    rw [hL, hP]
    refine mul_lt_mul_of_pos_left ?_ hA
    rw [div_lt_div_iff_pos hldiff_pos harc_pos]
    have hf2 := f2_pos hx
    have hlt : 2 * Real.arcsin x < ldiff x := by
      dsimp [f2] at hf2
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt hx0
    have heq : 2 * x * Real.arcsin x = x * (2 * Real.arcsin x) := by ring
    rw [heq]
    exact hmul
  have h3 : smP a b < smA a b := by
    rw [hP, hAeq]
    have hfrac : x / Real.arcsin x < 1 := by
      rw [div_lt_one harc_pos]
      have hf3 := f3_pos hx
      dsimp [f3] at hf3
      linarith
    simpa using mul_lt_mul_of_pos_left hfrac hA
  have h4 : smA a b < smT a b := by
    rw [hAeq, hT]
    have h1' : (1 : ℝ) < x / Real.arctan x := by
      rw [one_lt_div harctan_pos]
      exact Real.arctan_lt_self hx0
    simpa using mul_lt_mul_of_pos_left h1' hA
  have h5 : smT a b < smQ a b := by
    rw [hT, hQ]
    refine mul_lt_mul_of_pos_left ?_ hA
    have hs2pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_iff₀ harctan_pos]
    have hf5 := f5_pos hx
    dsimp [f5] at hf5
    have hlt : x / Real.sqrt (1 + x ^ 2) < Real.arctan x := by linarith
    have hmul := (div_lt_iff₀ hs2pos).mp hlt
    rw [mul_comm (Real.sqrt (1 + x ^ 2)) (Real.arctan x)]
    exact hmul
  exact ⟨h1, h2, h3, h4, h5⟩

end Seiffert
