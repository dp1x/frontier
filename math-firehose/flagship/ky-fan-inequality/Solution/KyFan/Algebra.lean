import Solution.KyFan.Helpers

namespace KyFan

lemma ratio_eq_inv_iff {Sx Sy c : ℝ} (hSx : 0 < Sx) (hc : 0 < c) :
    Sy / Sx = c⁻¹ ↔ c * Sy = Sx := by
  have hSxne : Sx ≠ 0 := ne_of_gt hSx
  have hcne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have h' : Sy = c⁻¹ * Sx := by
      calc
        Sy = (Sy / Sx) * Sx := (div_mul_cancel₀ Sy hSxne).symm
        _ = c⁻¹ * Sx := by rw [h]
    calc
      c * Sy = c * (c⁻¹ * Sx) := by rw [h']
      _ = Sx := by rw [← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
  · intro h
    have hmul : (Sy / Sx) * c = 1 := by
      rw [div_mul_eq_mul_div, mul_comm Sy c, h, div_self hSxne]
    calc
      Sy / Sx = (Sy / Sx) * 1 := (mul_one _).symm
      _ = (Sy / Sx) * (c * c⁻¹) := by rw [mul_inv_cancel₀ hcne]
      _ = ((Sy / Sx) * c) * c⁻¹ := by rw [mul_assoc]
      _ = 1 * c⁻¹ := by rw [hmul]
      _ = c⁻¹ := by rw [one_mul]

lemma div_le_inv_of_mul_le {Sx Sy c : ℝ} (hSx : 0 < Sx) (hc : 0 < c)
    (h : c * Sy ≤ Sx) : Sy / Sx ≤ c⁻¹ := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hSy_le : Sy ≤ c⁻¹ * Sx := by
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos.mpr hc))
    have hleft : c⁻¹ * (c * Sy) = Sy := by
      rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    rwa [hleft] at hmul
  rw [div_le_iff₀ hSx]
  exact hSy_le

lemma div_div_same_num {k Sx Sy : ℝ} (hk : k ≠ 0) :
    (k / Sx) / (k / Sy) = Sy / Sx := by
  calc
    (k / Sx) / (k / Sy) = (k / Sx) * (k / Sy)⁻¹ := by rw [div_eq_mul_inv]
    _ = (k / Sx) * (Sy / k) := by rw [inv_div]
    _ = (k * (Sy / k)) / Sx := by rw [div_mul_eq_mul_div]
    _ = Sy / Sx := by rw [mul_div_cancel₀ Sy hk]

lemma ratio_all_eq_iff {n : ℕ} (hn : 0 < n) {x y s : Fin n → ℝ} {c : ℝ}
    (hx : ∀ i, 0 < x i) (hy0 : ∀ i, 0 < y i) (hy : ∀ i, y i = 1 - x i)
    (hs : ∀ i, s i = y i / x i) (hc : c = kfG s) :
    (∀ i : Fin n, s i = c) ↔ ∀ i j : Fin n, x i = x j := by
  constructor
  · intro hsc i j
    have hsij : s i = s j := by rw [hsc i, hsc j]
    have hx_i : 0 < x i := hx i
    have hx_j : 0 < x j := hx j
    have hcross : (1 - x i) * x j = (1 - x j) * x i := by
      have h := congrArg (fun z => z * (x i * x j)) hsij
      have hsi : s i = (1 - x i) / x i := by rw [hs i, hy i]
      have hsj : s j = (1 - x j) / x j := by rw [hs j, hy j]
      rw [hsi, hsj] at h
      calc
        (1 - x i) * x j = (((1 - x i) / x i) * x i) * x j := by
          rw [div_mul_cancel₀ (1 - x i) (ne_of_gt hx_i)]
        _ = ((1 - x i) / x i) * (x i * x j) := by ring
        _ = ((1 - x j) / x j) * (x i * x j) := h
        _ = (((1 - x j) / x j) * x j) * x i := by ring
        _ = (1 - x j) * x i := by
          rw [div_mul_cancel₀ (1 - x j) (ne_of_gt hx_j)]
    nlinarith [hcross]
  · intro hconst i
    let i0 : Fin n := ⟨0, hn⟩
    have hs_const : ∀ k : Fin n, s k = s i0 := fun k => by
      rw [hs k, hs i0, hy k, hy i0, hconst k i0]
    have hs_fun : s = fun _ : Fin n => s i0 := funext hs_const
    have hc_eq : c = s i0 := by
      rw [hc, hs_fun]
      exact kfG_const hn (s i0) (by
        have hpos : 0 < s i0 := by
          rw [hs i0]
          exact div_pos (hy0 i0) (hx i0)
        exact le_of_lt hpos)
    rw [hs_const i, hc_eq]

end KyFan
