import Solution.Analytic.Redheffer

open scoped Topology BigOperators

namespace Analytic

noncomputable def bsQ (x : ℝ) : ℝ :=
  (Real.pi ^ 2 - 4 * x ^ 2) * Real.tan x / x

noncomputable def bsQ' (x : ℝ) : ℝ :=
  (2 * x * (Real.pi ^ 2 - (2 * x) ^ 2) -
      (Real.pi ^ 2 + (2 * x) ^ 2) * Real.sin (2 * x)) /
    (2 * x ^ 2 * Real.cos x ^ 2)

lemma tan_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := by
  have hc : Real.cos x ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  have h := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hc
  have hfun : Real.tan = Real.sin / Real.cos := by
    funext y
    rw [Real.tan_eq_sin_div_cos]
    simp [Pi.div_apply]
  rw [hfun]
  convert h using 1
  field_simp [hc]
  nlinarith [Real.sin_sq_add_cos_sq x]

lemma bsQ_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt bsQ (bsQ' x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hc : Real.cos x ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h4sq : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (4 * (2 * x)) x := hsq.const_mul 4
  have hA : HasDerivAt (fun t : ℝ => Real.pi ^ 2 - 4 * t ^ 2) (-8 * x) x := by
    have h := (hasDerivAt_const x (Real.pi ^ 2)).sub h4sq
    have hd : (0 : ℝ) - 4 * (2 * x) = -8 * x := by ring
    rw [hd] at h
    have hfun : (fun t : ℝ => Real.pi ^ 2 - 4 * t ^ 2) =
        (fun _ : ℝ => Real.pi ^ 2) - (fun t : ℝ => 4 * t ^ 2) := by
      funext t
      simp [Pi.sub_apply]
    rw [hfun]
    exact h
  have htan := tan_hasDerivAt hx
  have hN := hA.mul htan
  have hq0 := hN.div (hasDerivAt_id x) hx0
  have hq' : HasDerivAt (fun t : ℝ => ((Real.pi ^ 2 - 4 * t ^ 2) * Real.tan t) / t)
      ((((-8 * x) * Real.tan x + (Real.pi ^ 2 - 4 * x ^ 2) * (1 / Real.cos x ^ 2)) * x -
        ((Real.pi ^ 2 - 4 * x ^ 2) * Real.tan x) * 1) / x ^ 2) x := by
    have hfun : (fun t : ℝ => ((Real.pi ^ 2 - 4 * t ^ 2) * Real.tan t) / t) =
        ((fun t : ℝ => Real.pi ^ 2 - 4 * t ^ 2) * Real.tan) / id := by
      funext t
      simp [Pi.mul_apply, Pi.div_apply]
    rw [hfun]
    exact hq0
  have hderiv_eq :
      ((((-8 * x) * Real.tan x + (Real.pi ^ 2 - 4 * x ^ 2) * (1 / Real.cos x ^ 2)) * x -
        ((Real.pi ^ 2 - 4 * x ^ 2) * Real.tan x) * 1) / x ^ 2) = bsQ' x := by
    dsimp [bsQ']
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
    field_simp [hc, hx0] <;> ring
  rw [hderiv_eq] at hq'
  have hfun : bsQ = fun t : ℝ => ((Real.pi ^ 2 - 4 * t ^ 2) * Real.tan t) / t := by
    funext t
    simp [bsQ]
  rw [hfun]
  exact hq'

lemma bsQ_anti : StrictAntiOn bsQ (Set.Ioo 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hcont : ContinuousOn bsQ (Set.Icc x y) := by
    intro t ht
    have ht0 : t ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
    exact (bsQ_hasDerivAt ht0).continuousAt.continuousWithinAt
  have hneg : ∀ t ∈ Set.Ioo x y, bsQ' t < 0 := by
    intro t ht
    have ht0 : t ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨lt_trans hx.1 ht.1, lt_trans ht.2 hy.2⟩
    have h2t : 2 * t ∈ Set.Ioo 0 Real.pi := by
      constructor <;> linarith [ht0.1, ht0.2]
    have hred := redheffer_lt h2t
    have hnum : 2 * t * (Real.pi ^ 2 - (2 * t) ^ 2) <
        (Real.pi ^ 2 + (2 * t) ^ 2) * Real.sin (2 * t) := by
      have hpos1 : 0 < Real.pi ^ 2 + (2 * t) ^ 2 := by positivity
      have hpos2 : 0 < 2 * t := by linarith [ht0.1]
      have h := hred
      rw [div_lt_div_iff_pos hpos1 hpos2] at h
      rw [mul_comm (Real.pi ^ 2 - (2 * t) ^ 2) (2 * t),
        mul_comm (Real.sin (2 * t)) (Real.pi ^ 2 + (2 * t) ^ 2)] at h
      exact h
    have hden : 0 < 2 * t ^ 2 * Real.cos t ^ 2 := by
      have hcpos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht0.1, Real.pi_pos], ht0.2⟩
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero (ne_of_gt ht0.1)
      have hc2 : 0 < Real.cos t ^ 2 := sq_pos_of_ne_zero (ne_of_gt hcpos)
      exact mul_pos (mul_pos (by norm_num) ht2) hc2
    dsimp [bsQ']
    exact div_neg_of_neg_of_pos (by linarith [hnum]) hden
  have hanti : StrictAntiOn bsQ (Set.Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y) hcont
    intro t ht
    rw [interior_Icc] at ht
    rw [(bsQ_hasDerivAt ⟨lt_trans hx.1 ht.1, lt_trans ht.2 hy.2⟩).deriv]
    exact hneg t ht
  exact hanti ⟨le_rfl, le_of_lt hxy⟩ ⟨le_of_lt hxy, le_rfl⟩ hxy

end Analytic
