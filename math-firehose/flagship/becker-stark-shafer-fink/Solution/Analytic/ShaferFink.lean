import Solution.Analytic.Cusa

open scoped BigOperators

namespace Analytic

noncomputable def sfU (t : ℝ) : ℝ := Real.pi * Real.sin t - t * (2 + Real.cos t)
noncomputable def sfU' (t : ℝ) : ℝ := (Real.pi - 1) * Real.cos t + t * Real.sin t - 2
noncomputable def sfU'' (t : ℝ) : ℝ := (2 - Real.pi) * Real.sin t + t * Real.cos t
noncomputable def sfV (t : ℝ) : ℝ := (2 - Real.pi) * Real.tan t + t

lemma sfU_hasDerivAt (t : ℝ) : HasDerivAt sfU (sfU' t) t := by
  have h1 : HasDerivAt (fun x : ℝ => Real.pi * Real.sin x)
      (Real.pi * Real.cos t) t := (Real.hasDerivAt_sin t).const_mul Real.pi
  have h2 : HasDerivAt (fun x : ℝ => 2 + Real.cos x) (0 + (-Real.sin t)) t :=
    (hasDerivAt_const t (2 : ℝ)).add (Real.hasDerivAt_cos t)
  have h3 := (hasDerivAt_id t).mul h2
  simp only [id_eq] at h3
  have h4 := h1.sub h3
  have hfun : sfU = (fun x : ℝ => Real.pi * Real.sin x) -
      (id * (fun x : ℝ => 2 + Real.cos x)) := by
    funext x
    simp [sfU, Pi.sub_apply, Pi.mul_apply]
  rw [hfun]
  have hd : Real.pi * Real.cos t -
      (1 * (2 + Real.cos t) + t * (0 + (-Real.sin t))) = sfU' t := by
    dsimp [sfU']
    ring
  rw [hd] at h4
  exact h4

lemma sfU'_hasDerivAt (t : ℝ) : HasDerivAt sfU' (sfU'' t) t := by
  have h1 : HasDerivAt (fun x : ℝ => (Real.pi - 1) * Real.cos x)
      ((Real.pi - 1) * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul (Real.pi - 1)
  have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_sin t)
  simp only [id_eq] at h2
  have h3 : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 t := hasDerivAt_const t (2 : ℝ)
  have h4 := (h1.add h2).sub h3
  have hfun : sfU' = ((fun x : ℝ => (Real.pi - 1) * Real.cos x) +
      (id * Real.sin)) - (fun _ : ℝ => (2 : ℝ)) := by
    funext x
    simp [sfU', Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [hfun]
  have hd : (Real.pi - 1) * (-Real.sin t) +
      (1 * Real.sin t + t * Real.cos t) - 0 = sfU'' t := by
    dsimp [sfU'']
    ring
  rw [hd] at h4
  exact h4

lemma sfV_hasDerivAt {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt sfV ((2 - Real.pi) * (1 / Real.cos t ^ 2) + 1) t := by
  have hc : Real.cos t ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
  have htan : HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := by
    have h := (Real.hasDerivAt_sin t).div (Real.hasDerivAt_cos t) hc
    have hfun : Real.tan = Real.sin / Real.cos := by
      funext x
      rw [Real.tan_eq_sin_div_cos]
      simp [Pi.div_apply]
    rw [hfun]
    convert h using 1
    field_simp [hc]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h1 : HasDerivAt (fun x : ℝ => (2 - Real.pi) * Real.tan x)
      ((2 - Real.pi) * (1 / Real.cos t ^ 2)) t := htan.const_mul (2 - Real.pi)
  have h2 := hasDerivAt_id t
  have hsum := h1.add h2
  have hfun : sfV = (fun x : ℝ => (2 - Real.pi) * Real.tan x) + id := by
    funext x
    simp [sfV, Pi.add_apply]
  rw [hfun]
  exact hsum

lemma sfV_neg {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) : sfV t < 0 := by
  have hderiv_neg : ∀ x ∈ Set.Ioo 0 t,
      (2 - Real.pi) * (1 / Real.cos x ^ 2) + 1 < 0 := by
    intro x hx
    have hxlt : x < Real.pi / 2 := lt_trans hx.2 ht.2
    have hcpos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hxlt⟩
    have hc2pos : 0 < Real.cos x ^ 2 := sq_pos_of_ne_zero (ne_of_gt hcpos)
    have hc2le : Real.cos x ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]
    have hnum : (2 - Real.pi) + Real.cos x ^ 2 < 0 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have heq : (2 - Real.pi) * (1 / Real.cos x ^ 2) + 1 =
        ((2 - Real.pi) + Real.cos x ^ 2) / Real.cos x ^ 2 := by
      field_simp [ne_of_gt hc2pos]
    rw [heq]
    exact div_neg_of_neg_of_pos hnum hc2pos
  have htancont : ContinuousOn Real.tan (Set.Icc 0 t) :=
    Real.continuousOn_tan.mono (fun x hx => by
      have hxlt : x < Real.pi / 2 := lt_of_le_of_lt hx.2 ht.2
      exact ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_pos], hxlt⟩))
  have hcont : ContinuousOn sfV (Set.Icc 0 t) := by
    have h1 : ContinuousOn (fun x : ℝ => (2 - Real.pi) * Real.tan x) (Set.Icc 0 t) := by
      have hc : ContinuousOn (fun _ : ℝ => (2 - Real.pi)) (Set.Icc 0 t) := continuousOn_const
      have h := hc.mul htancont
      have hfun : (fun x : ℝ => (2 - Real.pi) * Real.tan x) =
          (fun _ : ℝ => (2 - Real.pi)) * Real.tan := by
        funext x
        simp [Pi.mul_apply]
      rw [hfun]
      exact h
    have hsum := h1.add continuousOn_id
    have hfun : sfV = (fun x : ℝ => (2 - Real.pi) * Real.tan x) + id := by
      funext x
      simp [sfV, Pi.add_apply]
    rw [hfun]
    exact hsum
  have hanti : StrictAntiOn sfV (Set.Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 t) hcont
    intro x hx
    rw [interior_Icc] at hx
    rw [(sfV_hasDerivAt ⟨hx.1, lt_trans hx.2 ht.2⟩).deriv]
    exact hderiv_neg x hx
  have h0 : sfV 0 = 0 := by simp [sfV]
  have hlt : sfV t < sfV 0 :=
    hanti ⟨le_rfl, le_of_lt ht.1⟩ ⟨le_of_lt ht.1, le_rfl⟩ ht.1
  linarith

lemma sfU''_neg {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) : sfU'' t < 0 := by
  have hcpos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hv := sfV_neg ht
  have heq : sfU'' t = Real.cos t * sfV t := by
    dsimp [sfU'', sfV]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [ne_of_gt hcpos]
  rw [heq]
  exact mul_neg_of_pos_of_neg hcpos hv

lemma sfU'_anti : StrictAntiOn sfU' (Set.Icc 0 (Real.pi / 2)) := by
  have hcont : ContinuousOn sfU' (Set.Icc 0 (Real.pi / 2)) := by
    unfold sfU'
    fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2)) hcont
  intro t ht
  rw [interior_Icc] at ht
  rw [(sfU'_hasDerivAt t).deriv]
  exact sfU''_neg ht

set_option maxHeartbeats 800000 in
lemma sfU_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < sfU t := by
  have h0 : sfU 0 = 0 := by simp [sfU]
  have hpi2 : sfU (Real.pi / 2) = 0 := by
    dsimp [sfU]
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  by_cases hnn : 0 ≤ sfU' t
  · have hmono : StrictMonoOn sfU (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · unfold sfU
        fun_prop
      · intro x hx
        rw [interior_Icc] at hx
        rw [(sfU_hasDerivAt x).deriv]
        have hlt : sfU' t < sfU' x :=
          sfU'_anti ⟨le_of_lt ht.1, le_of_lt ht.2⟩
            ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 ht.2)⟩ hx.2
        linarith
    have hlt : sfU 0 < sfU t :=
      hmono ⟨le_rfl, le_of_lt ht.1⟩ ⟨le_of_lt ht.1, le_rfl⟩ ht.1
    linarith
  · have hneg : sfU' t < 0 := lt_of_not_ge hnn
    have hanti : StrictAntiOn sfU (Set.Icc t (Real.pi / 2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc t (Real.pi / 2))
      · unfold sfU
        fun_prop
      · intro x hx
        rw [interior_Icc] at hx
        rw [(sfU_hasDerivAt x).deriv]
        have hlt : sfU' x < sfU' t :=
          sfU'_anti ⟨le_of_lt ht.1, le_of_lt ht.2⟩
            ⟨le_trans (le_of_lt ht.1) (le_of_lt hx.1), le_of_lt hx.2⟩ hx.1
        linarith
    have hlt2 : sfU (Real.pi / 2) < sfU t :=
      hanti ⟨le_rfl, le_of_lt ht.2⟩ ⟨le_of_lt ht.2, le_rfl⟩ ht.2
    linarith

theorem shafer_fink {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    3 * x / (2 + Real.sqrt (1 - x ^ 2)) < Real.arcsin x ∧
    Real.arcsin x < Real.pi * x / (2 + Real.sqrt (1 - x ^ 2)) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have ht0 : 0 < Real.arcsin x := Real.arcsin_pos.mpr hx0
  have ht1 : Real.arcsin x < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hx1
  have ht : Real.arcsin x ∈ Set.Ioo 0 (Real.pi / 2) := ⟨ht0, ht1⟩
  have hsin : Real.sin (Real.arcsin x) = x :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hcos : Real.cos (Real.arcsin x) = Real.sqrt (1 - x ^ 2) := Real.cos_arcsin x
  have hden : 0 < 2 + Real.sqrt (1 - x ^ 2) := by positivity
  constructor
  · have hc := cusaG0_pos ht
    dsimp [cusaG0] at hc
    rw [hsin, hcos] at hc
    rw [div_lt_iff₀ hden]
    rw [mul_comm (Real.arcsin x) (2 + Real.sqrt (1 - x ^ 2))]
    linarith
  · have hu := sfU_pos ht
    dsimp [sfU] at hu
    rw [hsin, hcos] at hu
    rw [lt_div_iff₀ hden]
    linarith

end Analytic
