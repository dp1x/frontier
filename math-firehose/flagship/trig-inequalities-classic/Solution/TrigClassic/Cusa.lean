import Solution.TrigClassic.Helpers

open scoped BigOperators

namespace TrigClassic

noncomputable def cusaG2 (x : ℝ) : ℝ :=
  Real.sin x - x * Real.cos x

noncomputable def cusaG1 (x : ℝ) : ℝ :=
  2 - 2 * Real.cos x - x * Real.sin x

noncomputable def cusaG0 (x : ℝ) : ℝ :=
  (2 + Real.cos x) * x - 3 * Real.sin x

lemma cusaG2_hasDerivAt (x : ℝ) : HasDerivAt cusaG2 (x * Real.sin x) x := by
  have hsin : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos x) x := Real.hasDerivAt_sin x
  have hxcos : HasDerivAt (fun t : ℝ => t * Real.cos t)
      (1 * Real.cos x + x * (-Real.sin x)) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
  have hsub := hsin.sub hxcos
  have hd : Real.cos x - (1 * Real.cos x + x * (-Real.sin x)) = x * Real.sin x := by ring
  rw [hd] at hsub
  have hfun : cusaG2 = (fun t : ℝ => Real.sin t) - (fun t : ℝ => t * Real.cos t) := by
    funext t
    simp [cusaG2]
  rw [hfun]
  exact hsub

lemma cusaG1_hasDerivAt (x : ℝ) : HasDerivAt cusaG1 (cusaG2 x) x := by
  have hconst : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x := hasDerivAt_const x 2
  have hcos2 : HasDerivAt (fun t : ℝ => 2 * Real.cos t) (2 * (-Real.sin x)) x :=
    (Real.hasDerivAt_cos x).const_mul 2
  have hfirst := hconst.sub hcos2
  have hxsin : HasDerivAt (fun t : ℝ => t * Real.sin t)
      (1 * Real.sin x + x * Real.cos x) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_sin x)
  have hsub := hfirst.sub hxsin
  have hd : (0 - 2 * (-Real.sin x)) - (1 * Real.sin x + x * Real.cos x) = cusaG2 x := by
    dsimp [cusaG2]
    ring
  rw [hd] at hsub
  have hfun : cusaG1 = ((fun _ : ℝ => (2 : ℝ)) - (fun t : ℝ => 2 * Real.cos t)) -
      (fun t : ℝ => t * Real.sin t) := by
    funext t
    simp [cusaG1]
  rw [hfun]
  exact hsub

lemma cusaG0_hasDerivAt (x : ℝ) : HasDerivAt cusaG0 (cusaG1 x) x := by
  have h2cos : HasDerivAt (fun t : ℝ => 2 + Real.cos t) (0 + (-Real.sin x)) x :=
    (hasDerivAt_const x 2).add (Real.hasDerivAt_cos x)
  have hprod := h2cos.mul (hasDerivAt_id x)
  simp only [id_eq] at hprod
  have h3sin := (Real.hasDerivAt_sin x).const_mul 3
  have hsub := hprod.sub h3sin
  have hd : ((0 + -Real.sin x) * x + (2 + Real.cos x) * 1) - 3 * Real.cos x = cusaG1 x := by
    dsimp [cusaG1]
    ring
  rw [hd] at hsub
  have hfun : cusaG0 = ((fun t : ℝ => 2 + Real.cos t) * id) -
      (fun t : ℝ => 3 * Real.sin t) := by
    funext t
    simp [cusaG0]
  rw [hfun]
  exact hsub

lemma cusaG2_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < cusaG2 x := by
  have hcont : ContinuousOn cusaG2 (Set.Icc 0 (Real.pi / 2)) := by
    unfold cusaG2
    fun_prop
  have hd : ∀ t ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt cusaG2 (t * Real.sin t) t := fun t _ => cusaG2_hasDerivAt t
  have hpos : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), 0 < t * Real.sin t := by
    intro t ht
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    exact mul_pos ht.1 hsin
  have h0 : cusaG2 0 = 0 := by simp [cusaG2]
  exact pos_Ioo_of_hasDerivAt_pos Real.pi_div_two_pos hcont hd hpos h0 x hx

lemma cusaG1_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < cusaG1 x := by
  have hcont : ContinuousOn cusaG1 (Set.Icc 0 (Real.pi / 2)) := by
    unfold cusaG1
    fun_prop
  have hd : ∀ t ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt cusaG1 (cusaG2 t) t := fun t _ => cusaG1_hasDerivAt t
  have hpos : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), 0 < cusaG2 t :=
    fun t ht => cusaG2_pos ht
  have h0 : cusaG1 0 = 0 := by simp [cusaG1]
  exact pos_Ioo_of_hasDerivAt_pos Real.pi_div_two_pos hcont hd hpos h0 x hx

lemma cusaG0_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < cusaG0 x := by
  have hcont : ContinuousOn cusaG0 (Set.Icc 0 (Real.pi / 2)) := by
    unfold cusaG0
    fun_prop
  have hd : ∀ t ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt cusaG0 (cusaG1 t) t := fun t _ => cusaG0_hasDerivAt t
  have hpos : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), 0 < cusaG1 t :=
    fun t ht => cusaG1_pos ht
  have h0 : cusaG0 0 = 0 := by simp [cusaG0]
  exact pos_Ioo_of_hasDerivAt_pos Real.pi_div_two_pos hcont hd hpos h0 x hx

theorem cusa_huygens :
    ∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      Real.sin x / x < (2 + Real.cos x) / 3 := by
  intro x hx
  have hg0 : 0 < cusaG0 x := cusaG0_pos hx
  have hlin : 3 * Real.sin x < (2 + Real.cos x) * x := by
    dsimp [cusaG0] at hg0
    linarith
  rw [div_lt_iff₀ hx.1]
  have hrhs : ((2 + Real.cos x) / 3) * x = ((2 + Real.cos x) * x) / 3 := by ring
  rw [hrhs]
  linarith

end TrigClassic
