import Solution.Seiffert.Helpers

open scoped BigOperators

namespace Seiffert

noncomputable def ldiff (x : ℝ) : ℝ := Real.log (1 + x) - Real.log (1 - x)

lemma hasDerivAt_one_add (x : ℝ) : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
  have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
  have hd : (0 : ℝ) + 1 = 1 := by norm_num
  rw [hd] at h
  have hfun : (fun t : ℝ => 1 + t) = ((fun _ : ℝ => (1 : ℝ)) + id) := by
    funext t
    simp
  rw [hfun]
  exact h

lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hd : (0 : ℝ) - 1 = -1 := by norm_num
  rw [hd] at h
  have hfun : (fun t : ℝ => 1 - t) = ((fun _ : ℝ => (1 : ℝ)) - id) := by
    funext t
    simp
  rw [hfun]
  exact h

lemma ldiff_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt ldiff (2 / (1 - x ^ 2)) x := by
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    have h := (hasDerivAt_one_add x).log (by linarith [hx.1] : (1 + x) ≠ 0)
    simpa using h
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
    have h := (hasDerivAt_one_sub x).log (by linarith [hx.2] : (1 - x) ≠ 0)
    simpa using h
  have hsub := hlog1.sub hlog2
  have h1x : (1 + x) ≠ 0 := by linarith [hx.1]
  have h1mx : (1 - x) ≠ 0 := by linarith [hx.2]
  have hd2 : (1 - x ^ 2) ≠ 0 := by nlinarith [hx.1, hx.2]
  have hderiv : 1 / (1 + x) - (-1 / (1 - x)) = 2 / (1 - x ^ 2) := by
    field_simp [h1x, h1mx, hd2]
    ring
  rw [hderiv] at hsub
  have hfun : ldiff = (fun t : ℝ => Real.log (1 + t)) -
      (fun t : ℝ => Real.log (1 - t)) := by
    funext t
    simp [ldiff, Pi.sub_apply]
  rw [hfun]
  exact hsub

lemma sqrt_one_sub_sq_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-x) / Real.sqrt (1 - x ^ 2)) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    simpa using hpow.const_sub 1
  have hne : (1 - x ^ 2) ≠ 0 := by nlinarith [hx.1, hx.2]
  have hsqrt := hinner.sqrt hne
  have hs : Real.sqrt (1 - x ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
  have hderiv : (-(2 * x)) / (2 * Real.sqrt (1 - x ^ 2)) =
      (-x) / Real.sqrt (1 - x ^ 2) := by
    field_simp [hs]
    ring
  rw [hderiv] at hsqrt
  exact hsqrt

noncomputable def f1 (x : ℝ) : ℝ := 2 * x / Real.sqrt (1 - x ^ 2) - ldiff x

noncomputable def f1' (x : ℝ) : ℝ :=
  2 * (1 - Real.sqrt (1 - x ^ 2)) / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))

lemma f1_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt f1 (f1' x) x := by
  have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hd
  have hs_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt hs0
  have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hsqrt := sqrt_one_sub_sq_hasDerivAt hx
  have hquot := hnum.div hsqrt hs_ne
  have hlog := ldiff_hasDerivAt hx
  have h := hquot.sub hlog
  have hd_ne : (1 - x ^ 2) ≠ 0 := ne_of_gt hd
  have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hd.le
  have hd_eq : (2 * Real.sqrt (1 - x ^ 2) - 2 * x * ((-x) / Real.sqrt (1 - x ^ 2))) /
      Real.sqrt (1 - x ^ 2) ^ 2 - 2 / (1 - x ^ 2) = f1' x := by
    unfold f1'
    field_simp [hd_ne, hs_ne]
    rw [← hs2]
    ring
  rw [hd_eq] at h
  have hfun : f1 = ((fun t : ℝ => 2 * t) / (fun t : ℝ => Real.sqrt (1 - t ^ 2))) - ldiff := by
    funext t
    simp [f1, Pi.div_apply, Pi.sub_apply]
  rw [hfun]
  exact h

lemma f1'_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < f1' x := by
  have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hd
  have hs1 : Real.sqrt (1 - x ^ 2) < 1 := by
    have h := Real.sqrt_lt_sqrt hd.le
      (show 1 - x ^ 2 < 1 by nlinarith [sq_pos_of_ne_zero (ne_of_gt hx.1)])
    simpa using h
  unfold f1'
  exact div_pos (by linarith) (mul_pos hd hs0)

lemma f1_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < f1 x := by
  have hcont1 : ContinuousOn (fun t : ℝ => 1 + t) (Set.Icc 0 x) :=
    (show Continuous (fun t : ℝ => 1 + t) by fun_prop).continuousOn
  have hcont2 : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc 0 x) :=
    (show Continuous (fun t : ℝ => 1 - t) by fun_prop).continuousOn
  have hlog1 : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Icc 0 x) :=
    hcont1.log (fun t ht => by linarith [ht.1])
  have hlog2 : ContinuousOn (fun t : ℝ => Real.log (1 - t)) (Set.Icc 0 x) :=
    hcont2.log (fun t ht => by have := ht.2; linarith [hx.2])
  have hnumc : ContinuousOn (fun t : ℝ => 2 * t) (Set.Icc 0 x) :=
    (show Continuous (fun t : ℝ => 2 * t) by fun_prop).continuousOn
  have hdenc : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Set.Icc 0 x) :=
    (show Continuous (fun t : ℝ => 1 - t ^ 2) by fun_prop).continuousOn
  have hsqrtc : ContinuousOn (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Set.Icc 0 x) :=
    hdenc.sqrt
  have hquot : ContinuousOn (fun t : ℝ => 2 * t / Real.sqrt (1 - t ^ 2)) (Set.Icc 0 x) :=
    hnumc.div hsqrtc (fun t ht => by
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx.2
      have hsq : t ^ 2 < 1 := by nlinarith [ht.1, ht1]
      exact ne_of_gt (Real.sqrt_pos.mpr (by linarith)))
  have hcont : ContinuousOn f1 (Set.Icc 0 x) := by
    have hsubc := hquot.sub (hlog1.sub hlog2)
    have hfun : f1 = (fun t : ℝ => 2 * t / Real.sqrt (1 - t ^ 2)) -
        ((fun t : ℝ => Real.log (1 + t)) - (fun t : ℝ => Real.log (1 - t))) := by
      funext t
      simp [f1, ldiff, Pi.sub_apply]
    rw [hfun]
    exact hsubc
  have hmono : StrictMonoOn f1 (Set.Icc 0 x) := by
    apply strictMonoOn_of_hasDerivAt_pos hcont
    · intro t ht
      exact f1_hasDerivAt ⟨ht.1, lt_trans ht.2 hx.2⟩
    · intro t ht
      exact f1'_pos ⟨ht.1, lt_trans ht.2 hx.2⟩
  have hlt : f1 0 < f1 x := hmono ⟨le_rfl, le_of_lt hx.1⟩ ⟨le_of_lt hx.1, le_rfl⟩ hx.1
  have h0 : f1 0 = 0 := by simp [f1, ldiff]
  linarith

noncomputable def f2 (x : ℝ) : ℝ := ldiff x - 2 * Real.arcsin x

noncomputable def f2' (x : ℝ) : ℝ :=
  2 * (1 - Real.sqrt (1 - x ^ 2)) / (1 - x ^ 2)

lemma f2_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt f2 (f2' x) x := by
  have hlog := ldiff_hasDerivAt hx
  have harc : HasDerivAt (fun t : ℝ => 2 * Real.arcsin t)
      (2 * (1 / Real.sqrt (1 - x ^ 2))) x :=
    (Real.hasDerivAt_arcsin (by linarith [hx.1] : x ≠ -1)
      (by linarith [hx.2] : x ≠ 1)).const_mul 2
  have h := hlog.sub harc
  have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hd
  have hs_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt hs0
  have hd_ne : (1 - x ^ 2) ≠ 0 := ne_of_gt hd
  have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hd.le
  have hd_eq : 2 / (1 - x ^ 2) - 2 * (1 / Real.sqrt (1 - x ^ 2)) = f2' x := by
    unfold f2'
    field_simp [hd_ne, hs_ne]
    rw [← hs2]
    ring
  rw [hd_eq] at h
  have hfun : f2 = ldiff - (fun t : ℝ => 2 * Real.arcsin t) := by
    funext t
    simp [f2, Pi.sub_apply]
  rw [hfun]
  exact h

lemma f2'_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < f2' x := by
  have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs1 : Real.sqrt (1 - x ^ 2) < 1 := by
    have h := Real.sqrt_lt_sqrt hd.le
      (show 1 - x ^ 2 < 1 by nlinarith [sq_pos_of_ne_zero (ne_of_gt hx.1)])
    simpa using h
  unfold f2'
  exact div_pos (by linarith) hd

lemma f2_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < f2 x := by
  have hcont1 : ContinuousOn (fun t : ℝ => 1 + t) (Set.Icc 0 x) :=
    (show Continuous (fun t : ℝ => 1 + t) by fun_prop).continuousOn
  have hcont2 : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc 0 x) :=
    (show Continuous (fun t : ℝ => 1 - t) by fun_prop).continuousOn
  have hlog1 : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Icc 0 x) :=
    hcont1.log (fun t ht => by linarith [ht.1])
  have hlog2 : ContinuousOn (fun t : ℝ => Real.log (1 - t)) (Set.Icc 0 x) :=
    hcont2.log (fun t ht => by have := ht.2; linarith [hx.2])
  have harc : ContinuousOn (fun t : ℝ => 2 * Real.arcsin t) (Set.Icc 0 x) :=
    ((show Continuous (fun y : ℝ => 2 * y) by fun_prop).comp
      Real.continuous_arcsin).continuousOn
  have hcont : ContinuousOn f2 (Set.Icc 0 x) := by
    have hsubc := (hlog1.sub hlog2).sub harc
    have hfun : f2 = ((fun t : ℝ => Real.log (1 + t)) -
        (fun t : ℝ => Real.log (1 - t))) - (fun t : ℝ => 2 * Real.arcsin t) := by
      funext t
      simp [f2, ldiff, Pi.sub_apply]
    rw [hfun]
    exact hsubc
  have hmono : StrictMonoOn f2 (Set.Icc 0 x) := by
    apply strictMonoOn_of_hasDerivAt_pos hcont
    · intro t ht
      exact f2_hasDerivAt ⟨ht.1, lt_trans ht.2 hx.2⟩
    · intro t ht
      exact f2'_pos ⟨ht.1, lt_trans ht.2 hx.2⟩
  have hlt : f2 0 < f2 x := hmono ⟨le_rfl, le_of_lt hx.1⟩ ⟨le_of_lt hx.1, le_rfl⟩ hx.1
  have h0 : f2 0 = 0 := by simp [f2, ldiff]
  linarith

end Seiffert
