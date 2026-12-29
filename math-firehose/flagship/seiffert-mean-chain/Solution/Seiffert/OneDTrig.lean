import Solution.Seiffert.OneDLog

open scoped BigOperators

namespace Seiffert

noncomputable def f3 (x : ℝ) : ℝ := Real.arcsin x - x

lemma f3_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt f3 (1 / Real.sqrt (1 - x ^ 2) - 1) x := by
  have h1 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x :=
    Real.hasDerivAt_arcsin (by linarith [hx.1] : x ≠ -1) (by linarith [hx.2] : x ≠ 1)
  have h2 : HasDerivAt (fun t : ℝ => t) 1 x := by
    simpa using hasDerivAt_id x
  have h3 := h1.sub h2
  have hfun : f3 = Real.arcsin - (fun t : ℝ => t) := by
    funext t
    simp [f3, Pi.sub_apply]
  rw [hfun]
  exact h3

lemma f3_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < f3 x := by
  have hcont : ContinuousOn f3 (Set.Icc 0 x) := by
    have h : Continuous (Real.arcsin - (fun t : ℝ => t)) :=
      Real.continuous_arcsin.sub continuous_id
    have hfun : f3 = Real.arcsin - (fun t : ℝ => t) := by
      funext t
      simp [f3, Pi.sub_apply]
    rw [hfun]
    exact h.continuousOn
  have hmono : StrictMonoOn f3 (Set.Icc 0 x) := by
    apply strictMonoOn_of_hasDerivAt_pos hcont
    · intro t ht
      exact f3_hasDerivAt ⟨ht.1, lt_trans ht.2 hx.2⟩
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 1 := ⟨ht.1, lt_trans ht.2 hx.2⟩
      have hd : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hs0 : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hd
      have hs1 : Real.sqrt (1 - t ^ 2) < 1 := by
        have h := Real.sqrt_lt_sqrt hd.le
          (show 1 - t ^ 2 < 1 by nlinarith [sq_pos_of_ne_zero (ne_of_gt ht'.1)])
        simpa using h
      have hgt : (1 : ℝ) < 1 / Real.sqrt (1 - t ^ 2) := by
        rw [lt_div_iff₀ hs0]
        linarith
      linarith
  have hlt : f3 0 < f3 x := hmono ⟨le_rfl, le_of_lt hx.1⟩ ⟨le_of_lt hx.1, le_rfl⟩ hx.1
  have h0 : f3 0 = 0 := by simp [f3]
  linarith

noncomputable def f5 (x : ℝ) : ℝ := Real.arctan x - x / Real.sqrt (1 + x ^ 2)

noncomputable def f5' (x : ℝ) : ℝ :=
  1 / (1 + x ^ 2) - 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))

lemma f5_hasDerivAt (x : ℝ) : HasDerivAt f5 (f5' x) x := by
  have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hsq_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hden)
  have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h := (hasDerivAt_const x (1 : ℝ)).add hpow
    have hd : (0 : ℝ) + 2 * x = 2 * x := by ring
    rw [hd] at h
    have hfun : (fun t : ℝ => 1 + t ^ 2) =
        ((fun _ : ℝ => (1 : ℝ)) + (fun t : ℝ => t ^ 2)) := by
      funext t
      simp [Pi.add_apply]
    rw [hfun]
    exact h
  have hg : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
      (x / Real.sqrt (1 + x ^ 2)) x := by
    have h := hinner.sqrt (ne_of_gt hden)
    have hd : (2 * x) / (2 * Real.sqrt (1 + x ^ 2)) = x / Real.sqrt (1 + x ^ 2) := by
      field_simp [hsq_ne]
      ring
    rw [hd] at h
    exact h
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := by
    simpa using hasDerivAt_id x
  have hdiv := hid.div hg hsq_ne
  have harctan : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
  have hsub := harctan.sub hdiv
  have hd_ne : (1 + x ^ 2) ≠ 0 := ne_of_gt hden
  have hs2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hden.le
  have hd_eq : 1 / (1 + x ^ 2) -
      (1 * Real.sqrt (1 + x ^ 2) - x * (x / Real.sqrt (1 + x ^ 2))) /
        Real.sqrt (1 + x ^ 2) ^ 2 = f5' x := by
    unfold f5'
    field_simp [hd_ne, hsq_ne]
    rw [← hs2]
    ring
  rw [hd_eq] at hsub
  have hfun : f5 = Real.arctan -
      ((fun t : ℝ => t) / (fun t : ℝ => Real.sqrt (1 + t ^ 2))) := by
    funext t
    simp [f5, Pi.sub_apply, Pi.div_apply]
  rw [hfun]
  exact hsub

lemma f5_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < f5 x := by
  have hcont : ContinuousOn f5 (Set.Icc 0 x) := by
    have harctan : ContinuousOn Real.arctan (Set.Icc 0 x) := Real.continuous_arctan.continuousOn
    have hsqcont : ContinuousOn (fun t : ℝ => Real.sqrt (1 + t ^ 2)) (Set.Icc 0 x) :=
      ((show Continuous (fun t : ℝ => 1 + t ^ 2) by fun_prop).continuousOn).sqrt
    have hidc : ContinuousOn (fun t : ℝ => t) (Set.Icc 0 x) := continuous_id.continuousOn
    have hdiv : ContinuousOn
        ((fun t : ℝ => t) / (fun t : ℝ => Real.sqrt (1 + t ^ 2))) (Set.Icc 0 x) :=
      hidc.div hsqcont (fun t _ => by
        have hpos : 0 < 1 + t ^ 2 := by positivity
        exact ne_of_gt (Real.sqrt_pos.mpr hpos))
    have hsub := harctan.sub hdiv
    have hfun : f5 = Real.arctan -
        ((fun t : ℝ => t) / (fun t : ℝ => Real.sqrt (1 + t ^ 2))) := by
      funext t
      simp [f5, Pi.sub_apply, Pi.div_apply]
    rw [hfun]
    exact hsub
  have hmono : StrictMonoOn f5 (Set.Icc 0 x) := by
    apply strictMonoOn_of_hasDerivAt_pos hcont
    · intro t ht
      exact f5_hasDerivAt t
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 1 := ⟨ht.1, lt_trans ht.2 hx.2⟩
      have hd : 0 < 1 + t ^ 2 := by positivity
      have hs0 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hd
      have hs1 : 1 < Real.sqrt (1 + t ^ 2) := by
        have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero (ne_of_gt ht'.1)
        have h1 : (1 : ℝ) < 1 + t ^ 2 := by linarith
        have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h1
        simpa using h
      unfold f5'
      have hden : 0 < (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := mul_pos hd hs0
      have hlt : 1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) < 1 / (1 + t ^ 2) := by
        rw [div_lt_div_iff_pos hden hd]
        have hmul := mul_pos hd (show (0 : ℝ) < Real.sqrt (1 + t ^ 2) - 1 by linarith)
        have heq : (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) - (1 + t ^ 2) =
            (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2) - 1) := by ring
        nlinarith [hmul, heq]
      linarith
  have hlt : f5 0 < f5 x := hmono ⟨le_rfl, le_of_lt hx.1⟩ ⟨le_of_lt hx.1, le_rfl⟩ hx.1
  have h0 : f5 0 = 0 := by simp [f5]
  linarith

end Seiffert
