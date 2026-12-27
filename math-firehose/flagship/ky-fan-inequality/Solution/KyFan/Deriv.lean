import Solution.KyFan.Helpers

open scoped BigOperators

namespace KyFan

noncomputable def g1 (a t : ℝ) : ℝ :=
  Real.log (a / (1 - a)) + (1 / a + 1 / (1 - a)) * (t - a)
    - (Real.log t - Real.log (1 - t))

noncomputable def g2 (c u : ℝ) : ℝ :=
  c * (u - 1) + (1 - u⁻¹) - (c + 1) * Real.log u

lemma hasDerivAt_g1 {a t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun u => g1 a u)
      ((1 / a + 1 / (1 - a)) - (1 / t + 1 / (1 - t))) t := by
  have ht0ne : t ≠ 0 := ne_of_gt ht0
  have h1t0 : 0 < 1 - t := by linarith
  have h1tne : (1 - t : ℝ) ≠ 0 := ne_of_gt h1t0
  have hconst : HasDerivAt (fun _ : ℝ => Real.log (a / (1 - a))) 0 t :=
    hasDerivAt_const t (Real.log (a / (1 - a)))
  have hlin0 : HasDerivAt (fun u : ℝ => u - a) 1 t := by
    simpa using (hasDerivAt_id t).sub_const a
  have hlin : HasDerivAt (fun u : ℝ => (1 / a + 1 / (1 - a)) * (u - a))
      (1 / a + 1 / (1 - a)) t := by
    simpa using hlin0.const_mul (1 / a + 1 / (1 - a))
  have hfirst : HasDerivAt
      (fun u : ℝ => Real.log (a / (1 - a)) + (1 / a + 1 / (1 - a)) * (u - a))
      (0 + (1 / a + 1 / (1 - a))) t := hconst.add hlin
  have hlogt : HasDerivAt (fun u : ℝ => Real.log u) t⁻¹ t :=
    Real.hasDerivAt_log ht0ne
  have hinner : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hlog1minus : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - t)) t :=
    hinner.log h1tne
  have hlogsub : HasDerivAt (fun u : ℝ => Real.log u - Real.log (1 - u))
      (t⁻¹ - (-1) / (1 - t)) t := hlogt.sub hlog1minus
  have hsub0 : HasDerivAt (fun u => g1 a u)
      ((0 + (1 / a + 1 / (1 - a))) - (t⁻¹ - (-1) / (1 - t))) t := by
    unfold g1
    exact hfirst.sub hlogsub
  have hderiv_eq :
      (0 + (1 / a + 1 / (1 - a))) - (t⁻¹ - (-1) / (1 - t))
        = (1 / a + 1 / (1 - a)) - (1 / t + 1 / (1 - t)) := by
    rw [inv_eq_one_div, neg_div]
    ring
  rw [hderiv_eq] at hsub0
  exact hsub0

lemma hasDerivAt_g1_factor {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun u => g1 a u)
      ((t - a) * (1 - a - t) / (a * (1 - a) * t * (1 - t))) t := by
  have h := hasDerivAt_g1 (a := a) ht0 ht1
  have hderiv_eq :
      (1 / a + 1 / (1 - a)) - (1 / t + 1 / (1 - t))
        = (t - a) * (1 - a - t) / (a * (1 - a) * t * (1 - t)) := by
    have ha0ne : a ≠ 0 := ne_of_gt ha0
    have h1a : 1 - a ≠ 0 := by linarith
    have ht0ne : t ≠ 0 := ne_of_gt ht0
    have h1t : 1 - t ≠ 0 := by linarith
    field_simp [ha0ne, h1a, ht0ne, h1t]
    ring
  rw [hderiv_eq] at h
  exact h

lemma hasDerivAt_g2_factor {c u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x => g2 c x)
      ((u - 1) * (c * u - 1) / u ^ 2) u := by
  have hlin : HasDerivAt (fun x : ℝ => c * (x - 1)) c u := by
    simpa using ((hasDerivAt_id u).sub_const 1).const_mul c
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u :=
    hasDerivAt_inv (ne_of_gt hu)
  have h1 : HasDerivAt (fun x : ℝ => 1 - x⁻¹) ((u ^ 2)⁻¹) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).sub hinv
  have hlog : HasDerivAt (fun x : ℝ => (c + 1) * Real.log x)
      ((c + 1) * u⁻¹) u :=
    (Real.hasDerivAt_log (ne_of_gt hu)).const_mul (c + 1)
  have htot : HasDerivAt (fun x : ℝ => g2 c x)
      (c + (u ^ 2)⁻¹ - (c + 1) * u⁻¹) u := by
    unfold g2
    exact (hlin.add h1).sub hlog
  rw [show c + (u ^ 2)⁻¹ - (c + 1) * u⁻¹
      = (u - 1) * (c * u - 1) / u ^ 2 by
    field_simp [ne_of_gt hu]
    ring] at htot
  exact htot

lemma g1_self {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : g1 a a = 0 := by
  unfold g1
  have h1a : (1 - a : ℝ) ≠ 0 := by linarith
  rw [Real.log_div (ne_of_gt ha0) h1a]
  ring

lemma g2_self (c : ℝ) : g2 c 1 = 0 := by
  unfold g2
  simp

lemma strict_min_of_deriv_Ioc {l a r : ℝ} (hla : l < a) (har : a ≤ r) {g g' : ℝ → ℝ}
    (hdiff : ∀ t ∈ Set.Ioc l r, HasDerivAt g (g' t) t)
    (hneg : ∀ t ∈ Set.Ioo l a, g' t < 0)
    (hpos : ∀ t ∈ Set.Ioo a r, 0 < g' t) :
    ∀ t ∈ Set.Ioc l r, g a ≤ g t ∧ (g t = g a ↔ t = a) := by
  intro t ht
  obtain ⟨htl, htr⟩ := ht
  rcases lt_trichotomy t a with hlt | heq | hgt
  · have hcont : ContinuousOn g (Set.Icc t a) := by
      intro x hx
      have hxl : l < x := lt_of_lt_of_le htl hx.1
      exact (hdiff x ⟨hxl, le_trans hx.2 har⟩).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn g (Set.Icc t a) :=
      strictAntiOn_of_deriv_neg (convex_Icc t a) hcont fun x hx => by
        rw [interior_Icc] at hx
        have hxl : l < x := lt_trans htl hx.1
        rw [(hdiff x ⟨hxl, le_trans (le_of_lt hx.2) har⟩).deriv]
        exact hneg x ⟨hxl, hx.2⟩
    have hgt_lt : g a < g t := hanti (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt hlt⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt hlt, le_rfl⟩) hlt
    refine ⟨le_of_lt hgt_lt, ?_⟩
    constructor
    · intro heq_gt
      linarith
    · intro hta
      exact absurd hta (ne_of_lt hlt)
  · rw [heq]
    exact ⟨le_rfl, by simp⟩
  · have hcont : ContinuousOn g (Set.Icc a t) := by
      intro x hx
      have hxl : l < x := lt_of_lt_of_le hla hx.1
      exact (hdiff x ⟨hxl, le_trans hx.2 htr⟩).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn g (Set.Icc a t) :=
      strictMonoOn_of_deriv_pos (convex_Icc a t) hcont fun x hx => by
        rw [interior_Icc] at hx
        have hxr : x < r := lt_of_lt_of_le hx.2 htr
        rw [(hdiff x ⟨lt_trans hla hx.1, le_of_lt hxr⟩).deriv]
        exact hpos x ⟨hx.1, hxr⟩
    have hgt_lt : g a < g t := hmono (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt hgt⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt hgt, le_rfl⟩) hgt
    refine ⟨le_of_lt hgt_lt, ?_⟩
    constructor
    · intro heq_gt
      linarith
    · intro hta
      exact absurd hta (ne_of_gt hgt)

lemma strict_min_of_deriv_Ici {l a : ℝ} (hla : l ≤ a) {g g' : ℝ → ℝ}
    (hdiff : ∀ t ∈ Set.Ici l, HasDerivAt g (g' t) t)
    (hneg : ∀ t ∈ Set.Ioo l a, g' t < 0)
    (hpos : ∀ t ∈ Set.Ioi a, 0 < g' t) :
    ∀ t ∈ Set.Ici l, g a ≤ g t ∧ (g t = g a ↔ t = a) := by
  intro t ht
  rcases lt_trichotomy t a with hlt | heq | hgt
  · have hcont : ContinuousOn g (Set.Icc t a) := by
      intro x hx
      exact (hdiff x (le_trans ht hx.1)).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn g (Set.Icc t a) :=
      strictAntiOn_of_deriv_neg (convex_Icc t a) hcont fun x hx => by
        rw [interior_Icc] at hx
        have hxl : l < x := lt_of_le_of_lt ht hx.1
        rw [(hdiff x (le_of_lt hxl)).deriv]
        exact hneg x ⟨hxl, hx.2⟩
    have hgt_lt : g a < g t := hanti (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt hlt⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt hlt, le_rfl⟩) hlt
    refine ⟨le_of_lt hgt_lt, ?_⟩
    constructor
    · intro heq_gt
      linarith
    · intro hta
      exact absurd hta (ne_of_lt hlt)
  · rw [heq]
    exact ⟨le_rfl, by simp⟩
  · have hcont : ContinuousOn g (Set.Icc a t) := by
      intro x hx
      have hlx : l ≤ x := le_trans hla hx.1
      exact (hdiff x hlx).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn g (Set.Icc a t) :=
      strictMonoOn_of_deriv_pos (convex_Icc a t) hcont fun x hx => by
        rw [interior_Icc] at hx
        rw [(hdiff x (le_trans hla (le_of_lt hx.1))).deriv]
        exact hpos x hx.1
    have hgt_lt : g a < g t := hmono (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt hgt⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt hgt, le_rfl⟩) hgt
    refine ⟨le_of_lt hgt_lt, ?_⟩
    constructor
    · intro heq_gt
      linarith
    · intro hta
      exact absurd hta (ne_of_gt hgt)

end KyFan
