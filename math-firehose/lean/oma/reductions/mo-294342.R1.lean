import OMAStatements.S_mo_294342

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

namespace OMA.R_mo_294342_R1

open OMA.S_mo_294342
open scoped RealInnerProductSpace
open Set Filter Topology

/-- H1 (topological/analytic core, first-order problem): there is an odd C^2 function on the
sphere, L^2-orthogonal to the linear functions, whose only critical points on the unit sphere
are a nondegenerate maximum p and (hence, by oddness) a nondegenerate minimum -p. -/
def H1 : Prop :=
  ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ (∀ u : Space, f (-u) = -f u) ∧
    (∫ u : Metric.sphere (0 : Space) 1, f u • (u : Space) ∂(MeasureTheory.volume.toSphere)) = 0 ∧
    ∃ p : Space, ‖p‖ = 1 ∧ (∀ v : Space, ⟪v, p⟫ = 0 → fderiv ℝ f p v = 0) ∧
      (∀ v : Space, ‖v‖ = 1 → ⟪v, p⟫ = 0 →
        iteratedDeriv 2 (fun t : ℝ => f (Real.cos t • p + Real.sin t • v)) 0 < 0) ∧
      (∀ u : Space, ‖u‖ = 1 → (∀ v : Space, ⟪v, u⟫ = 0 → fderiv ℝ f u v = 0) → u = p ∨ u = -p)

/-- H2 (perturbation of the ball): for such an f, the bodies with support function 1 + ε f
(ε small) are constant width bodies whose centroid lies in the interior and which have at most
two (finitely many) equilibria with respect to the centroid. -/
def H2 : Prop :=
  ∀ f : Space → ℝ, (ContDiff ℝ 2 f ∧ (∀ u : Space, f (-u) = -f u) ∧
    (∫ u : Metric.sphere (0 : Space) 1, f u • (u : Space) ∂(MeasureTheory.volume.toSphere)) = 0 ∧
    ∃ p : Space, ‖p‖ = 1 ∧ (∀ v : Space, ⟪v, p⟫ = 0 → fderiv ℝ f p v = 0) ∧
      (∀ v : Space, ‖v‖ = 1 → ⟪v, p⟫ = 0 →
        iteratedDeriv 2 (fun t : ℝ => f (Real.cos t • p + Real.sin t • v)) 0 < 0) ∧
      (∀ u : Space, ‖u‖ = 1 → (∀ v : Space, ⟪v, u⟫ = 0 → fderiv ℝ f u v = 0) → u = p ∨ u = -p)) →
    ∃ (K : Set Space) (w : ℝ), IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < w ∧
      (∀ u : Space, ‖u‖ = 1 → width K u = w) ∧ centroid K ∈ interior K ∧
      (equilibria K (centroid K)).Finite ∧ (equilibria K (centroid K)).ncard ≤ 2

section core

variable {K : Set Space} {c : Space}

lemma pre_convex (hconv : Convex ℝ K) : Convex ℝ ((fun d => c + d) ⁻¹' K) :=
  hconv.translate_preimage_right c

lemma pre_nhds (hc : c ∈ interior K) : ((fun d => c + d) ⁻¹' K) ∈ 𝓝 (0 : Space) := by
  have h1 : K ∈ 𝓝 (c + 0) := by rw [add_zero]; exact mem_interior_iff_mem_nhds.mp hc
  exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds h1

lemma pre_frontier (d : Space) : c + d ∈ frontier K ↔ d ∈ frontier ((fun d => c + d) ⁻¹' K) := by
  have := (Homeomorph.addLeft c).preimage_frontier K
  rw [Set.ext_iff] at this
  exact this d

lemma pre_bounded (hK : IsCompact K) :
    Bornology.IsVonNBounded ℝ ((fun d => c + d) ⁻¹' K) := by
  rw [NormedSpace.isVonNBounded_iff]
  have : IsCompact ((Homeomorph.addLeft c) ⁻¹' K) := (Homeomorph.addLeft c).isCompact_preimage.mpr hK
  exact this.isBounded

/-- Basic gauge facts, packaged. -/
lemma gauge_facts (hK : IsCompact K) (hconv : Convex ℝ K) (hc : c ∈ interior K) :
    let g := gauge ((fun d => c + d) ⁻¹' K)
    Continuous g ∧ (∀ d, d ≠ 0 → 0 < g d) ∧ (∀ d, c + d ∈ K ↔ g d ≤ 1) ∧
      (∀ d, c + d ∈ frontier K ↔ g d = 1) ∧ (∀ d (t : ℝ), 0 ≤ t → g (t • d) = t * g d) := by
  intro g
  have hcv := pre_convex (c := c) hconv
  have hn := pre_nhds hc
  have hclosed : IsClosed ((fun d => c + d) ⁻¹' K) :=
    hK.isClosed.preimage (continuous_const.add continuous_id)
  refine ⟨continuous_gauge hcv hn, ?_, ?_, ?_, ?_⟩
  · intro d hd
    exact (gauge_pos (absorbent_nhds_zero hn) (pre_bounded hK)).mpr hd
  · intro d
    rw [gauge_le_one_iff_mem_closure hcv hn, hclosed.closure_eq]; rfl
  · intro d
    rw [gauge_eq_one_iff_mem_frontier hcv hn, pre_frontier]
  · intro d t ht
    simpa [smul_eq_mul] using gauge_smul_of_nonneg (s := (fun d => c + d) ⁻¹' K) ht d

/-- radial projection lands in the frontier. -/
lemma proj_mem (hK : IsCompact K) (hconv : Convex ℝ K) (hc : c ∈ interior K) (d : Space)
    (hd : d ≠ 0) :
    c + (gauge ((fun d => c + d) ⁻¹' K) d)⁻¹ • d ∈ frontier K := by
  obtain ⟨_, hpos, _, hfr, hsm⟩ := gauge_facts hK hconv hc
  rw [hfr, hsm _ _ (inv_nonneg.mpr (hpos d hd).le), inv_mul_cancel₀ (hpos d hd).ne']

lemma dist_proj (hK : IsCompact K) (hconv : Convex ℝ K) (hc : c ∈ interior K) (d : Space)
    (hd : d ≠ 0) :
    dist (c + (gauge ((fun d => c + d) ⁻¹' K) d)⁻¹ • d) c =
      ‖d‖ / gauge ((fun d => c + d) ⁻¹' K) d := by
  obtain ⟨_, hpos, _, _, _⟩ := gauge_facts hK hconv hc
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hpos d hd)), inv_mul_eq_div]

/-- A global maximum point of the radius on the frontier is an equilibrium. -/
lemma eq_of_max (hK : IsCompact K) (hconv : Convex ℝ K) (hc : c ∈ interior K) {x : Space}
    (hx : x ∈ frontier K) (hmax : ∀ y ∈ frontier K, dist y c ≤ dist x c) :
    x ∈ equilibria K c := by
  refine ⟨hx, fun y hy => ?_⟩
  obtain ⟨_, hpos, hmem, _, _⟩ := gauge_facts hK hconv hc
  have hyx : dist y c ≤ dist x c := by
    by_cases hyc : y = c
    · rw [hyc, dist_self]; exact dist_nonneg
    · have hd : y - c ≠ 0 := sub_ne_zero.mpr hyc
      have h1 := hmax _ (proj_mem hK hconv hc (y - c) hd)
      rw [dist_proj hK hconv hc _ hd] at h1
      have hg := (hmem (y - c)).mp (by rw [add_sub_cancel]; exact hy)
      have hp := hpos _ hd
      rw [div_le_iff₀ hp] at h1
      rw [dist_eq_norm]
      calc ‖y - c‖ ≤ dist x c * gauge ((fun d => c + d) ⁻¹' K) (y - c) := h1
        _ ≤ dist x c * 1 := by gcongr
        _ = dist x c := mul_one _
  rw [dist_eq_norm, dist_eq_norm] at hyx
  have hsq : ‖y - c‖ ^ 2 ≤ ‖x - c‖ ^ 2 := by gcongr
  have hexp : y - c = (x - c) + (y - x) := by abel
  rw [hexp, norm_add_sq_real] at hsq
  have : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  rw [real_inner_comm]
  nlinarith

/-- A global minimum point of the radius on the frontier is an equilibrium. -/
lemma eq_of_min (hK : IsCompact K) (hconv : Convex ℝ K) (hc : c ∈ interior K) {x : Space}
    (hx : x ∈ frontier K) (hmin : ∀ y ∈ frontier K, dist x c ≤ dist y c) :
    x ∈ equilibria K c := by
  refine ⟨hx, fun y hy => ?_⟩
  obtain ⟨_, hpos, hmem, _, _⟩ := gauge_facts hK hconv hc
  -- the open ball of radius dist x c is inside K
  have hball : ∀ z, dist z c < dist x c → z ∈ K := by
    intro z hz
    by_cases hzc : z = c
    · rw [hzc]; exact interior_subset hc
    · have hd : z - c ≠ 0 := sub_ne_zero.mpr hzc
      have hz' : z = c + (z - c) := by abel
      rw [hz', hmem]
      by_contra hgt
      push Not at hgt
      have h1 := hmin _ (proj_mem hK hconv hc (z - c) hd)
      rw [dist_proj hK hconv hc _ hd] at h1
      have hp := hpos _ hd
      rw [le_div_iff₀ hp] at h1
      rw [dist_eq_norm] at hz
      have hx0 : 0 ≤ dist x c := dist_nonneg
      nlinarith
  have hballi : ∀ z, dist z c < dist x c → z ∈ interior K := by
    intro z hz
    have : Metric.ball c (dist x c) ⊆ K := fun w hw => hball w hw
    exact interior_mono this (by rw [Metric.isOpen_ball.interior_eq]; exact hz)
  by_contra hpos'
  push Not at hpos'
  set β := ⟪y - x, x - c⟫ with hβ
  have hxy : y - x ≠ 0 := by
    intro h; rw [hβ, h, inner_zero_left] at hpos'; exact lt_irrefl _ hpos'
  have hn : 0 < ‖y - x‖ ^ 2 := by positivity
  set s := β / ‖y - x‖ ^ 2 with hs
  have hs0 : 0 < s := div_pos hpos' hn
  set w := x + s • (x - y) with hw
  have hwin : w ∈ interior K := by
    apply hballi
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖w - c‖ ^ 2 < ‖x - c‖ ^ 2 := by
      have : w - c = (x - c) - s • (y - x) := by rw [hw]; rw [smul_sub, smul_sub]; abel
      rw [this, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, real_inner_comm]
      have : s ^ 2 * ‖y - x‖ ^ 2 = s * β := by
        rw [hs]; field_simp
      rw [← hβ]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  -- x is a strict convex combination of w (interior) and y
  have hcomb : (1 / (1 + s)) • w + (s / (1 + s)) • y = x := by
    rw [hw]
    have h1s : (1 + s) ≠ 0 := by positivity
    rw [smul_add, smul_smul, smul_sub, ← sub_eq_zero]
    have : (1 / (1 + s)) • x + ((1 / (1 + s) * s) • x - (1 / (1 + s) * s) • y) +
        (s / (1 + s)) • y - x = ((1 / (1 + s)) + (1 / (1 + s) * s) - 1) • x +
        ((s / (1 + s)) - (1 / (1 + s) * s)) • y := by
      simp only [sub_smul, add_smul, one_smul]; abel
    rw [this]
    have e1 : (1 / (1 + s)) + (1 / (1 + s) * s) - 1 = 0 := by field_simp; ring
    have e2 : (s / (1 + s)) - (1 / (1 + s) * s) = 0 := by field_simp; ring
    rw [e1, e2, zero_smul, zero_smul, add_zero]
  have hint : x ∈ interior K := by
    rw [← hcomb]
    exact hconv.combo_interior_self_mem_interior hwin hy (by positivity) (by positivity)
      (by field_simp)
  exact hx.2 hint

lemma exists_orth (d0 : Space) : ∃ e : Space, e ≠ 0 ∧ ⟪e, d0⟫ = 0 := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  by_cases hd : d0 = 0
  · refine ⟨EuclideanSpace.single 0 1, ?_, by rw [hd, inner_zero_right]⟩
    intro h
    have := congrArg (fun v : Space => v 0) h
    simp at this
  · have hfr := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hd
    have hne : (ℝ ∙ d0)ᗮ ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hfr; norm_num at hfr
    obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨e, he0, ?_⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at he
    rw [real_inner_comm]; exact he

/-- Near any frontier point there are infinitely many frontier points. -/
lemma frontier_inter_infinite (hK : IsCompact K) (hconv : Convex ℝ K) (hc : c ∈ interior K)
    {x : Space} (hx : x ∈ frontier K) {U : Set Space} (hU : U ∈ 𝓝 x) :
    (frontier K ∩ U).Infinite := by
  obtain ⟨hgc, hpos, _, hfr, _⟩ := gauge_facts hK hconv hc
  set g := gauge ((fun d => c + d) ⁻¹' K) with hg
  set d0 := x - c with hd0
  have hxc : x ≠ c := by
    intro h; rw [h] at hx; exact hx.2 hc
  have hd0ne : d0 ≠ 0 := sub_ne_zero.mpr hxc
  have hg1 : g d0 = 1 := (hfr d0).mp (by rw [hd0, add_sub_cancel]; exact hx)
  obtain ⟨e, he0, hed⟩ := exists_orth d0
  have hnd : ∀ t : ℝ, d0 + t • e ≠ 0 := by
    intro t h
    have := congrArg (fun v => ⟪v, d0⟫) h
    simp only [inner_add_left, real_inner_smul_left, hed, mul_zero, add_zero,
      inner_zero_left, real_inner_self_eq_norm_sq] at this
    have : ‖d0‖ = 0 := by nlinarith [norm_nonneg d0]
    exact hd0ne (norm_eq_zero.mp this)
  set φ : ℝ → Space := fun t => c + (g (d0 + t • e))⁻¹ • (d0 + t • e) with hφ
  have hφ0 : φ 0 = x := by
    show c + (g (d0 + (0:ℝ) • e))⁻¹ • (d0 + (0:ℝ) • e) = x
    rw [zero_smul, add_zero, hg1, inv_one, one_smul, hd0, add_sub_cancel]
  have hcont : ContinuousAt φ 0 := by
    have h1 : Continuous fun t : ℝ => d0 + t • e := continuous_const.add (continuous_id.smul continuous_const)
    have h2 : ContinuousAt (fun t : ℝ => (g (d0 + t • e))⁻¹) 0 := by
      apply ContinuousAt.inv₀ (hgc.comp h1).continuousAt
      simp [hg1]
    exact continuousAt_const.add (h2.smul h1.continuousAt)
  have hT : φ ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply hcont.preimage_mem_nhds; rw [hφ0]; exact hU
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hT
  have hsub : φ '' Ioo 0 η ⊆ frontier K ∩ U := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨proj_mem hK hconv hc _ (hnd t), ?_⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  have hinj : InjOn φ (Ioo 0 η) := by
    intro t _ t' _ htt
    simp only [hφ, add_right_inj] at htt
    set a := (g (d0 + t • e))⁻¹
    set b := (g (d0 + t' • e))⁻¹
    have hi := congrArg (fun v => ⟪v, d0⟫) htt
    simp only [real_inner_smul_left, inner_add_left, hed, mul_zero, add_zero] at hi
    have hdd : ⟪d0, d0⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; positivity
    have hab : a = b := mul_right_cancel₀ hdd hi
    have ha : a ≠ 0 := inv_ne_zero (hpos _ (hnd t)).ne'
    rw [hab] at htt
    have := smul_right_injective Space (hab ▸ ha) htt
    simp only [add_right_inj] at this
    have h3 : (t - t') • e = 0 := by rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · linarith
    · exact absurd h he0
  exact ((Ioo_infinite hη).image hinj).mono hsub

theorem core (hK : IsCompact K) (hconv : Convex ℝ K) (hc : c ∈ interior K)
    (hfin : (equilibria K c).Finite) (h2 : (equilibria K c).ncard ≤ 2) :
    (∃! x, x ∈ equilibria K c ∧ IsLocalMinOn (fun x => dist x c) (frontier K) x) ∧
    (∃! x, x ∈ equilibria K c ∧ IsLocalMaxOn (fun x => dist x c) (frontier K) x) := by
  have hfc : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hK.isClosed.closure_subset)
  obtain ⟨e, he0, -⟩ := exists_orth (0 : Space)
  have hfne : (frontier K).Nonempty := ⟨_, proj_mem hK hconv hc e he0⟩
  have hrc : ContinuousOn (fun x => dist x c) (frontier K) := (continuous_id.dist continuous_const).continuousOn
  obtain ⟨xm, hxm, hmin⟩ := hfc.exists_isMinOn hfne hrc
  obtain ⟨xM, hxM, hmax⟩ := hfc.exists_isMaxOn hfne hrc
  have hEm : xm ∈ equilibria K c := eq_of_min hK hconv hc hxm (fun y hy => hmin hy)
  have hEM : xM ∈ equilibria K c := eq_of_max hK hconv hc hxM (fun y hy => hmax hy)
  -- if a whole frontier neighbourhood consists of equilibria we get a contradiction
  have key : ∀ x ∈ frontier K, ∀ U ∈ 𝓝 x, ¬ (frontier K ∩ U ⊆ equilibria K c) := by
    intro x hx U hU hsub
    exact (frontier_inter_infinite hK hconv hc hx hU).mono hsub |>.elim hfin
  have hne : xm ≠ xM := by
    intro h
    apply key xm hxm univ univ_mem
    intro y ⟨hy, _⟩
    apply eq_of_max hK hconv hc hy
    intro z hz
    have h1 := hmax hz; have h2 := hmin hy; rw [← h] at h1
    simp only [mem_ofPred_eq] at h1 h2; linarith
  have hE : ∀ x ∈ equilibria K c, x = xm ∨ x = xM := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hsub : ({x, xm, xM} : Set Space) ⊆ equilibria K c := by
      intro z hz; rcases hz with rfl | rfl | rfl <;> assumption
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_insert_of_notMem (by simp [hcon.1, hcon.2]), Set.ncard_pair hne] at this
    omega
  constructor
  · refine ⟨xm, ⟨hEm, IsMinOn.localize hmin⟩, ?_⟩
    rintro x ⟨hx, hloc⟩
    rcases hE x hx with h | h
    · exact h
    · exfalso
      subst h
      have hU : {y | y ∈ frontier K → dist x c ≤ dist y c} ∈ 𝓝 x := by
        have := hloc; unfold IsLocalMinOn IsMinFilter at this
        exact eventually_nhdsWithin_iff.mp this
      apply key x hx.1 _ hU
      rintro y ⟨hy, hyU⟩
      apply eq_of_max hK hconv hc hy
      intro z hz
      have h1 := hmax hz; have h2 := hyU hy
      simp only [mem_ofPred_eq] at h1; linarith
  · refine ⟨xM, ⟨hEM, IsMaxOn.localize hmax⟩, ?_⟩
    rintro x ⟨hx, hloc⟩
    rcases hE x hx with h | h
    · exfalso
      subst h
      have hU : {y | y ∈ frontier K → dist y c ≤ dist x c} ∈ 𝓝 x := by
        have := hloc; unfold IsLocalMaxOn IsMaxFilter at this
        exact eventually_nhdsWithin_iff.mp this
      apply key x hx.1 _ hU
      rintro y ⟨hy, hyU⟩
      apply eq_of_min hK hconv hc hy
      intro z hz
      have h1 := hmin hz; have h2 := hyU hy
      simp only [mem_ofPred_eq] at h1; linarith
    · exact h

end core

theorem main : H1 → H2 → type_of% @OMA.S_mo_294342.main := by
  intro h1 h2
  obtain ⟨f, hf⟩ := h1
  obtain ⟨K, w, hK, hconv, hint, hw, hwidth, hc, hfin, h2E⟩ := h2 f hf
  exact ⟨K, w, hK, hconv, hint, hw, hwidth, hfin, core hK hconv hc hfin h2E⟩

end OMA.R_mo_294342_R1
