import Solution.Analytic.BeckerStarkDeriv

open scoped Topology BigOperators

namespace Analytic

lemma bsQ_tendsto_zero :
    Filter.Tendsto bsQ (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2)) := by
  have hfilt : 𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
    have hmem : Set.Iio (Real.pi / 2) ∈ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [Real.pi_pos]))
    have h := nhdsWithin_inter_of_mem (s := Set.Iio (Real.pi / 2)) (t := Set.Ioi (0 : ℝ)) hmem
    have hset : Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Iio (Real.pi / 2) ∩ Set.Ioi (0 : ℝ) := by
      ext x
      simp [Set.mem_Ioo, Set.mem_inter_iff, and_comm]
    rw [hset]
    exact h
  rw [← hfilt]
  have h1 : Filter.Tendsto (fun t : ℝ => Real.pi ^ 2 - 4 * t ^ 2)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] 0) (𝓝 (Real.pi ^ 2)) := by
    have h : Continuous fun t : ℝ => Real.pi ^ 2 - 4 * t ^ 2 := by fun_prop
    have ht := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) (Real.pi / 2)))
    simpa using ht
  have h2 : Filter.Tendsto (fun t : ℝ => Real.sin t / t)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x hx => ne_of_gt hx.1))
  have hcos : Filter.Tendsto (fun t : ℝ => Real.cos t)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] 0) (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) (Real.pi / 2)))
    simpa using h
  have h3 : Filter.Tendsto (fun t : ℝ => 1 / Real.cos t)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] 0) (𝓝 1) := by
    have hconst : Filter.Tendsto (fun _ : ℝ => (1 : ℝ))
        (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] 0) (𝓝 1) := tendsto_const_nhds
    have h := hconst.div hcos (by norm_num : (1 : ℝ) ≠ 0)
    have hfun : (fun t : ℝ => 1 / Real.cos t) =
        ((fun _ : ℝ => (1 : ℝ)) / (fun t : ℝ => Real.cos t)) := by
      funext t
      simp [Pi.div_apply]
    rw [hfun]
    simpa using h
  have hmul : Filter.Tendsto
      (fun t : ℝ => (Real.pi ^ 2 - 4 * t ^ 2) * (Real.sin t / t) * (1 / Real.cos t))
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] 0) (𝓝 (Real.pi ^ 2)) := by
    have h := (h1.mul h2).mul h3
    simpa using h
  refine tendsto_nhdsWithin_congr ?_ hmul
  intro t ht
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  have hcpos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hc_ne : Real.cos t ≠ 0 := ne_of_gt hcpos
  dsimp [bsQ]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [ht0, hc_ne] <;> ring

lemma bsQ_lower_tendsto :
    Filter.Tendsto (fun y : ℝ => bsQ (Real.pi / 2 - y)) (𝓝[>] (0 : ℝ)) (𝓝 8) := by
  have hfilt : 𝓝[Set.Ioo (0 : ℝ) (Real.pi / 4)] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
    have hmem : Set.Iio (Real.pi / 4) ∈ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [Real.pi_pos]))
    have h := nhdsWithin_inter_of_mem (s := Set.Iio (Real.pi / 4)) (t := Set.Ioi (0 : ℝ)) hmem
    have hset : Set.Ioo (0 : ℝ) (Real.pi / 4) = Set.Iio (Real.pi / 4) ∩ Set.Ioi (0 : ℝ) := by
      ext x
      simp [Set.mem_Ioo, Set.mem_inter_iff, and_comm]
    rw [hset]
    exact h
  rw [← hfilt]
  have hA : Filter.Tendsto (fun y : ℝ => 4 * (Real.pi - y) / (Real.pi / 2 - y))
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 4)] 0) (𝓝 8) := by
    have hden : Real.pi / 2 - (0 : ℝ) ≠ 0 := by
      have := Real.pi_pos; linarith
    have h1 : ContinuousAt (fun y : ℝ => 4 * (Real.pi - y)) 0 := by fun_prop
    have h2 : ContinuousAt (fun y : ℝ => Real.pi / 2 - y) 0 := by fun_prop
    have hcont : ContinuousAt (fun y : ℝ => 4 * (Real.pi - y) / (Real.pi / 2 - y)) 0 :=
      h1.div h2 hden
    have hf0 : 4 * (Real.pi - (0 : ℝ)) / (Real.pi / 2 - (0 : ℝ)) = (8 : ℝ) := by
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi] <;> ring
    have ht := hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) (Real.pi / 4)))
    rwa [hf0] at ht
  have hC : Filter.Tendsto (fun y : ℝ => Real.sin y / y)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 4)] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x hx => ne_of_gt hx.1))
  have hY0 : Filter.Tendsto (fun y : ℝ => (Real.sin y / y)⁻¹)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 4)] 0) (𝓝 1) := by
    have h := hC.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa using h
  have hY : Filter.Tendsto (fun y : ℝ => y / Real.sin y)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 4)] 0) (𝓝 1) := by
    refine tendsto_nhdsWithin_congr ?_ hY0
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy.1
    have hsin_pos : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
    have hsin_ne : Real.sin y ≠ 0 := ne_of_gt hsin_pos
    field_simp [hy0, hsin_ne] <;> ring
  have hcos : Filter.Tendsto (fun y : ℝ => Real.cos y)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 4)] 0) (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) (Real.pi / 4)))
    simpa using h
  have hmul : Filter.Tendsto
      (fun y : ℝ => 4 * (Real.pi - y) / (Real.pi / 2 - y) * (y / Real.sin y) * Real.cos y)
      (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 4)] 0) (𝓝 8) := by
    have h := (hA.mul hY).mul hcos
    simpa using h
  refine tendsto_nhdsWithin_congr ?_ hmul
  intro y hy
  have hy0 : y ≠ 0 := ne_of_gt hy.1
  have hsin_pos : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hy.1], by linarith [hy.2, Real.pi_pos]⟩
  have hden_pos : 0 < Real.pi / 2 - y := by linarith [hy.2, Real.pi_pos]
  have hden_ne : Real.pi / 2 - y ≠ 0 := ne_of_gt hden_pos
  have hsin_ne : Real.sin y ≠ 0 := ne_of_gt hsin_pos
  have hcos_ne : Real.cos y ≠ 0 := ne_of_gt hcos_pos
  dsimp [bsQ]
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  field_simp [hy0, hden_ne, hsin_ne, hcos_ne] <;> ring

lemma bsQ_lt_pi_sq {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    bsQ x < Real.pi ^ 2 := by
  have hxhalf : x / 2 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have hlt : bsQ x < bsQ (x / 2) := bsQ_anti hxhalf hx (by linarith [hx.1])
  have ht : Filter.Tendsto bsQ (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2)) := bsQ_tendsto_zero
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), bsQ (x / 2) ≤ bsQ t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x / 2 by linarith [hx.1])] with t ht
    have ht' : t ∈ Set.Ioo 0 (Real.pi / 2) := ⟨ht.1, by linarith [ht.2, hx.1, hx.2]⟩
    exact le_of_lt (bsQ_anti ht' hxhalf ht.2)
  have hle : bsQ (x / 2) ≤ Real.pi ^ 2 := ge_of_tendsto ht hev
  linarith

lemma bsQ_gt_eight {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    8 < bsQ x := by
  let y0 : ℝ := (Real.pi / 2 - x) / 2
  have hy0 : 0 < y0 := by dsimp [y0]; linarith [hx.2]
  have hy0lt : y0 < Real.pi / 2 - x := by dsimp [y0]; linarith [hx.2]
  have hpi2y0 : Real.pi / 2 - y0 ∈ Set.Ioo 0 (Real.pi / 2) := by
    constructor <;> linarith [hx.1, hx.2, hy0, hy0lt]
  have hlt : bsQ (Real.pi / 2 - y0) < bsQ x :=
    bsQ_anti hx hpi2y0 (by linarith)
  have ht : Filter.Tendsto (fun y : ℝ => bsQ (Real.pi / 2 - y))
      (𝓝[>] (0 : ℝ)) (𝓝 8) := bsQ_lower_tendsto
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      bsQ (Real.pi / 2 - y) ≤ bsQ (Real.pi / 2 - y0) := by
    filter_upwards [Ioo_mem_nhdsGT hy0] with y hy
    have hyb : Real.pi / 2 - y ∈ Set.Ioo 0 (Real.pi / 2) := by
      constructor <;> linarith [hy.1, hy.2, hy0, hy0lt, hx.1, hx.2, Real.pi_pos]
    exact le_of_lt (bsQ_anti hpi2y0 hyb (by linarith [hy.2]))
  have hle : 8 ≤ bsQ (Real.pi / 2 - y0) := le_of_tendsto ht hev
  linarith

end Analytic
