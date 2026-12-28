import Solution.TrigClassic.Helpers

open scoped BigOperators

namespace TrigClassic

noncomputable def mitF (x : ℝ) : ℝ :=
  Real.sin x * Real.cos x ^ (-(1 : ℝ) / 3) - x

noncomputable def mitF' (x : ℝ) : ℝ :=
  Real.cos x * Real.cos x ^ (-(1 : ℝ) / 3) +
    Real.sin x * ((-Real.sin x) * (-(1 : ℝ) / 3) *
      Real.cos x ^ (-(1 : ℝ) / 3 - 1)) - 1

lemma mitF_hasDerivAt {x : ℝ} (hcos : 0 < Real.cos x) :
    HasDerivAt mitF (mitF' x) x := by
  have hsin : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos x) x := Real.hasDerivAt_sin x
  have hcosd : HasDerivAt (fun t : ℝ => Real.cos t) (-Real.sin x) x := Real.hasDerivAt_cos x
  have hpow := hcosd.rpow_const (p := (-(1 : ℝ) / 3)) (Or.inl (ne_of_gt hcos))
  have hprod := hsin.mul hpow
  have hsub := hprod.sub (hasDerivAt_id x)
  have hfun : mitF = ((fun t : ℝ => Real.sin t) *
      (fun t : ℝ => Real.cos t ^ (-(1 : ℝ) / 3))) - id := by
    funext t
    simp [mitF, Pi.mul_apply, Pi.sub_apply]
  rw [hfun]
  exact hsub

lemma mitF_deriv_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < mitF' x := by
  have hs0 : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hs1 : Real.cos x < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := (0 : ℝ)) (y := x)
      (le_refl (0 : ℝ)) (le_trans hx.2.le (by linarith [Real.pi_pos])) hx.1
    simpa using h
  let s : ℝ := Real.cos x
  let u : ℝ := s ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hs0 _
  have hu_lt1 : u < 1 := Real.rpow_lt_one hs0.le hs1 (by norm_num)
  have hu3 : u ^ 3 = s := by
    have h := Real.rpow_inv_natCast_pow (x := s) hs0.le (show (3 : ℕ) ≠ 0 by norm_num)
    simpa [u, one_div] using h
  have hu2 : u ^ 2 = s ^ ((2 : ℝ) / 3) := by
    have h := Real.rpow_mul hs0.le ((1 : ℝ) / 3) 2
    have h' : s ^ ((1 : ℝ) / 3 * 2) = u ^ 2 := by simpa [u] using h
    have he : ((1 : ℝ) / 3 * 2) = (2 : ℝ) / 3 := by norm_num
    rw [he] at h'
    exact h'.symm
  have hu4 : u ^ 4 = s ^ ((4 : ℝ) / 3) := by
    have h := Real.rpow_mul hs0.le ((1 : ℝ) / 3) 4
    have h' : s ^ ((1 : ℝ) / 3 * 4) = u ^ 4 := by simpa [u] using h
    have he : ((1 : ℝ) / 3 * 4) = (4 : ℝ) / 3 := by norm_num
    rw [he] at h'
    exact h'.symm
  have hsp_u : s * s ^ (-(1 : ℝ) / 3) = u ^ 2 := by
    have hadd := Real.rpow_add hs0 (1 : ℝ) (-(1 : ℝ) / 3)
    have he : (1 : ℝ) + (-(1 : ℝ) / 3) = (2 : ℝ) / 3 := by norm_num
    rw [he, Real.rpow_one] at hadd
    rw [← hadd]
    exact hu2.symm
  have hpm1_u : s ^ (-(1 : ℝ) / 3 - 1) * u ^ 4 = 1 := by
    rw [hu4, ← Real.rpow_add hs0]
    have he : (-(1 : ℝ) / 3 - 1) + (4 : ℝ) / 3 = 0 := by norm_num
    rw [he, Real.rpow_zero]
  have hs2_u : s ^ 2 = u ^ 6 := by
    rw [← hu3]
    ring
  have hsin2 : Real.sin x ^ 2 = 1 - u ^ 6 := by
    have h := Real.sin_sq_add_cos_sq x
    have hcos2 : Real.cos x ^ 2 = u ^ 6 := by simpa [s] using hs2_u
    linarith
  have hmitF' : mitF' x = s * s ^ (-(1 : ℝ) / 3) +
      (Real.sin x) ^ 2 * ((1 : ℝ) / 3) * s ^ (-(1 : ℝ) / 3 - 1) - 1 := by
    dsimp [mitF', s]
    ring
  have hA : (s * s ^ (-(1 : ℝ) / 3)) * (3 * u ^ 4) = 3 * u ^ 6 := by
    rw [hsp_u]
    ring
  have hB : ((Real.sin x) ^ 2 * ((1 : ℝ) / 3) * s ^ (-(1 : ℝ) / 3 - 1)) *
      (3 * u ^ 4) = (Real.sin x) ^ 2 := by
    calc
      ((Real.sin x) ^ 2 * ((1 : ℝ) / 3) * s ^ (-(1 : ℝ) / 3 - 1)) * (3 * u ^ 4)
          = (Real.sin x) ^ 2 * ((1 : ℝ) / 3 * 3) *
              (s ^ (-(1 : ℝ) / 3 - 1) * u ^ 4) := by ring
      _ = (Real.sin x) ^ 2 := by rw [hpm1_u]; norm_num
  have hD_mul : mitF' x * (3 * u ^ 4) = 1 + 2 * u ^ 6 - 3 * u ^ 4 := by
    calc
      mitF' x * (3 * u ^ 4) = (s * s ^ (-(1 : ℝ) / 3)) * (3 * u ^ 4) +
          ((Real.sin x) ^ 2 * ((1 : ℝ) / 3) * s ^ (-(1 : ℝ) / 3 - 1)) * (3 * u ^ 4)
          - 1 * (3 * u ^ 4) := by
            rw [hmitF']
            ring
      _ = 3 * u ^ 6 + (Real.sin x) ^ 2 - 3 * u ^ 4 := by rw [hA, hB]; ring
      _ = 1 + 2 * u ^ 6 - 3 * u ^ 4 := by rw [hsin2]; ring
  have hu2_lt1 : u ^ 2 < 1 := by
    have hprod : 0 < (1 - u) * (1 + u) := mul_pos (by linarith) (by linarith)
    nlinarith [hprod]
  have hnum_pos : 0 < 1 + 2 * u ^ 6 - 3 * u ^ 4 := by
    have hfac : 1 + 2 * u ^ 6 - 3 * u ^ 4 = (u ^ 2 - 1) ^ 2 * (2 * u ^ 2 + 1) := by ring
    rw [hfac]
    apply mul_pos
    · exact sq_pos_of_ne_zero (by nlinarith [hu2_lt1])
    · nlinarith [sq_nonneg u]
  have hden_pos : 0 < 3 * u ^ 4 := mul_pos (by norm_num) (pow_pos hu_pos 4)
  by_contra hnot
  have hle : mitF' x ≤ 0 := le_of_not_gt hnot
  have hprod_le : mitF' x * (3 * u ^ 4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden_pos)
  rw [hD_mul] at hprod_le
  linarith [hnum_pos]

theorem mitrinovic_adamovic :
    ∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      (Real.cos x) ^ ((1 : ℝ) / 3) < Real.sin x / x := by
  intro x hx
  have hcont : ContinuousOn mitF (Set.Icc 0 x) := by
    intro t ht
    have hct : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hx.2]⟩
    exact (mitF_hasDerivAt hct).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn mitF (Set.Icc 0 x) := by
    apply strictMonoOn_of_hasDerivAt_pos hcont
    · intro t ht
      have hct : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hx.2]⟩
      exact mitF_hasDerivAt hct
    · intro t ht
      have htd : t ∈ Set.Ioo 0 (Real.pi / 2) := ⟨ht.1, by linarith [ht.2, hx.2]⟩
      exact mitF_deriv_pos htd
  have h0 : mitF 0 = 0 := by simp [mitF]
  have hpos_mit : 0 < mitF x := by
    have hlt := hmono ⟨le_rfl, le_of_lt hx.1⟩ ⟨le_of_lt hx.1, le_rfl⟩ hx.1
    linarith
  let u : ℝ := Real.cos x ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩) _
  have hcosx : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hprod : Real.cos x ^ (-(1 : ℝ) / 3) * u = 1 := by
    dsimp [u]
    rw [← Real.rpow_add hcosx]
    have he : (-(1 : ℝ) / 3 + (1 : ℝ) / 3) = 0 := by norm_num
    rw [he, Real.rpow_zero]
  have hdiff : (Real.sin x * Real.cos x ^ (-(1 : ℝ) / 3) - x) * u =
      Real.sin x - x * u := by
    calc
      (Real.sin x * Real.cos x ^ (-(1 : ℝ) / 3) - x) * u
          = Real.sin x * (Real.cos x ^ (-(1 : ℝ) / 3) * u) - x * u := by ring
      _ = Real.sin x - x * u := by rw [hprod, mul_one]
  have hdiff_pos : 0 < (Real.sin x * Real.cos x ^ (-(1 : ℝ) / 3) - x) * u := by
    apply mul_pos
    · simpa [mitF] using hpos_mit
    · exact hu_pos
  rw [hdiff] at hdiff_pos
  have hsin_gt : x * u < Real.sin x := by linarith
  rw [lt_div_iff₀ hx.1]
  simpa [u, mul_comm] using hsin_gt

lemma tan_div_x_gt_inv_u2 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 / (Real.cos x ^ ((1 : ℝ) / 3)) ^ 2 < Real.tan x / x := by
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  let u : ℝ := Real.cos x ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hcos_pos _
  have hu3 : u ^ 3 = Real.cos x := by
    have h := Real.rpow_inv_natCast_pow (x := Real.cos x) hcos_pos.le
      (show (3 : ℕ) ≠ 0 by norm_num)
    simpa [u, one_div] using h
  have hmit : u < Real.sin x / x := by
    simpa [u] using mitrinovic_adamovic x hx
  have htan_eq : Real.tan x / x = (Real.sin x / x) / Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [ne_of_gt hx.1, ne_of_gt hcos_pos]
  have hleft : u / Real.cos x = 1 / u ^ 2 := by
    rw [← hu3]
    field_simp [ne_of_gt hu_pos]
  have hdiv_lt := div_lt_div_of_pos_right hmit hcos_pos
  rw [← htan_eq, hleft] at hdiv_lt
  exact hdiv_lt

end TrigClassic
