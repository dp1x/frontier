import Solution.Analytic.Helpers

open scoped BigOperators

namespace Analytic

noncomputable def lazF (t : ℝ) : ℝ :=
  Real.sinh t * Real.cosh t ^ (-(1 : ℝ) / 3) - t

noncomputable def lazF' (t : ℝ) : ℝ :=
  Real.cosh t * Real.cosh t ^ (-(1 : ℝ) / 3) +
    Real.sinh t * (Real.sinh t * (-(1 : ℝ) / 3) *
      Real.cosh t ^ (-(1 : ℝ) / 3 - 1)) - 1

lemma lazF_hasDerivAt (x : ℝ) : HasDerivAt lazF (lazF' x) x := by
  have hsinh : HasDerivAt (fun t : ℝ => Real.sinh t) (Real.cosh x) x :=
    Real.hasDerivAt_sinh x
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh t) (Real.sinh x) x :=
    Real.hasDerivAt_cosh x
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hpow := hcosh.rpow_const (p := (-(1 : ℝ) / 3)) (Or.inl (ne_of_gt hcosh_pos))
  have hprod := hsinh.mul hpow
  have hsub := hprod.sub (hasDerivAt_id x)
  have hfun : lazF = ((fun t : ℝ => Real.sinh t) *
      (fun t : ℝ => Real.cosh t ^ (-(1 : ℝ) / 3))) - id := by
    funext t
    simp [lazF, Pi.mul_apply, Pi.sub_apply]
  rw [hfun]
  exact hsub

lemma lazF'_pos {x : ℝ} (hx : 0 < x) : 0 < lazF' x := by
  have hs0 : 0 < Real.cosh x := Real.cosh_pos x
  have hs1 : 1 < Real.cosh x := (Real.one_lt_cosh).mpr (ne_of_gt hx)
  let s : ℝ := Real.cosh x
  let u : ℝ := s ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hs0 _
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
  have hcosh2 : Real.cosh x ^ 2 = u ^ 6 := by simpa [s] using hs2_u
  have hsinh2 : Real.sinh x ^ 2 = u ^ 6 - 1 := by
    have h := Real.cosh_sq_sub_sinh_sq x
    linarith [h, hcosh2]
  have hu_gt1 : 1 < u := by
    by_contra h
    have hle : u ≤ 1 := le_of_not_gt h
    have hcube : u ^ 3 ≤ 1 := by
      have hpow := pow_le_pow_left₀ (le_of_lt hu_pos) hle 3
      norm_num at hpow
      exact hpow
    rw [hu3] at hcube
    linarith
  have hlazF' : lazF' x = s * s ^ (-(1 : ℝ) / 3) -
      Real.sinh x ^ 2 * ((1 : ℝ) / 3) * s ^ (-(1 : ℝ) / 3 - 1) - 1 := by
    dsimp [lazF', s]
    ring
  have hA : (s * s ^ (-(1 : ℝ) / 3)) * (3 * u ^ 4) = 3 * u ^ 6 := by
    rw [hsp_u]
    ring
  have hB : (Real.sinh x ^ 2 * ((1 : ℝ) / 3) * s ^ (-(1 : ℝ) / 3 - 1)) * (3 * u ^ 4)
      = Real.sinh x ^ 2 := by
    calc
      (Real.sinh x ^ 2 * ((1 : ℝ) / 3) * s ^ (-(1 : ℝ) / 3 - 1)) * (3 * u ^ 4)
          = Real.sinh x ^ 2 * ((1 : ℝ) / 3 * 3) *
              (s ^ (-(1 : ℝ) / 3 - 1) * u ^ 4) := by ring
      _ = Real.sinh x ^ 2 := by rw [hpm1_u]; norm_num
  have hD_mul : lazF' x * (3 * u ^ 4) = 2 * u ^ 6 - 3 * u ^ 4 + 1 := by
    calc
      lazF' x * (3 * u ^ 4)
          = (s * s ^ (-(1 : ℝ) / 3)) * (3 * u ^ 4) -
              (Real.sinh x ^ 2 * ((1 : ℝ) / 3) * s ^ (-(1 : ℝ) / 3 - 1)) * (3 * u ^ 4) -
              1 * (3 * u ^ 4) := by
                rw [hlazF']
                ring
      _ = 3 * u ^ 6 - Real.sinh x ^ 2 - 3 * u ^ 4 := by rw [hA, hB]; ring
      _ = 3 * u ^ 6 - (u ^ 6 - 1) - 3 * u ^ 4 := by rw [hsinh2]
      _ = 2 * u ^ 6 - 3 * u ^ 4 + 1 := by ring
  have hu2_gt1 : 1 < u ^ 2 := by
    have hprod : 0 < (u - 1) * (u + 1) := mul_pos (by linarith) (by linarith)
    nlinarith [hprod]
  have hnum_pos : 0 < 2 * u ^ 6 - 3 * u ^ 4 + 1 := by
    have hfac : 2 * u ^ 6 - 3 * u ^ 4 + 1 = (u ^ 2 - 1) ^ 2 * (2 * u ^ 2 + 1) := by ring
    rw [hfac]
    apply mul_pos
    · exact sq_pos_of_ne_zero (by linarith)
    · nlinarith [sq_nonneg u]
  have hden_pos : 0 < 3 * u ^ 4 := mul_pos (by norm_num) (pow_pos hu_pos 4)
  by_contra hnot
  have hle : lazF' x ≤ 0 := le_of_not_gt hnot
  have hprod_le : lazF' x * (3 * u ^ 4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden_pos)
  rw [hD_mul] at hprod_le
  linarith [hnum_pos]

lemma lazarevic_pos {x : ℝ} (hx : 0 < x) :
    Real.cosh x ^ ((1 : ℝ) / 3) < Real.sinh x / x := by
  have hcont : ContinuousOn lazF (Set.Icc 0 x) := by
    intro t ht
    exact (lazF_hasDerivAt t).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn lazF (Set.Icc 0 x) := by
    apply strictMonoOn_of_hasDerivAt_pos hcont
    · intro t ht
      exact lazF_hasDerivAt t
    · intro t ht
      exact lazF'_pos ht.1
  have h0 : lazF 0 = 0 := by simp [lazF]
  have hpos : 0 < lazF x := by
    have hlt : lazF 0 < lazF x :=
      hmono ⟨le_rfl, le_of_lt hx⟩ ⟨le_of_lt hx, le_rfl⟩ hx
    linarith
  have hcpos : 0 < Real.cosh x := Real.cosh_pos x
  have hc13 : 0 < Real.cosh x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcpos _
  have hcneg : Real.cosh x ^ (-(1 : ℝ) / 3) * Real.cosh x ^ ((1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hcpos]
    norm_num
  have hxlt : x < Real.sinh x * Real.cosh x ^ (-(1 : ℝ) / 3) := by
    dsimp [lazF] at hpos
    linarith
  have hmul := mul_lt_mul_of_pos_right hxlt hc13
  have hineq : x * Real.cosh x ^ ((1 : ℝ) / 3) < Real.sinh x := by
    calc
      x * Real.cosh x ^ ((1 : ℝ) / 3)
          < (Real.sinh x * Real.cosh x ^ (-(1 : ℝ) / 3)) *
              Real.cosh x ^ ((1 : ℝ) / 3) := hmul
      _ = Real.sinh x * (Real.cosh x ^ (-(1 : ℝ) / 3) *
              Real.cosh x ^ ((1 : ℝ) / 3)) := by ring
      _ = Real.sinh x := by rw [hcneg, mul_one]
  rw [lt_div_iff₀ hx, mul_comm]
  exact hineq

theorem lazarevic {x : ℝ} (hx : x ≠ 0) :
    Real.cosh x ^ ((1 : ℝ) / 3) < Real.sinh x / x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hy : 0 < -x := by linarith
    have h := lazarevic_pos hy
    rw [Real.cosh_neg, Real.sinh_neg] at h
    have heq : -Real.sinh x / -x = Real.sinh x / x := by
      field_simp [hx]
    rwa [heq] at h
  · exact lazarevic_pos hpos

end Analytic
