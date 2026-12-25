import Mathlib
import Solution.Marden.Basic
import Solution.Marden.Tangent

open scoped BigOperators

namespace Marden

lemma noncol_area {z₁ z₂ z₃ : ℂ}
    (h : ((z₂ - z₁) * star (z₃ - z₁)).im ≠ 0) :
    (z₂ - z₁).im * (z₃ - z₁).re - (z₂ - z₁).re * (z₃ - z₁).im ≠ 0 := by
  have heq : ((z₂ - z₁) * star (z₃ - z₁)).im =
      (z₂ - z₁).im * (z₃ - z₁).re - (z₂ - z₁).re * (z₃ - z₁).im := by
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rwa [heq] at h

lemma noncol_div {z₁ z₂ z₃ : ℂ}
    (h : ((z₂ - z₁) * star (z₃ - z₁)).im ≠ 0) :
    ((z₃ - z₂) / (z₁ - z₂)).im ≠ 0 := by
  have hA : (z₂ - z₁).im * (z₃ - z₁).re - (z₂ - z₁).re * (z₃ - z₁).im ≠ 0 :=
    noncol_area h
  have hcyc := area_cyclic z₁ z₂ z₃
  have hcyc2 := area_cyclic z₂ z₃ z₁
  have hB : (z₃ - z₂).im * (z₁ - z₂).re - (z₃ - z₂).re * (z₁ - z₂).im ≠ 0 := by
    rw [← hcyc2.1, hcyc.2]
    exact hA
  exact im_div_ne_of_area_ne hB

lemma focal_distance_lt {a b c f1 f2 : ℂ}
    (h : ((b - a) / (c - a)).im ≠ 0)
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    ‖f1 - f2‖ < ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (vertices_ne h).1.symm
  have hmid := midpoint_data hsum hprod
  let m := (a + b) / 2
  let u := (m - f1) / (b - a)
  let v := (m - f2) / (b - a)
  have huv : u * v = -(1 : ℂ) / 12 := by
    dsimp [u, v, m]
    rw [div_mul_div_comm, hmid.1]
    field_simp [hd]
  have huim : u.im ≠ 0 := by
    dsimp [u, m]
    exact focus_off_line h hsum hprod
  have hu_ne : u ≠ 0 := by
    intro hu
    exact huim (by rw [hu]; simp)
  let k : ℝ := 1 / (12 * Complex.normSq u)
  have hnormSq : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu_ne
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hconj : (starRingEnd ℂ) v = -(k : ℂ) * u := by
    simpa [k] using conj_partner hu_ne huv
  have hvnorm : ‖v‖ = k * ‖u‖ := by
    calc
      ‖v‖ = ‖(starRingEnd ℂ) v‖ := (Complex.norm_conj v).symm
      _ = ‖-(k : ℂ) * u‖ := congrArg (fun z : ℂ => ‖z‖) hconj
      _ = k * ‖u‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have hdiff : (‖u‖ + ‖v‖) ^ 2 - ‖u - v‖ ^ 2 =
      2 * (‖u‖ * ‖v‖ + (u * (starRingEnd ℂ) v).re) := by
    have hsub : ‖u - v‖ ^ 2 = Complex.normSq u + Complex.normSq v -
        2 * (u * (starRingEnd ℂ) v).re := by
      rw [Complex.sq_norm, Complex.normSq_sub]
    have hu2 : ‖u‖ ^ 2 = Complex.normSq u := Complex.sq_norm u
    have hv2 : ‖v‖ ^ 2 = Complex.normSq v := Complex.sq_norm v
    calc
      (‖u‖ + ‖v‖) ^ 2 - ‖u - v‖ ^ 2 =
          (‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2) - ‖u - v‖ ^ 2 := by ring
      _ = (Complex.normSq u + 2 * ‖u‖ * ‖v‖ + Complex.normSq v) -
            (Complex.normSq u + Complex.normSq v -
              2 * (u * (starRingEnd ℂ) v).re) := by rw [hu2, hv2, hsub]
      _ = 2 * (‖u‖ * ‖v‖ + (u * (starRingEnd ℂ) v).re) := by ring
  have hre : (u * (starRingEnd ℂ) v).re = -k * (u.re ^ 2 - u.im ^ 2) := by
    rw [hconj]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hu_norm_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hpos : 0 < ‖u‖ * ‖v‖ + (u * (starRingEnd ℂ) v).re := by
    rw [hvnorm, hre]
    have hnorm_expand : ‖u‖ * (k * ‖u‖) = k * ‖u‖ ^ 2 := by ring
    rw [hnorm_expand, hu_norm_sq]
    have himsq : 0 < u.im ^ 2 := sq_pos_of_ne_zero huim
    nlinarith
  have hsq_lt : ‖u - v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by linarith
  have hlt_uv : ‖u - v‖ < ‖u‖ + ‖v‖ := by
    have h1 : |‖u - v‖| < |‖u‖ + ‖v‖| := (sq_lt_sq).mp hsq_lt
    simpa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h1
  have hu_eq : (b - a) * u = m - f1 := by
    dsimp [u]
    field_simp [hd]
  have hv_eq : (b - a) * v = m - f2 := by
    dsimp [v]
    field_simp [hd]
  have hfoc_eq : f1 - f2 = (b - a) * (v - u) := by
    have h1 : f1 = m - (b - a) * u := by
      calc
        f1 = m - (m - f1) := by ring
        _ = m - (b - a) * u := by rw [← hu_eq]
    have h2 : f2 = m - (b - a) * v := by
      calc
        f2 = m - (m - f2) := by ring
        _ = m - (b - a) * v := by rw [← hv_eq]
    rw [h1, h2]
    ring
  calc
    ‖f1 - f2‖ = ‖(b - a) * (v - u)‖ := by rw [hfoc_eq]
    _ = ‖b - a‖ * ‖v - u‖ := by rw [norm_mul]
    _ = ‖b - a‖ * ‖u - v‖ := by
      rw [show v - u = -(u - v) by ring, norm_neg]
    _ < ‖b - a‖ * (‖u‖ + ‖v‖) :=
      mul_lt_mul_of_pos_left hlt_uv (norm_pos_iff.mpr hd)
    _ = ‖(b - a) * u‖ + ‖(b - a) * v‖ := by rw [norm_mul, norm_mul]; ring
    _ = ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ := by
      rw [hu_eq, hv_eq]

theorem marden_theorem (z₁ z₂ z₃ : ℂ)
    (hNonCol : ((z₂ - z₁) * star (z₃ - z₁)).im ≠ 0) :
    ∃ f₁ f₂ : ℂ,
      let p : Polynomial ℂ :=
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) *
        (Polynomial.X - Polynomial.C z₃)
      p.derivative = Polynomial.C (3 : ℂ) *
        (Polynomial.X - Polynomial.C f₁) * (Polynomial.X - Polynomial.C f₂) ∧
      IsSteinerInellipseFoci z₁ z₂ z₃ f₁ f₂ := by
  let a := z₂
  let b := z₃
  let c := z₁
  have hdiv : ((b - a) / (c - a)).im ≠ 0 := by
    dsimp [a, b, c]
    exact noncol_div hNonCol
  obtain ⟨f1, f2, hfac, hsum, hprod⟩ := critical_points_factor a b c
  have hfac_z : Polynomial.derivative
      ((Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) *
        (Polynomial.X - Polynomial.C z₃)) =
      Polynomial.C 3 * (Polynomial.X - Polynomial.C f1) *
        (Polynomial.X - Polynomial.C f2) := by
    have hp_eq : (Polynomial.X - Polynomial.C z₁) *
        (Polynomial.X - Polynomial.C z₂) * (Polynomial.X - Polynomial.C z₃) =
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c) := by
      dsimp [a, b, c]
      ring
    rw [hp_eq]
    exact hfac
  have hmids := midpoint_sums hsum hprod
  have hcyc := cyclic_nondegenerate hdiv
  have hsum_bc : f1 + f2 = 2 * (b + c + a) / 3 := by rw [hsum]; ring
  have hprod_bc : f1 * f2 = (b * c + c * a + a * b) / 3 := by rw [hprod]; ring
  have hsum_ca : f1 + f2 = 2 * (c + a + b) / 3 := by rw [hsum]; ring
  have hprod_ca : f1 * f2 = (c * a + a * b + b * c) / 3 := by rw [hprod]; ring
  let L := ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖
  have hfocal : ‖f1 - f2‖ < L := focal_distance_lt hdiv hsum hprod
  refine ⟨f1, f2, ?_, ?_⟩
  · exact hfac_z
  · unfold IsSteinerInellipseFoci
    refine ⟨L, ?_, ?_⟩
    · exact hfocal
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [L, a, b, c]
      · simpa [L, a, b, c] using hmids.1.symm
      · simpa [L, a, b, c] using hmids.2.symm
      · intro t ht
        have h := strict_side hdiv hsum hprod (-t) (neg_ne_zero.mpr ht)
        have harg : -((t : ℂ) * (b - a)) = (t : ℂ) * (a - b) := by
          ring
        have h' : L < ‖(a + b) / 2 + (t : ℂ) * (a - b) - f1‖ +
            ‖(a + b) / 2 + (t : ℂ) * (a - b) - f2‖ := by
          simpa [L, harg] using h
        simpa [a, b, c, Complex.real_smul] using h'
      · intro t ht
        have h := strict_side hcyc.1 hsum_bc hprod_bc (-t) (neg_ne_zero.mpr ht)
        have harg : -((t : ℂ) * (c - b)) = (t : ℂ) * (b - c) := by
          ring
        have h' : L < ‖(b + c) / 2 + (t : ℂ) * (b - c) - f1‖ +
            ‖(b + c) / 2 + (t : ℂ) * (b - c) - f2‖ := by
          simpa [L, hmids.1, harg] using h
        simpa [a, b, c, Complex.real_smul] using h'
      · intro t ht
        have h := strict_side hcyc.2 hsum_ca hprod_ca (-t) (neg_ne_zero.mpr ht)
        have harg : -((t : ℂ) * (a - c)) = (t : ℂ) * (c - a) := by
          ring
        have h' : L < ‖(c + a) / 2 + (t : ℂ) * (c - a) - f1‖ +
            ‖(c + a) / 2 + (t : ℂ) * (c - a) - f2‖ := by
          simpa [L, hmids.2, harg] using h
        simpa [a, b, c, Complex.real_smul] using h'

end Marden
