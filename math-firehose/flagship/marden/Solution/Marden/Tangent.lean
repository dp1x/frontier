import Mathlib
import Solution.Marden.Basic

open scoped BigOperators

namespace Marden

lemma side_sum_im_ne {a b c : ℂ}
    (h : ((b - a) / (c - a)).im ≠ 0) :
    (((a + b - 2 * c) / 3) / (b - a)).im ≠ 0 := by
  apply im_div_ne_of_area_ne
  have harea := area_ne_of_im_div_ne h
  rw [show
    ((a + b - 2 * c) / 3).im * (b - a).re -
      ((a + b - 2 * c) / 3).re * (b - a).im =
      (2 / 3 : ℝ) *
        ((b - a).im * (c - a).re - (b - a).re * (c - a).im) by
    simp only [Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
    ring]
  exact mul_ne_zero (by norm_num) harea

lemma focus_off_line {a b c f1 f2 : ℂ}
    (h : ((b - a) / (c - a)).im ≠ 0)
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    (((a + b) / 2 - f1) / (b - a)).im ≠ 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (vertices_ne h).1.symm
  have hmid := midpoint_data hsum hprod
  let u := ((a + b) / 2 - f1) / (b - a)
  let v := ((a + b) / 2 - f2) / (b - a)
  have huv : u * v = -(1 : ℂ) / 12 := by
    dsimp [u, v]
    rw [div_mul_div_comm, hmid.1]
    field_simp [hba]
  change u.im ≠ 0
  intro huim
  have hu_ne : u ≠ 0 := by
    intro hu
    rw [hu, zero_mul] at huv
    norm_num at huv
  have hu_re : u.re ≠ 0 := by
    intro hre
    apply hu_ne
    apply Complex.ext
    · simpa using hre
    · simpa using huim
  have hvim : v.im = 0 := by
    have himul := congrArg Complex.im huv
    simp only [Complex.mul_im] at himul
    norm_num [huim] at himul
    exact himul.resolve_left hu_re
  have huvsum : u + v = ((a + b - 2 * c) / 3) / (b - a) := by
    dsimp [u, v]
    rw [← add_div, hmid.2]
  apply side_sum_im_ne h
  have him := congrArg Complex.im huvsum
  simpa [huim, hvim] using him.symm

lemma conj_partner {u v : ℂ} (hu : u ≠ 0)
    (huv : u * v = -(1 : ℂ) / 12) :
    (starRingEnd ℂ) v = -((1 / (12 * Complex.normSq u) : ℝ) : ℂ) * u := by
  have hv : v = (-(1 : ℂ) / 12) / u := by
    apply (eq_div_iff hu).2
    rwa [mul_comm]
  rw [hv, map_div₀, map_div₀, map_neg, map_one, map_ofNat]
  apply (div_eq_iff ((map_ne_zero (starRingEnd ℂ)).2 hu)).2
  rw [mul_assoc, mul_comm u ((starRingEnd ℂ) u), ← Complex.normSq_eq_conj_mul_self]
  push_cast
  field_simp [Complex.normSq_eq_zero.not.mpr hu]

lemma not_sameRay_aux {u : ℂ} (huim : u.im ≠ 0) {k t : ℝ}
    (hk : 0 < k) (ht : t ≠ 0) :
    ¬SameRay ℝ (u + (t : ℂ)) ((k : ℂ) * u - (t : ℂ)) := by
  have hx_ne : u + (t : ℂ) ≠ 0 := by
    intro hx
    apply huim
    have him := congrArg Complex.im hx
    simpa using him
  have hy_ne : (k : ℂ) * u - (t : ℂ) ≠ 0 := by
    intro hy
    have him := congrArg Complex.im hy
    have hki : k * u.im ≠ 0 := mul_ne_zero hk.ne' huim
    apply hki
    simpa [Complex.mul_im] using him
  intro hray
  obtain ⟨r, hr, heq⟩ := hray.exists_pos_right hx_ne hy_ne
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.smul_im,
    Complex.sub_im, sub_zero, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero, smul_eq_mul] at him
  have hrk : r * k = 1 := by
    have hzero : (1 - r * k) * u.im = 0 := by nlinarith [him]
    have : 1 - r * k = 0 := (mul_eq_zero.mp hzero).resolve_right huim
    linarith
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.ofReal_re, Complex.smul_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul] at hre
  have htzero : t = 0 := by
    rw [show r * (k * u.re - t) = (r * k) * u.re - r * t by ring, hrk] at hre
    nlinarith
  exact ht htzero

lemma normalized_strict {u v : ℂ}
    (huv : u * v = -(1 : ℂ) / 12) (huim : u.im ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    ‖u‖ + ‖v‖ < ‖u + (t : ℂ)‖ + ‖v + (t : ℂ)‖ := by
  have hu : u ≠ 0 := by
    intro hu
    subst u
    simp at huim
  let k : ℝ := 1 / (12 * Complex.normSq u)
  have hnormSq : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hconj : (starRingEnd ℂ) v = -(k : ℂ) * u := by
    simpa [k] using conj_partner hu huv
  have hvnorm : ‖v‖ = k * ‖u‖ := by
    calc
      ‖v‖ = ‖(starRingEnd ℂ) v‖ := (Complex.norm_conj v).symm
      _ = ‖-(k : ℂ) * u‖ := congrArg (fun z : ℂ => ‖z‖) hconj
      _ = k * ‖u‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have hvt : ‖v + (t : ℂ)‖ = ‖(k : ℂ) * u - (t : ℂ)‖ := by
    calc
      ‖v + (t : ℂ)‖ = ‖(starRingEnd ℂ) (v + (t : ℂ))‖ :=
        (Complex.norm_conj _).symm
      _ = ‖(starRingEnd ℂ) v + (t : ℂ)‖ := by
        rw [map_add, Complex.conj_ofReal]
      _ = ‖-(k : ℂ) * u + (t : ℂ)‖ := by rw [hconj]
      _ = ‖(k : ℂ) * u - (t : ℂ)‖ := by
        rw [show -(k : ℂ) * u + (t : ℂ) = -((k : ℂ) * u - (t : ℂ)) by ring,
          norm_neg]
  have htriangle := norm_add_lt_of_not_sameRay (not_sameRay_aux huim hk ht)
  calc
    ‖u‖ + ‖v‖ = (1 + k) * ‖u‖ := by rw [hvnorm]; ring
    _ = ‖((1 + k : ℝ) : ℂ) * u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + k)]
    _ = ‖(u + (t : ℂ)) + ((k : ℂ) * u - (t : ℂ))‖ := by
      congr 1
      push_cast
      ring
    _ < ‖u + (t : ℂ)‖ + ‖(k : ℂ) * u - (t : ℂ)‖ := htriangle
    _ = ‖u + (t : ℂ)‖ + ‖v + (t : ℂ)‖ := by rw [hvt]

lemma strict_side {a b c f1 f2 : ℂ}
    (h : ((b - a) / (c - a)).im ≠ 0)
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    ∀ t : ℝ, t ≠ 0 →
      ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ <
        ‖(a + b) / 2 + (t : ℂ) * (b - a) - f1‖ +
          ‖(a + b) / 2 + (t : ℂ) * (b - a) - f2‖ := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (vertices_ne h).1.symm
  have hmid := midpoint_data hsum hprod
  let u := ((a + b) / 2 - f1) / (b - a)
  let v := ((a + b) / 2 - f2) / (b - a)
  have huv : u * v = -(1 : ℂ) / 12 := by
    dsimp [u, v]
    rw [div_mul_div_comm, hmid.1]
    field_simp [hd]
  have huim : u.im ≠ 0 := by
    dsimp [u]
    exact focus_off_line h hsum hprod
  have hu0 : (b - a) * u = (a + b) / 2 - f1 := by
    dsimp [u]
    field_simp [hd]
  have hv0 : (b - a) * v = (a + b) / 2 - f2 := by
    dsimp [v]
    field_simp [hd]
  intro t ht
  have hut : (b - a) * (u + (t : ℂ)) =
    (a + b) / 2 + (t : ℂ) * (b - a) - f1 := by
    rw [mul_add, hu0]
    ring
  have hvt : (b - a) * (v + (t : ℂ)) =
    (a + b) / 2 + (t : ℂ) * (b - a) - f2 := by
    rw [mul_add, hv0]
    ring
  have hscaled := mul_lt_mul_of_pos_left (normalized_strict huv huim ht)
    (norm_pos_iff.mpr hd)
  calc
    ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ =
      ‖(b - a) * u‖ + ‖(b - a) * v‖ := by rw [hu0, hv0]
    _ = ‖b - a‖ * (‖u‖ + ‖v‖) := by rw [norm_mul, norm_mul]; ring
    _ < ‖b - a‖ * (‖u + (t : ℂ)‖ + ‖v + (t : ℂ)‖) := hscaled
    _ = ‖(b - a) * (u + (t : ℂ))‖ + ‖(b - a) * (v + (t : ℂ))‖ := by
      rw [norm_mul, norm_mul]
      ring
    _ = ‖(a + b) / 2 + (t : ℂ) * (b - a) - f1‖ +
      ‖(a + b) / 2 + (t : ℂ) * (b - a) - f2‖ := by rw [hut, hvt]

end Marden
