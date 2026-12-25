import Mathlib

open scoped BigOperators

/-- The Steiner inellipse of triangle `(z₁, z₂, z₃)` with foci `f₁, f₂` and major-axis
    length `c > ‖f₁ - f₂‖`: the ellipse `{w : ℂ | ‖w - f₁‖ + ‖w - f₂‖ = c}` passes through
    all three side midpoints and is tangent to all three sides (every other point on each
    side line lies strictly outside the ellipse). -/
def IsSteinerInellipseFoci (z₁ z₂ z₃ f₁ f₂ : ℂ) : Prop :=
  ∃ c : ℝ, ‖f₁ - f₂‖ < c ∧
    let m₁ := (z₂ + z₃) / 2
    let m₂ := (z₃ + z₁) / 2
    let m₃ := (z₁ + z₂) / 2
    (‖m₁ - f₁‖ + ‖m₁ - f₂‖ = c) ∧
    (‖m₂ - f₁‖ + ‖m₂ - f₂‖ = c) ∧
    (‖m₃ - f₁‖ + ‖m₃ - f₂‖ = c) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₁ + t • (z₂ - z₃) - f₁‖ + ‖m₁ + t • (z₂ - z₃) - f₂‖) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₂ + t • (z₃ - z₁) - f₁‖ + ‖m₂ + t • (z₃ - z₁) - f₂‖) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₃ + t • (z₁ - z₂) - f₁‖ + ‖m₃ + t • (z₁ - z₂) - f₂‖)

namespace Marden

lemma vertices_ne {a b c : ℂ} (h : ((b - a) / (c - a)).im ≠ 0) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  have hab : a ≠ b := by
    intro hab
    subst b
    simp at h
  have hca : c ≠ a := by
    intro hca
    subst c
    simp at h
  have hbc : b ≠ c := by
    intro hbc
    subst c
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    simp [hba] at h
  exact ⟨hab, hbc, hca⟩

lemma area_ne_of_im_div_ne {z w : ℂ} (h : (z / w).im ≠ 0) :
    z.im * w.re - z.re * w.im ≠ 0 := by
  intro harea
  apply h
  rw [Complex.div_im, ← sub_div, harea, zero_div]

lemma im_div_ne_of_area_ne {z w : ℂ}
    (h : z.im * w.re - z.re * w.im ≠ 0) : (z / w).im ≠ 0 := by
  intro him
  rw [Complex.div_im, ← sub_div] at him
  obtain harea | hw := div_eq_zero_iff.mp him
  · exact h harea
  · apply h
    rw [Complex.normSq_eq_zero.mp hw]
    simp

lemma area_cyclic (a b c : ℂ) :
    (c - b).im * (a - b).re - (c - b).re * (a - b).im =
      (b - a).im * (c - a).re - (b - a).re * (c - a).im ∧
    (a - c).im * (b - c).re - (a - c).re * (b - c).im =
      (b - a).im * (c - a).re - (b - a).re * (c - a).im := by
  constructor <;> simp only [Complex.sub_re, Complex.sub_im] <;> ring

lemma cyclic_nondegenerate {a b c : ℂ}
    (h : ((b - a) / (c - a)).im ≠ 0) :
    ((c - b) / (a - b)).im ≠ 0 ∧ ((a - c) / (b - c)).im ≠ 0 := by
  have harea := area_ne_of_im_div_ne h
  constructor
  · apply im_div_ne_of_area_ne
    rwa [(area_cyclic a b c).1]
  · apply im_div_ne_of_area_ne
    rwa [(area_cyclic a b c).2]

lemma derivative_poly (a b c : ℂ) :
    Polynomial.derivative
      ((Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c)) =
      Polynomial.C 3 * Polynomial.X ^ 2 -
        Polynomial.C (2 * (a + b + c)) * Polynomial.X +
        Polynomial.C (a * b + b * c + c * a) := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C]
  simp only [map_add, map_mul, map_ofNat]
  ring

lemma critical_points (a b c : ℂ) :
    ∃ f1 f2 : ℂ,
      Polynomial.roots (Polynomial.derivative
        ((Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c))) = {f1, f2} ∧
      f1 + f2 = 2 * (a + b + c) / 3 ∧
      f1 * f2 = (a * b + b * c + c * a) / 3 := by
  let p := Polynomial.derivative
    ((Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c))
  have hp : p = Polynomial.C 3 * Polynomial.X ^ 2 +
    Polynomial.C (-(2 * (a + b + c))) * Polynomial.X +
    Polynomial.C (a * b + b * c + c * a) := by
    dsimp [p]
    rw [derivative_poly]
    simp only [map_neg, map_mul, map_add, map_ofNat]
    ring
  have hdegree : p.natDegree = 2 := by
    rw [hp]
    compute_degree <;> norm_num
  have hcard : p.roots.card = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdegree]
  obtain ⟨f1, f2, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hvieta := (Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero'
    (R := ℂ) (a := 3) (b := -(2 * (a + b + c)))
    (c := a * b + b * c + c * a) (x1 := f1) (x2 := f2) (by norm_num)).mp
    (hp ▸ hroots)
  refine ⟨f1, f2, hroots, ?_, hvieta.2⟩
  convert hvieta.1 using 1
  ring

lemma critical_points_factor (a b c : ℂ) :
    ∃ f1 f2 : ℂ,
      Polynomial.derivative
        ((Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c)) =
        Polynomial.C 3 * (Polynomial.X - Polynomial.C f1) *
          (Polynomial.X - Polynomial.C f2) ∧
      f1 + f2 = 2 * (a + b + c) / 3 ∧
      f1 * f2 = (a * b + b * c + c * a) / 3 := by
  obtain ⟨f1, f2, _hroots, hsum, hprod⟩ := critical_points a b c
  refine ⟨f1, f2, ?_, hsum, hprod⟩
  have hsum' : 2 * (a + b + c) = 3 * (f1 + f2) := by
    rw [hsum]
    ring
  have hprod' : a * b + b * c + c * a = 3 * (f1 * f2) := by
    rw [hprod]
    ring
  rw [derivative_poly, hsum', hprod']
  simp only [map_mul, map_add, map_neg, map_ofNat]
  ring

lemma midpoint_data {a b c f1 f2 : ℂ}
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    ((a + b) / 2 - f1) * ((a + b) / 2 - f2) = -(b - a) ^ 2 / 12 ∧
      ((a + b) / 2 - f1) + ((a + b) / 2 - f2) = (a + b - 2 * c) / 3 := by
  constructor
  · calc
      ((a + b) / 2 - f1) * ((a + b) / 2 - f2) =
        ((a + b) / 2) ^ 2 - (a + b) / 2 * (f1 + f2) + f1 * f2 := by ring
      _ = -(b - a) ^ 2 / 12 := by rw [hsum, hprod]; ring
  · rw [show ((a + b) / 2 - f1) + ((a + b) / 2 - f2) =
      a + b - (f1 + f2) by ring, hsum]
    ring

lemma distance_sum_sq (u v : ℂ) :
    (‖u‖ + ‖v‖) ^ 2 =
      (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) / 2 + 2 * ‖u * v‖ := by
  rw [parallelogram_law_with_norm ℂ, norm_mul]
  ring

lemma symmetric_midpoint_norm (a b c : ℂ) :
    ‖a + b - 2 * c‖ ^ 2 / 18 + ‖b - a‖ ^ 2 / 6 =
      ‖b + c - 2 * a‖ ^ 2 / 18 + ‖c - b‖ ^ 2 / 6 ∧
    ‖a + b - 2 * c‖ ^ 2 / 18 + ‖b - a‖ ^ 2 / 6 =
      ‖c + a - 2 * b‖ ^ 2 / 18 + ‖a - c‖ ^ 2 / 6 := by
  constructor
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
    ring
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
    ring

lemma midpoint_sum_sq {a b c f1 f2 : ℂ}
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    (‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖) ^ 2 =
      ‖a + b - 2 * c‖ ^ 2 / 18 + ‖f2 - f1‖ ^ 2 / 2 + ‖b - a‖ ^ 2 / 6 := by
  have hmid := midpoint_data hsum hprod
  have hdiff : ((a + b) / 2 - f1) - ((a + b) / 2 - f2) = f2 - f1 := by ring
  calc
    (‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖) ^ 2 =
      (‖((a + b) / 2 - f1) + ((a + b) / 2 - f2)‖ ^ 2 +
        ‖((a + b) / 2 - f1) - ((a + b) / 2 - f2)‖ ^ 2) / 2 +
        2 * ‖((a + b) / 2 - f1) * ((a + b) / 2 - f2)‖ :=
      distance_sum_sq _ _
    _ = ‖a + b - 2 * c‖ ^ 2 / 18 + ‖f2 - f1‖ ^ 2 / 2 +
      ‖b - a‖ ^ 2 / 6 := by
      rw [hmid.2, hdiff, hmid.1]
      simp only [norm_div, norm_neg, norm_pow]
      norm_num
      ring

lemma midpoint_sums {a b c f1 f2 : ℂ}
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ =
      ‖(b + c) / 2 - f1‖ + ‖(b + c) / 2 - f2‖ ∧
    ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ =
      ‖(c + a) / 2 - f1‖ + ‖(c + a) / 2 - f2‖ := by
  have hsum_bc : f1 + f2 = 2 * (b + c + a) / 3 := by rw [hsum]; ring
  have hprod_bc : f1 * f2 = (b * c + c * a + a * b) / 3 := by rw [hprod]; ring
  have hsum_ca : f1 + f2 = 2 * (c + a + b) / 3 := by rw [hsum]; ring
  have hprod_ca : f1 * f2 = (c * a + a * b + b * c) / 3 := by rw [hprod]; ring
  have hab := midpoint_sum_sq hsum hprod
  have hbc := midpoint_sum_sq hsum_bc hprod_bc
  have hca := midpoint_sum_sq hsum_ca hprod_ca
  constructor
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [hab, hbc]
    nlinarith [(symmetric_midpoint_norm a b c).1]
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [hab, hca]
    nlinarith [(symmetric_midpoint_norm a b c).2]

end Marden
