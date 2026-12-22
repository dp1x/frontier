import Solution.Frobenius.Basic

namespace Frobenius

open Polynomial

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- F01: the real dimension of a finite-dimensional division algebra is positive. -/
theorem finrank_pos : 0 < Module.finrank ℝ D := Module.finrank_pos

/-- F04/F07 engine: every element of a finite-dimensional real division algebra has
degree at most two over `ℝ`. Indeed `AdjoinRoot (minpoly ℝ a)` is a finite algebraic
extension of `ℝ`, hence (as `ℂ` is algebraically closed of degree 2) at most
two-dimensional. -/
theorem minpoly_natDegree_le_two (a : D) : (minpoly ℝ a).natDegree ≤ 2 := by
  have hInt : IsIntegral ℝ a := Algebra.IsIntegral.isIntegral a
  have hm : (minpoly ℝ a).Monic := minpoly.monic hInt
  have hIrr : Irreducible (minpoly ℝ a) := minpoly.irreducible hInt
  haveI : Fact (Irreducible (minpoly ℝ a)) := ⟨hIrr⟩
  haveI : Module.Finite ℝ (AdjoinRoot (minpoly ℝ a)) := hm.finite_adjoinRoot
  have hfin : Module.finrank ℝ (AdjoinRoot (minpoly ℝ a)) = (minpoly ℝ a).natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hm.ne_zero)]
    rfl
  have halg : Algebra.IsAlgebraic ℝ (AdjoinRoot (minpoly ℝ a)) :=
    Algebra.IsAlgebraic.of_finite ℝ _
  rcases IsAlgClosed.nonempty_algEquiv_or_of_finrank_eq_two (F := ℝ) (F' := ℂ)
      (E := AdjoinRoot (minpoly ℝ a)) Complex.finrank_real_complex with h | h
  · have h1 : Module.finrank ℝ (AdjoinRoot (minpoly ℝ a)) = 1 := by
      have := h.some.toLinearEquiv.finrank_eq
      rwa [Module.finrank_self] at this
    omega
  · have h2 : Module.finrank ℝ (AdjoinRoot (minpoly ℝ a)) = 2 := by
      have := h.some.toLinearEquiv.finrank_eq
      rwa [Complex.finrank_real_complex] at this
    omega

/-- F07: every element is either a real scalar or satisfies an irreducible quadratic
relation `a² = p a - q` with negative discriminant. -/
theorem real_or_quadratic (a : D) :
    (∃ t : ℝ, a = algebraMap ℝ D t) ∨
      ∃ p q : ℝ, p ^ 2 < 4 * q ∧ a * a = p • a - algebraMap ℝ D q := by
  have hInt : IsIntegral ℝ a := Algebra.IsIntegral.isIntegral a
  have hm : (minpoly ℝ a).Monic := minpoly.monic hInt
  have hIrr : Irreducible (minpoly ℝ a) := minpoly.irreducible hInt
  have hdeg : (minpoly ℝ a).natDegree ≤ 2 := minpoly_natDegree_le_two a
  have hpos : 0 < (minpoly ℝ a).natDegree := minpoly.natDegree_pos hInt
  obtain h1 | h2 : (minpoly ℝ a).natDegree = 1 ∨ (minpoly ℝ a).natDegree = 2 := by omega
  · left
    have hm1 : minpoly ℝ a = X + C ((minpoly ℝ a).coeff 0) := by
      have hc1 : (minpoly ℝ a).coeff 1 = 1 := by
        have h := hm.leadingCoeff
        rwa [Polynomial.leadingCoeff, h1] at h
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one (p := minpoly ℝ a) (by omega)
      rwa [hc1, C_1, one_mul] at h
    refine ⟨-((minpoly ℝ a).coeff 0), ?_⟩
    have haev : Polynomial.aeval a (minpoly ℝ a) = 0 := minpoly.aeval ℝ a
    rw [hm1] at haev
    simp only [map_add, aeval_X, aeval_C] at haev
    simpa using eq_neg_of_add_eq_zero_left haev
  · right
    set b : ℝ := (minpoly ℝ a).coeff 1 with hb
    set c : ℝ := (minpoly ℝ a).coeff 0 with hc
    have hm2 : minpoly ℝ a = X ^ 2 + C b * X + C c := by
      ext n
      match n with
      | 0 => simp [c]
      | 1 => simp [b]
      | 2 =>
          have hc2 : (minpoly ℝ a).coeff 2 = 1 := by
            simpa [Polynomial.leadingCoeff, h2] using hm.leadingCoeff
          rw [hc2]
          simp
      | (k + 3) =>
          rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
    have haev : Polynomial.aeval a (minpoly ℝ a) = 0 := minpoly.aeval ℝ a
    rw [hm2] at haev
    simp only [map_add, map_mul, aeval_X, aeval_C, pow_two] at haev
    have hdisc : b ^ 2 - 4 * c < 0 := by
      by_contra hle
      push Not at hle
      have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hle
      set r : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 with hr
      have hr' : r ^ 2 + b * r + c = 0 := by
        rw [hr]
        field_simp
        nlinarith [hsq]
      have hroot : (minpoly ℝ a).IsRoot r := by
        simp [Polynomial.IsRoot, hm2, hr']
      have hdvd : (X - C r) ∣ minpoly ℝ a := Polynomial.dvd_iff_isRoot.mpr hroot
      rcases hIrr.dvd_iff.mp hdvd with hunit | hassoc
      · exact Polynomial.not_isUnit_X_sub_C r hunit
      · rcases hassoc with ⟨u, hu⟩
        have hnd := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hm.ne_zero (Units.isUnit u).ne_zero,
          Polynomial.natDegree_X_sub_C, h2] at hnd
        omega
    refine ⟨-b, c, by nlinarith, ?_⟩
    have h' : a * a = -(algebraMap ℝ D b * a) - algebraMap ℝ D c := by
      have h2' : a * a + algebraMap ℝ D b * a = -algebraMap ℝ D c :=
        eq_neg_of_add_eq_zero_left haev
      calc
        a * a = -algebraMap ℝ D c - algebraMap ℝ D b * a := eq_sub_iff_add_eq.mpr h2'
        _ = -(algebraMap ℝ D b * a) - algebraMap ℝ D c := by abel
    calc
      a * a = -(algebraMap ℝ D b * a) - algebraMap ℝ D c := h'
      _ = (-b) • a - algebraMap ℝ D c := by
            rw [Algebra.smul_def, map_neg, neg_mul]

end Frobenius
