import Solution.Frobenius.Quadratic

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- F02 -/
theorem trace_algebraMap (t : ℝ) :
    traceForm (algebraMap ℝ D t) = (Module.finrank ℝ D : ℝ) * t := by sorry

/-- F03 -/
theorem trace_surjective : Function.Surjective (traceForm (D := D)) := by sorry

/-- F08 -/
theorem quadratic_charpoly_pow (a : D) {p q : ℝ} (hpq : p ^ 2 < 4 * q)
    (ha : a * a = p • a - algebraMap ℝ D q) :
    ∃ k : ℕ, (leftMul a).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C p * Polynomial.X + Polynomial.C q) ^ k := by sorry

/-- F09 -/
theorem trace_eq_charpoly_coeff (a : D) :
    traceForm a = -((leftMul a).charpoly.coeff (Module.finrank ℝ D - 1)) := by sorry

/-- F10 -/
theorem isPure_iff_trace_eq_zero (a : D) : IsPure a ↔ traceForm a = 0 := by sorry

/-- F11 -/
theorem finrank_ker_trace :
    Module.finrank ℝ (LinearMap.ker (traceForm (D := D))) = Module.finrank ℝ D - 1 := by sorry

/-- F12 -/
theorem isCompl_real_ker :
    IsCompl (LinearMap.range (Algebra.linearMap ℝ D)) (LinearMap.ker (traceForm (D := D))) := by sorry

end Frobenius
