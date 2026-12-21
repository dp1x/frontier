import Solution.Frobenius.Basic

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- F01 -/
theorem finrank_pos : 0 < Module.finrank ℝ D := by sorry

/-- F04 -/
theorem charpoly_real_factorization (a : D) :
    ∀ p : Polynomial ℝ, p ∣ (leftMul a).charpoly → p.Monic → Irreducible p →
      p.natDegree = 1 ∨ p.natDegree = 2 := by sorry

/-- F05 -/
theorem aeval_charpoly (a : D) :
    Polynomial.aeval a (leftMul a).charpoly = 0 := by sorry

/-- F06 -/
theorem domain_factor {p q : Polynomial ℝ} (a : D)
    (h : Polynomial.aeval a (p * q) = 0) :
    Polynomial.aeval a p = 0 ∨ Polynomial.aeval a q = 0 := by sorry

/-- F07 -/
theorem real_or_quadratic (a : D) :
    (∃ t : ℝ, a = algebraMap ℝ D t) ∨
    ∃ p q : ℝ, p ^ 2 < 4 * q ∧ a * a = p • a - algebraMap ℝ D q := by sorry

end Frobenius
