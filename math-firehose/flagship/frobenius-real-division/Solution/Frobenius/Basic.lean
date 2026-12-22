import Mathlib

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- Left multiplication by `a`, as an `ℝ`-linear endomorphism of `D`. -/
noncomputable def leftMul (a : D) : D →ₗ[ℝ] D := Algebra.lmul ℝ D a

/-- The trace of left multiplication. -/
noncomputable def traceForm : D →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ D).comp (Algebra.lmul ℝ D).toLinearMap

/-- `a` is pure imaginary: `a²` is a nonpositive real scalar. -/
def IsPure (a : D) : Prop := ∃ r : ℝ, r ≤ 0 ∧ a * a = algebraMap ℝ D r

end Frobenius
