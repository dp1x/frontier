import Mathlib

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- Left multiplication by `a`, as an `ℝ`-linear endomorphism of `D`. -/
noncomputable def leftMul (a : D) : D →ₗ[ℝ] D := Algebra.lmul ℝ D a

/-- The trace of left multiplication. The two linearity fields are wave-1 leaf
obligations (F02a/F02b), deliberately left as `sorry` stubs. -/
noncomputable def traceForm : D →ₗ[ℝ] ℝ where
  toFun a := LinearMap.trace ℝ D (leftMul a)
  map_add' a b := by sorry
  map_smul' c a := by sorry

/-- `a` is pure imaginary: `a²` is a nonpositive real scalar. -/
def IsPure (a : D) : Prop := ∃ r : ℝ, r ≤ 0 ∧ a * a = algebraMap ℝ D r

end Frobenius
