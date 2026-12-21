import Solution.Frobenius.Trace

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- The inner product on the pure-imaginary subspace, `B a b = -(ab + ba)/2`. -/
noncomputable def B (a b : D) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, -(a * b + b * a) / 2 = algebraMap ℝ D r then Classical.choose h else 0

/-- F13 -/
theorem B_real {a b : D} (ha : IsPure a) (hb : IsPure b) :
    -(a * b + b * a) / 2 = algebraMap ℝ D (B a b) := by sorry

/-- F14 -/
theorem B_positive {a : D} (ha : IsPure a) (hne : a ≠ 0) : 0 < B a a := by sorry

/-- F16 -/
theorem exists_minimal_generating :
    ∃ W : Submodule ℝ D, W ≤ LinearMap.ker (traceForm (D := D)) ∧
      Algebra.adjoin ℝ (W : Set D) = ⊤ ∧
      ∀ W' : Submodule ℝ D, W' < W → Algebra.adjoin ℝ (W' : Set D) ≠ ⊤ := by sorry

/-- F17 -/
theorem exists_orthonormal_basis (W : Submodule ℝ D) (hW : W ≤ LinearMap.ker (traceForm (D := D))) :
    ∃ (k : ℕ) (e : Fin k → D),
      (∀ i, e i ∈ W) ∧
      LinearIndependent ℝ e ∧
      Submodule.span ℝ (Set.range e) = W ∧
      ∀ i j, B (e i) (e j) = if i = j then (1 : ℝ) else 0 := by sorry

/-- F18 -/
theorem orthonormal_mul_self {k : ℕ} {e : Fin k → D}
    (h : ∀ i j, B (e i) (e j) = if i = j then (1 : ℝ) else 0) (i : Fin k) :
    e i * e i = -1 := by sorry

/-- F19 -/
theorem orthonormal_anticommute {k : ℕ} {e : Fin k → D}
    (h : ∀ i j, B (e i) (e j) = if i = j then (1 : ℝ) else 0)
    {i j : Fin k} (hij : i ≠ j) : e i * e j = -(e j * e i) := by sorry

end Frobenius
