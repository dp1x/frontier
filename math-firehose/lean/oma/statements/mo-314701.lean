import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace OMA.S_mo_314701

open MeasureTheory Bundle
open scoped Manifold ContDiff Bundle

/-- A vector field on a smooth `n`-manifold is `C^∞` as a section of the tangent bundle. -/
def IsSmoothVectorField (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
    (fun x : M => (X x : TangentBundle (𝓡 n) M))

/-- The Riemann curvature operator `R(X, Y) Z = ∇_X(∇_Y Z) - ∇_Y(∇_X Z) - ∇_{[X, Y]} Z`. -/
noncomputable def riemannCurvature (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  cov (fun y : M => cov Z y (Y y)) x (X x) -
    cov (fun y : M => cov Z y (X y)) x (Y x) -
    cov Z x (VectorField.mlieBracket (𝓡 n) X Y x)

/-- A family `E` of `n` smooth vector fields whose values at `x` form an orthonormal basis of the
tangent space `T_x M` with respect to the Riemannian metric. -/
def IsSmoothOrthonormalFrameAt (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (x : M) (E : Fin n → (y : M) → TangentSpace (𝓡 n) y) : Prop :=
  (∀ i : Fin n, IsSmoothVectorField n (E i)) ∧
    ∀ i j : Fin n,
      @inner ℝ (TangentSpace (𝓡 n) x) _ (E i x) (E j x) = if i = j then 1 else 0

/-- The Ricci curvature quadratic form `Ric_x(V_x, V_x) = ∑_i ⟪R(E_i, V) V, E_i⟫_x` evaluated at
`x` in a smooth local orthonormal frame `E`. -/
noncomputable def ricciQuadratic (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (E : Fin n → (y : M) → TangentSpace (𝓡 n) y)
    (V : (y : M) → TangentSpace (𝓡 n) y) (x : M) : ℝ :=
  ∑ i : Fin n,
    @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov (E i) V V x) (E i x)

/-- The scalar curvature `scal(x) = ∑_j Ric_x(E_j(x), E_j(x))` evaluated at `x` in a smooth local
orthonormal frame `E`. -/
noncomputable def scalarCurvatureAt (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (E : Fin n → (y : M) → TangentSpace (𝓡 n) y) (x : M) : ℝ :=
  ∑ j : Fin n, ricciQuadratic n cov E (E j) x

/-- Pointwise nonnegative Ricci curvature `Ric ≥ 0` and scalar curvature lower bound `scal ≥ s₀`
with respect to the Levi-Civita connection of a smooth Riemannian `n`-manifold `M`. -/
def HasNonnegRicciAndScalarAtLeast (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (s₀ : ℝ) : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _),
    (cov.IsMetricCompatible ∧ cov.torsion = 0) ∧
    ∀ (x : M) (E : Fin n → (y : M) → TangentSpace (𝓡 n) y),
      IsSmoothOrthonormalFrameAt n x E →
        (∀ V : (y : M) → TangentSpace (𝓡 n) y,
          IsSmoothVectorField n V → 0 ≤ ricciQuadratic n cov E V x) ∧
        s₀ ≤ scalarCurvatureAt n cov E x

/-- The Riemannian volume measure on an `n`-dimensional Riemannian manifold `M`, characterized in
every atlas chart `e` by the density `√(det (g_{i j}))` with respect to Lebesgue measure. -/
def IsRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    μ s = ∫⁻ y in e '' s,
      ENNReal.ofReal (Real.sqrt ((Matrix.of fun i j : Fin n =>
        @inner ℝ (TangentSpace (𝓡 n) (e.symm y)) _
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single j 1))).det))

/-- Volume `2 π^((n + 1) / 2) / Γ((n + 1) / 2)` of the unit round `n`-sphere `S^n`. -/
noncomputable def unitSphereVolume (n : ℕ) : ℝ :=
  2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)

/-- MathOverflow 314701 (`Gabe K`): for every dimension `n ≥ 3`, there exists a closed (compact,
connected, boundaryless) smooth Riemannian `n`-manifold `(M, g)` with diameter at most `π`,
nonnegative Ricci curvature, scalar curvature at least `n (n - 1)`, and Riemannian volume strictly
greater than the volume of the unit round `n`-sphere `S^n`. -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n →
      ∃ (M : Type) (_ : MetricSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
        (_ : IsManifold (𝓡 n) ∞ M)
        (_ : CompactSpace M) (_ : ConnectedSpace M)
        (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
        (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : M → Type _))
        (_ : IsRiemannianManifold (𝓡 n) M)
        (_ : MeasurableSpace M) (_ : BorelSpace M)
        (μ : Measure M),
        IsRiemannianVolume n M μ ∧
        Metric.diam (Set.univ : Set M) ≤ Real.pi ∧
        HasNonnegRicciAndScalarAtLeast n M ((n : ℝ) * ((n : ℝ) - 1)) ∧
        unitSphereVolume n < (μ Set.univ).toReal := by
  sorry

end OMA.S_mo_314701
