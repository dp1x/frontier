import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Compact families of embedded minimal tori in a sphere–circle product

Source: https://mathoverflow.net/questions/376529/is-this-family-of-minimal-tori-compact
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Generic means residual in the smooth topology on the metrics of the
two-sphere. The compactness is smooth compactness of embedded tori as
submanifolds, expressed by taking a subsequence and choosing smooth
parametrizations that converge to an embedding of a torus in the same
family. The circle in the product has its standard unit metric.
-/

namespace OMA.S_mo_376529

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere := Metric.sphere (0 : E 3) 1
abbrev SurfaceCircleModel := (𝓡 2).prod (𝓡 1)
abbrev TorusModel := (𝓡 1).prod (𝓡 1)

local instance : Fact (Module.finrank ℝ (E 3) = 2 + 1) := ⟨by simp [E]⟩

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡 2) ∞ (E 2) (TangentSpace (𝓡 2) (M := Sphere))

def SmoothConvergesOn {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set (E n)) (f : ℕ → E n → V) (h : E n → V) : Prop :=
  ∀ k : ℕ, ∀ K ⊆ U, IsCompact K →
    TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j))
      (iteratedFDeriv ℝ k h) atTop K

def chartCoefficient (g : SmoothMetric) (p : Sphere) (i j : Fin 2)
    (z : E 2) : ℝ :=
  let c := extChartAt (𝓡 2) p
  let D := mfderiv (𝓡 2) (𝓡 2) c.symm z
  g.inner (c.symm z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def MetricsConverge (g : ℕ → SmoothMetric) (h : SmoothMetric) : Prop :=
  ∀ (p : Sphere) (i j : Fin 2),
    SmoothConvergesOn (extChartAt (𝓡 2) p).target
      (fun k => chartCoefficient (g k) p i j) (chartCoefficient h p i j)

def IsOpenDense (U : Set SmoothMetric) : Prop :=
  (∀ g ∈ U, ∀ seq, MetricsConverge seq g → ∀ᶠ j in atTop, seq j ∈ U) ∧
  ∀ g, ∃ seq : ℕ → SmoothMetric, MetricsConverge seq g ∧ ∀ j, seq j ∈ U

/-- The surface metric plus the circle metric induced from the complex plane. -/
def productInner (g : SmoothMetric) (p : Sphere × Circle)
    (v w : TangentSpace SurfaceCircleModel p) : ℝ :=
  let D := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2
  g.inner p.1 v.1 w.1 + @inner ℝ ℂ _ (D v.2) (D w.2)

def fromAngles (a : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp a.1, Circle.exp a.2)

/-- Integration over one period in each of the two angular coordinates. -/
def torusArea (g : SmoothMetric) (f : Circle × Circle → Sphere × Circle) : ℝ :=
  ∫ a in (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)),
    let p := f (fromAngles a)
    let D := mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a
    let v := D (1, 0)
    let w := D (0, 1)
    Real.sqrt (productInner g p v v * productInner g p w w - productInner g p v w ^ 2)

def IsMinimalTorus (g : SmoothMetric) (f : Circle × Circle → Sphere × Circle) : Prop :=
  IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ f ∧
    ∀ F : ℝ × (Circle × Circle) → Sphere × Circle,
      ContMDiff (𝓘(ℝ, ℝ).prod TorusModel) SurfaceCircleModel ∞ F →
      (∀ x, F (0, x) = f x) →
      HasDerivAt (fun t => torusArea g (fun x => F (t, x))) 0 0

def curveLength (g : SmoothMetric) (c : Circle → Sphere) : ℝ :=
  ∫ a in Icc (0 : ℝ) (2 * Real.pi),
    let p := c (Circle.exp a)
    let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (c ∘ Circle.exp) a (1 : ℝ)
    Real.sqrt (g.inner p v v)

/-- A simple closed geodesic, considered as an unparametrized curve. -/
def IsSimpleClosedGeodesic (g : SmoothMetric) (c : Circle → Sphere) : Prop :=
  IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c ∧
  ∀ C : ℝ × Circle → Sphere,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ C →
    (∀ x, C (0, x) = c x) →
    HasDerivAt (fun t => curveLength g (fun x => C (t, x))) 0 0

def InFamily (g : SmoothMetric) (c : Circle → Sphere) (n : ℕ)
    (f : Circle × Circle → Sphere × Circle) : Prop :=
  let X : Set (Sphere × Circle) := range f ∩ (range c ×ˢ univ)
  IsMinimalTorus g f ∧ Finite (ConnectedComponents X) ∧ Nat.card (ConnectedComponents X) = n

def ambientMap (f : Circle × Circle → Sphere × Circle) (a : ℝ × ℝ) : E 3 × ℂ :=
  let p := f (fromAngles a)
  (p.1, p.2)

def ToriConverge (f : ℕ → Circle × Circle → Sphere × Circle)
    (h : Circle × Circle → Sphere × Circle) : Prop :=
  ∀ k : ℕ, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (ambientMap (f j)))
    (iteratedFDeriv ℝ k (ambientMap h)) atTop
    (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))

def FamilyCompact (g : SmoothMetric) (c : Circle → Sphere) (n : ℕ) : Prop :=
  ∀ f : ℕ → Circle × Circle → Sphere × Circle, (∀ j, InFamily g c n (f j)) →
    ∃ (subseq : ℕ → ℕ) (h : Circle × Circle → Sphere × Circle)
      (f' : ℕ → Circle × Circle → Sphere × Circle),
      StrictMono subseq ∧ InFamily g c n h ∧
      (∀ j, InFamily g c n (f' j) ∧ range (f' j) = range (f (subseq j))) ∧
      ToriConverge f' h

theorem main :
    ∀ n : ℕ, ∃ U : ℕ → Set SmoothMetric, (∀ j, IsOpenDense (U j)) ∧
      ∀ g : SmoothMetric, (∀ j, g ∈ U j) →
      ∃ c : Circle → Sphere, IsSimpleClosedGeodesic g c ∧ FamilyCompact g c n := by
  sorry

end

end OMA.S_mo_376529
