import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Continuous selection of smooth isometric embeddings

Source: https://mathoverflow.net/questions/368355/continuity-of-embeddings-and-systole-as-you-vary-a-metric
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The target dimension is chosen once for the smooth compact manifold. The
same selection must then work for every smooth Riemannian metric. Manifolds
are taken without boundary. For the metrizable smooth topologies, continuity
is expressed by preservation of sequences that converge uniformly with all
derivatives on compact chart subsets.

The source's first question about the systole has a direct answer, as
observed in its discussion. Uniform comparison of nearby metrics gives a
multiplicative comparison of lengths and hence of the infima over
non-nullhomotopic loops. The remaining question concerns the selection of
isometric embeddings.
-/

namespace OMA.S_mo_368355

open Bundle Filter Manifold Set
open scoped ContDiff Manifold

universe u

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def SmoothConvergesOn {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set (E n)) (f : ℕ → E n → V) (h : E n → V) : Prop :=
  ∀ k : ℕ, ∀ K ⊆ U, IsCompact K →
    TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j))
      (iteratedFDeriv ℝ k h) atTop K

section

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E d) M]
  [IsManifold (𝓡 d) ∞ M]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡 d) ∞ (E d) (TangentSpace (𝓡 d) (M := M))

def chartCoefficient (g : SmoothMetric (d := d) (M := M)) (p : M) (i j : Fin d)
    (z : E d) : ℝ :=
  let c := extChartAt (𝓡 d) p
  let D := mfderiv (𝓡 d) (𝓡 d) c.symm z
  g.inner (c.symm z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def MetricsConverge (g : ℕ → SmoothMetric (d := d) (M := M))
    (h : SmoothMetric (d := d) (M := M)) : Prop :=
  ∀ (p : M) (i j : Fin d),
    SmoothConvergesOn (extChartAt (𝓡 d) p).target
      (fun k => chartCoefficient (g k) p i j) (chartCoefficient h p i j)

def MapsConverge {n : ℕ} (f : ℕ → M → E n) (h : M → E n) : Prop :=
  ∀ p : M, let c := extChartAt (𝓡 d) p
    SmoothConvergesOn c.target (fun k => f k ∘ c.symm) (h ∘ c.symm)

def IsIsometricEmbedding {n : ℕ} (g : SmoothMetric (d := d) (M := M)) (f : M → E n) : Prop :=
  IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ f ∧
  ∀ (p : M) (v w : TangentSpace (𝓡 d) p),
    let D := mfderiv (𝓡 d) (𝓡 n) f p
    inner ℝ (D v) (D w) = g.inner p v w

end

theorem main :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (E d) M] [IsManifold (𝓡 d) ∞ M],
      ∃ (n : ℕ) (F : SmoothMetric (d := d) (M := M) → M → E n),
        (∀ g, IsIsometricEmbedding g (F g)) ∧
        ∀ g h, MetricsConverge g h → MapsConverge (d := d) (F ∘ g) (F h) := by
  sorry

end

end OMA.S_mo_368355
