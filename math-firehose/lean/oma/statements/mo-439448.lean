import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# A genus bound for compact orientable leaves of a foliation

Source: https://mathoverflow.net/questions/439448/leaves-of-bounded-genus
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Local submersions with matching derivative kernels define the smooth
codimension-one foliation. A compact connected embedded integral surface
of its plane field is a whole leaf, by the local description in plaques.
A smooth nonvanishing top form is an orientation witness. For a compact
connected orientable surface the first rational Betti number is twice
the genus.
-/

namespace OMA.S_mo_439448

open AlgebraicTopology Manifold
open scoped ContDiff Manifold

universe u v

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure CodimensionOneFoliation (M : Type u) [TopologicalSpace M] [ChartedSpace (E 3) M] where
  domain : M → Set M
  isOpen_domain : ∀ p, IsOpen (domain p)
  mem_domain : ∀ p, p ∈ domain p
  transverse : M → M → ℝ
  smooth_transverse : ∀ p, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (transverse p) (domain p)
  submersion : ∀ p x, x ∈ domain p →
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (transverse p) x)
  same_kernel : ∀ p q x, x ∈ domain p → x ∈ domain q →
    ∀ w : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (transverse p) x w = 0 ↔
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (transverse q) x w = 0

def IsOrientableSurface (S : Type v) [TopologicalSpace S] [ChartedSpace (E 2) S] : Prop :=
  ∃ η : (x : S) → ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) x) ℝ (Fin 2),
    (∀ x, η x ≠ 0) ∧ ∀ x : S,
      let c := extChartAt (𝓡 2) x
      ContDiffOn ℝ ∞ (fun z =>
        let D := mfderiv (𝓡 2) (𝓡 2) c.symm z
        η (c.symm z) (fun i => D (EuclideanSpace.single i 1))) c.target

abbrev rationalFirstHomology (S : Type v) [TopologicalSpace S] : ModuleCat.{v} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{v} ℚ) 1).obj
    (ModuleCat.of ℚ (ULift.{v} ℚ))).obj (TopCat.of S)

def IsLeafEmbedding {M : Type u} [TopologicalSpace M] [ChartedSpace (E 3) M]
    (F : CodimensionOneFoliation M)
    {S : Type v} [TopologicalSpace S] [ChartedSpace (E 2) S] (i : S → M) : Prop :=
  IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i ∧
    ∀ x : S, ∀ w : TangentSpace (𝓡 2) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.transverse (i x)) (i x)
        (mfderiv (𝓡 2) (𝓡 3) i x w) = 0

theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (E 3) M] [IsManifold (𝓡 3) ∞ M]
      (F : CodimensionOneFoliation M),
      ∃ G : ℕ, 0 < G ∧
        ∀ (S : Type v) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
          [CompactSpace S] [ConnectedSpace S] [ChartedSpace (E 2) S] [IsManifold (𝓡 2) ∞ S]
          (i : S → M),
          IsOrientableSurface S → IsLeafEmbedding F i →
            Module.rank ℚ (rationalFirstHomology S) ≤ ((2 * G : ℕ) : Cardinal) := by
  sorry

end

end OMA.S_mo_439448
