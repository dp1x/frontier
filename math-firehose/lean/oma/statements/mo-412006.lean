import Mathlib

/-!
# Smooth isometric embeddings of Riemannian three-manifolds

Source: https://mathoverflow.net/questions/412006 (Ian Gershon Teixeira)
Credit: @destroy314

The concrete dimension question in the post concerns arbitrary smooth Riemannian
three-manifolds without boundary, including noncompact ones. In Nash's sense,
the embedding pulls the Euclidean inner product back to the given metric.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_412006

theorem main :
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3) : M → Type)),
      ∃ f : M → EuclideanSpace ℝ (Fin 7),
        Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 7) ∞ f ∧
        ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
          let df := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).toContinuousLinearMap.comp
            (mfderiv (𝓡 3) (𝓡 7) f x)
          inner ℝ (df v) (df w) = g.inner x v w := by
  sorry

end OMA.S_mo_412006
