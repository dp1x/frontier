import Mathlib

/-!
# Prescribing the differential of a global real analytic function

Source: https://mathoverflow.net/questions/499165
Credit: @Genshin-Gamer1

We use the usual convention that a real analytic manifold is Hausdorff and
second countable, with charts in a finite-dimensional real vector space.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_499165

/-- Every cotangent vector at a point of a real analytic manifold is the
differential at that point of a globally defined real analytic function. -/
theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ω M]
      (m₀ : M) (ξ : TangentSpace 𝓘(ℝ, E) m₀ →L[ℝ] ℝ),
      ∃ θ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ω θ ∧ mvfderiv 𝓘(ℝ, E) θ m₀ = ξ := by
  sorry

end OMA.S_mo_499165
