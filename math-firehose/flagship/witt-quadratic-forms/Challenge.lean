import Mathlib

/-- **Witt's extension theorem.**  Let `B` be a symmetric, nondegenerate bilinear form on a
finite-dimensional vector space `V` over a field `K` in which `2 ≠ 0`.  If `f : W₁ ≃ₗ[K] W₂` is a
linear equivalence between two subspaces of `V` that preserves `B`, then `f` extends to an
isometry `g : V ≃ₗ[K] V` of the whole space: `B (g x) (g y) = B x y` for all `x y : V`, and
`g x = f x` for every `x : W₁`.

No nondegeneracy hypothesis on `W₁` (or `W₂`) is needed: the theorem covers totally isotropic
and degenerate subspaces as well. -/
theorem witt_extension
    {K : Type*} [Field K] [NeZero (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (W₁ W₂ : Submodule K V) (f : W₁ ≃ₗ[K] W₂)
    (hIso : ∀ x y : W₁, B (f x) (f y) = B x y) :
    ∃ g : V ≃ₗ[K] V, (∀ x y : V, B (g x) (g y) = B x y) ∧
      (∀ x : W₁, g x = f x) := by
  sorry
