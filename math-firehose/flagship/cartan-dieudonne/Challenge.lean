import Mathlib

/-- Orthogonal reflection across the hyperplane orthogonal to an anisotropic vector `u`. -/
noncomputable def orthRefl {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (u : V) : V →ₗ[K] V :=
  LinearMap.id - (2 / B u u) • (B.flip u).smulRight u

/-- **Cartan–Dieudonné theorem (1938).** Every isometry of an `n`-dimensional nondegenerate
    symmetric bilinear space over a field of characteristic `≠ 2` is a product of at most
    `n` orthogonal reflections. (Note: `NeZero (2 : K)` excludes the unique exceptional
    4-dimensional case over `𝔽₂`.) -/
theorem cartan_dieudonne
    {K : Type*} [Field K] [NeZero (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (g : V ≃ₗ[K] V) (hIso : ∀ x y : V, B (g x) (g y) = B x y) :
    ∃ l : List V, l.length ≤ Module.finrank K V ∧
      (∀ u ∈ l, B u u ≠ 0) ∧
      ∀ x : V, g x = l.foldr (fun u y => orthRefl B u y) x := by
  sorry
