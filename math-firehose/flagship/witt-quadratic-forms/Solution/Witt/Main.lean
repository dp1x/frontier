import Solution.Witt.Extension

/-!
# Witt's extension theorem (final statement)

`Witt.witt_extension_aux` extends an isometric embedding of a subspace; the challenge statement
is the special case of an isometry between subspaces, encoded as a linear equivalence
`f : W₁ ≃ₗ[K] W₂`.
-/

open LinearMap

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
  let hσ : W₁ →ₗ[K] V := W₂.subtype ∘ₗ f.toLinearMap
  have hσ_apply : ∀ x : W₁, hσ x = f x := fun _ => rfl
  have hinj : Function.Injective hσ := by
    intro a b hab
    exact f.injective (Subtype.ext hab)
  obtain ⟨g, hg, hgU⟩ := Witt.witt_extension_aux hND hSymm W₁ hσ hinj
    (fun x y => hIso x y)
  exact ⟨g, hg, fun x => by rw [hgU x, hσ_apply]⟩
