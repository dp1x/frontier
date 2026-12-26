import Solution.CartanDieudonne.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem cartan_dieudonne
    {K : Type*} [Field K] [NeZero (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (g : V ≃ₗ[K] V) (hIso : ∀ x y : V, B (g x) (g y) = B x y) :
    ∃ l : List V, l.length ≤ Module.finrank K V ∧
      (∀ u ∈ l, B u u ≠ 0) ∧
      ∀ x : V, g x = l.foldr (fun u y => orthRefl B u y) x := by
  exact CartanDieudonne.cartan_dieudonne_aux (Module.finrank K V) rfl B hSymm hND g hIso
