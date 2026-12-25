import Solution.Frucht.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem frucht_theorem.{u} (G : Type u) [Group G] [Finite G] :
    ∃ (V : Type u) (_ : Fintype V) (Γ : SimpleGraph V),
      Nonempty (G ≃* (Γ ≃g Γ)) := by
  exact Frucht.frucht_theorem G
