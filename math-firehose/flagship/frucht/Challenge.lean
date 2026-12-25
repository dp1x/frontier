import Mathlib

/-- **Frucht's theorem (1939).** Every finite group is isomorphic to the graph
    automorphism group of some finite simple graph. (Note: this is the 1939
    unrestricted simple-graph theorem, not the 1949 3-regular strengthening.) -/
theorem frucht_theorem.{u} (G : Type u) [Group G] [Finite G] :
    ∃ (V : Type u) (_ : Fintype V) (Γ : SimpleGraph V),
      Nonempty (G ≃* (Γ ≃g Γ)) := by
  sorry
