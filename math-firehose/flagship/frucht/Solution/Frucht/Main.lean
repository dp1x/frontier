import Mathlib
import Solution.Frucht.Aut

open scoped BigOperators

namespace Frucht

theorem frucht_theorem.{u} (G : Type u) [Group G] [Finite G] :
    ∃ (V : Type u) (_ : Fintype V) (Γ : SimpleGraph V),
      Nonempty (G ≃* (Γ ≃g Γ)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let N := Fintype.card G
  by_cases hN1 : N = 1
  · have hcardle : Fintype.card G ≤ 1 := by omega
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hcardle
    have : Subsingleton ((⊥ : SimpleGraph G) ≃g (⊥ : SimpleGraph G)) :=
      ⟨fun f g => by
        apply RelIso.ext
        intro x
        exact Subsingleton.elim (f x) (g x)⟩
    let f : G →* ((⊥ : SimpleGraph G) ≃g (⊥ : SimpleGraph G)) :=
      { toFun := fun _ => 1
        map_one' := rfl
        map_mul' := fun _ _ => Subsingleton.elim _ _ }
    refine ⟨G, inferInstance, (⊥ : SimpleGraph G), ⟨MulEquiv.ofBijective f ?_⟩⟩
    refine ⟨?_, ?_⟩
    · intro a b _
      exact Subsingleton.elim a b
    · intro y
      exact ⟨1, Subsingleton.elim _ _⟩
  · have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
    have hN2 : 2 ≤ N := by omega
    let e : G ≃ Fin N := Fintype.equivFin G
    refine ⟨G ⊕ (G × Fin N), inferInstance, fruchtGraph N e,
      ⟨fruchtMulEquiv N e hN2⟩⟩

end Frucht
