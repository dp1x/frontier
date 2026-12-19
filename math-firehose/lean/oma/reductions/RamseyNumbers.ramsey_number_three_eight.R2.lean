import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# A 3-colorability reduction for the Ramsey number R(3, 8)

Credit: @bigdegenenergy
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R2

/-- Every 3-colorable graph on 28 vertices contains an independent 8-set. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 28), G.Colorable 3 → ¬ (Gᶜ).CliqueFree 8

/-- Every non-3-colorable graph on 28 vertices contains a triangle or an independent 8-set. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 28), ¬ G.Colorable 3 →
    ¬ G.CliqueFree 3 ∨ ¬ (Gᶜ).CliqueFree 8

/-- There is a 27-vertex graph with neither a triangle nor an independent 8-set. -/
def H3 : Prop :=
  ∃ G : SimpleGraph (Fin 27), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 8

/-- A largest color class has at least ten vertices, since `3 * 9 < 28`. -/
theorem h1_proved : H1 := by
  classical
  intro G hcolor
  rcases hcolor with ⟨c⟩
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun v : Fin 28 => c v) (n := 9) (by decide)
  have hlarge : 8 ≤ (Finset.univ.filter (fun v : Fin 28 => c v = i)).card := by
    omega
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hlarge
  have hclique : (Gᶜ).IsNClique 8 s := by
    refine ⟨?_, hcard⟩
    intro v hv w hw hne
    have hv' := (Finset.mem_filter.mp (hs hv)).2
    have hw' := (Finset.mem_filter.mp (hs hw)).2
    exact (G.compl_adj v w).mpr ⟨hne, fun ha => c.valid ha (hv'.trans hw'.symm)⟩
  exact hclique.not_cliqueFree

private theorem ramsey_mono {m n k l : ℕ} (hmn : m ≤ n)
    (hm : RamseyNumbers.IsGraphRamsey m k l) : RamseyNumbers.IsGraphRamsey n k l := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ j _ ih => exact RamseyNumbers.IsGraphRamsey.succ j k l ih

theorem main : H1 → H2 → H3 → type_of% @RamseyNumbers.ramsey_number_three_eight := by
  classical
  intro h1 h2 h3
  have h28 : RamseyNumbers.IsGraphRamsey 28 3 8 := by
    intro G hfree
    by_cases hc : G.Colorable 3
    · exact h1 G hc hfree.2
    · rcases h2 G hc with ht | hi
      · exact ht hfree.1
      · exact hi hfree.2
  have h27 : ¬ RamseyNumbers.IsGraphRamsey 27 3 8 := by
    intro h
    obtain ⟨G, hG⟩ := h3
    exact h G hG
  change SimpleGraph.classicalRamsey 3 8 = 28
  rw [RamseyNumbers.classicalRamsey_eq_sInf]
  let S : Set ℕ := {n | RamseyNumbers.IsGraphRamsey n 3 8}
  change sInf S = 28
  have hmem : 28 ∈ S := h28
  have hleast : sInf S ∈ S := Nat.sInf_mem ⟨28, hmem⟩
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra! hlt
  have hle : sInf S ≤ 27 := by omega
  exact h27 (ramsey_mono hle hleast)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R2
