import OMAReductions.R_wp_ryser_s_conjecture_R2_H2_R1

/-!
# Attempt at `OMA.R_wp_ryser_s_conjecture_R2_H2_R1.H2`

Status: **stopped**. The target is Ryser's conjecture in its residual case and
is an open problem for `r ≥ 4`; see `notes.md` for the back-translation and for
the argument that the target is equivalent to the full conjecture.

`H2` is a `def ... : Prop`, not a theorem, so the exact statement for this step
target is the proposition itself:

    theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2_H2_R1.H2 := by ...

(A literal `type_of% @OMA.R_wp_ryser_s_conjecture_R2_H2_R1.H2` is `Prop`.)

The lemma below proves the elementary branch in which the edge family is
already a matching. The residual case of `H2` -- the only hard part -- is not
touched, because it is exactly the open part.
-/

namespace OMA.wp_ryser_h2_attempt

/-- If `H` is a matching, the Ryser conclusion holds with `M = H`: the vertices
of one fixed part form a transversal, with at most one vertex per edge of `M`. -/
theorem matching_case {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    (part : V → Fin r) (H : Finset (Finset V))
    (hH : ∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i)
    (hdis : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) :
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card := by
  classical
  let i : Fin r := ⟨0, by omega⟩
  let cover : Finset V → Finset V := fun e => e.filter (fun v => part v = i)
  have hcover_card : ∀ e ∈ H, (cover e).card ≤ r - 1 := by
    intro e he
    obtain ⟨v, ⟨hv, hp⟩, huniq⟩ := hH e he i
    have hsingle : cover e = {v} := by
      ext x
      change x ∈ e.filter (fun y => part y = i) ↔ x ∈ ({v} : Finset V)
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hpx⟩
        exact huniq x ⟨hx, hpx⟩
      · rintro rfl
        exact ⟨hv, hp⟩
    rw [hsingle, Finset.card_singleton]
    omega
  refine ⟨H.biUnion cover, ?_, H, ?_, hdis, ?_⟩
  · intro e he
    obtain ⟨v, ⟨hv, hp⟩, -⟩ := hH e he i
    exact ⟨v, Finset.mem_inter.mpr
      ⟨hv, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hv, hp⟩⟩⟩⟩
  · intro x hx
    exact hx
  · exact (Finset.card_biUnion_le_card_mul H cover (r - 1) hcover_card).trans_eq
      (Nat.mul_comm _ _)

end OMA.wp_ryser_h2_attempt
