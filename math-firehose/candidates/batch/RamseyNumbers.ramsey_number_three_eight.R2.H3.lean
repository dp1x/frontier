import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R2

/-!
# H3 for R(3,8): an explicit (3,8)-Ramsey graph on 27 vertices

We exhibit a graph `G` on `Fin 27` with no triangle and no independent 8-set,
i.e. `G` and `Gᶜ` are 3- and 8-clique-free.  `G` is given by its neighbour
lists (92 edges, degrees 6 and 7).

Both properties are checked by kernel computation:

* no triangle: `decide` over all triples (`triangle_free`);
* no independent 8-set: `maxIndep` is an exhaustive search whose result is
  bounded below the true independence number by the proved lemma
  `maxIndep_sound`; on `G` it evaluates to `7` (`maxIndep_value`), so no
  independent 8-set exists.

The witness was found by simulated annealing and verified exhaustively in
Python (all 2925 triples and all 2220075 8-subsets are checked).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R2

/-- Neighbour lists of the witness graph on `Fin 27`. -/
def nbrs (i : Fin 27) : Finset (Fin 27) :=
  match i.val with
  | 0 => {1, 3, 11, 14, 16, 25, 26}
  | 1 => {0, 2, 10, 13, 21, 22, 24}
  | 2 => {1, 8, 17, 18, 20, 25, 26}
  | 3 => {0, 4, 8, 15, 17, 19, 23}
  | 4 => {3, 6, 10, 13, 20, 24, 25}
  | 5 => {9, 10, 15, 17, 25, 26}
  | 6 => {4, 7, 9, 15, 17, 21, 26}
  | 7 => {6, 8, 13, 14, 22, 23, 25}
  | 8 => {2, 3, 7, 9, 10, 16, 24}
  | 9 => {5, 6, 8, 11, 13, 20}
  | 10 => {1, 4, 5, 8, 12, 18}
  | 11 => {0, 9, 12, 17, 18, 22, 24}
  | 12 => {10, 11, 13, 15, 20, 21, 26}
  | 13 => {1, 4, 7, 9, 12, 16, 19}
  | 14 => {0, 7, 17, 19, 20, 24}
  | 15 => {3, 5, 6, 12, 18, 22, 24}
  | 16 => {0, 8, 13, 17, 18, 21, 22}
  | 17 => {2, 3, 5, 6, 11, 14, 16}
  | 18 => {2, 10, 11, 15, 16, 19, 23}
  | 19 => {3, 13, 14, 18, 21, 22, 26}
  | 20 => {2, 4, 9, 12, 14, 22, 23}
  | 21 => {1, 6, 12, 16, 19, 23, 25}
  | 22 => {1, 7, 11, 15, 16, 19, 20}
  | 23 => {3, 7, 18, 20, 21, 24, 26}
  | 24 => {1, 4, 8, 11, 14, 15, 23}
  | 25 => {0, 2, 4, 5, 7, 21}
  | 26 => {0, 2, 5, 6, 12, 19, 23}
  | _ => ∅

/-- Boolean adjacency test for the witness graph. -/
def adjB (i j : Fin 27) : Bool := if j ∈ nbrs i then true else false

lemma adjB_iff (i j : Fin 27) : adjB i j = true ↔ j ∈ nbrs i := by
  by_cases h : j ∈ nbrs i <;> simp [adjB, h]

/-- The witness graph: triangle-free on 27 vertices with no independent 8-set. -/
def G : SimpleGraph (Fin 27) :=
  SimpleGraph.mk' ⟨adjB, ⟨by decide, by decide⟩⟩

/-- Size of a largest independent set of the induced subgraph on `vs`, by
exhaustive search; `fuel` bounds `vs.length`. -/
def maxIndep (adj : Fin 27 → Fin 27 → Bool) : ℕ → List (Fin 27) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | f + 1, v :: rest =>
      max (maxIndep adj f rest) (1 + maxIndep adj f (rest.filter fun w => !adj v w))

/-- Every independent subset of `vs` has at most `maxIndep adjB fuel vs`
elements. -/
lemma maxIndep_sound :
    ∀ (fuel : ℕ) (vs : List (Fin 27)), vs.length ≤ fuel →
      ∀ I : Finset (Fin 27), (∀ x ∈ I, x ∈ vs) → G.IsIndepSet I →
        I.card ≤ maxIndep adjB fuel vs := by
  intro fuel
  induction fuel with
  | zero =>
      intro vs hlen I hsub hI
      cases vs with
      | nil =>
          have h0 : I.card ≤ (∅ : Finset (Fin 27)).card :=
            Finset.card_le_card fun x hx => by simpa using hsub x hx
          simpa [maxIndep] using h0
      | cons v rest =>
          simp only [List.length_cons] at hlen
          exact absurd hlen (by omega)
  | succ f ih =>
      intro vs hlen I hsub hI
      cases vs with
      | nil =>
          have h0 : I.card ≤ (∅ : Finset (Fin 27)).card :=
            Finset.card_le_card fun x hx => by simpa using hsub x hx
          simpa [maxIndep] using h0
      | cons v rest =>
          have hlen' : rest.length ≤ f := by
            simp only [List.length_cons] at hlen
            omega
          by_cases hv : v ∈ I
          · have hsub' : ∀ x ∈ I.erase v, x ∈ rest.filter fun w => !adjB v w := by
              intro x hx
              obtain ⟨hxv, hxI⟩ := Finset.mem_erase.mp hx
              have hxrest : x ∈ rest := by
                have h := hsub x hxI
                rw [List.mem_cons] at h
                rcases h with h | h
                · exact absurd h hxv
                · exact h
              have hnot : ¬ G.Adj v x := hI hv hxI (Ne.symm hxv)
              have hfalse : adjB v x = false := by
                cases h : adjB v x with
                | false => rfl
                | true => exact absurd h hnot
              rw [List.mem_filter]
              exact ⟨hxrest, by simp [hfalse]⟩
            have hI' : G.IsIndepSet (I.erase v) := by
              intro x hx y hy hxy
              exact hI (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 hxy
            have hlen'' : (rest.filter fun w => !adjB v w).length ≤ f :=
              (List.length_filter_le _ _).trans hlen'
            have hrec := ih (rest.filter fun w => !adjB v w) hlen'' (I.erase v) hsub' hI'
            have hcard : I.card = (I.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
            simp only [maxIndep]
            calc I.card = (I.erase v).card + 1 := hcard
              _ ≤ maxIndep adjB f (rest.filter fun w => !adjB v w) + 1 :=
                  Nat.add_le_add_right hrec 1
              _ = 1 + maxIndep adjB f (rest.filter fun w => !adjB v w) := Nat.add_comm _ _
              _ ≤ max (maxIndep adjB f rest)
                    (1 + maxIndep adjB f (rest.filter fun w => !adjB v w)) := le_max_right _ _
          · have hsub' : ∀ x ∈ I, x ∈ rest := by
              intro x hx
              have h := hsub x hx
              rw [List.mem_cons] at h
              rcases h with h | h
              · exact absurd (h.symm ▸ hx) hv
              · exact h
            have hrec := ih rest hlen' I hsub' hI
            simp only [maxIndep]
            exact le_trans hrec (le_max_left _ _)

-- No triangle in the witness graph (2925 triples checked by the kernel).
set_option maxHeartbeats 4000000 in
lemma triangle_free :
    ∀ a b c : Fin 27, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  haveI : DecidableRel G.Adj := fun a b => decidable_of_iff (adjB a b = true) Iff.rfl
  decide

-- The exhaustive search finds no independent set larger than 7.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma maxIndep_value : maxIndep adjB 27 (List.finRange 27) = 7 := by decide

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R2

open OMA.R_RamseyNumbers_ramsey_number_three_eight_R2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R2.H3 := by
  have hmem : ∀ x : Fin 27, x ∈ List.finRange 27 := by decide
  have hbound : ∀ I : Finset (Fin 27), G.IsIndepSet I → I.card ≤ 7 := by
    intro I hI
    have h := maxIndep_sound 27 (List.finRange 27) (by decide) I (fun x _ => hmem x) hI
    rwa [maxIndep_value] at h
  refine ⟨G, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact triangle_free a b c ⟨hab, hac, hbc⟩
  · rw [SimpleGraph.cliqueFree_compl]
    intro t ht
    have h := hbound t ht.isIndepSet
    have hcard : t.card = 8 := ht.card_eq
    omega
