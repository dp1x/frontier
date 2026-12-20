import OMAReductions.R_wp_ryser_s_conjecture_R2

/-
A matching that meets every hyperedge gives a cover by taking its union.
We save one vertex on each matching edge if either one vertex can be
erased without losing any of the intersections, or two vertices can be
replaced by one common vertex of the other edges through them. In rank
at least three the matching edge itself still has a vertex after two
deletions. Taking the union of the local covers gives the required bound.

The two-deletion argument for one edge in the intersecting case appears
in Francetić, Herke, McKay and Wanless, "On Ryser's conjecture for linear
intersecting multipartite hypergraphs", Section 2,
https://doi.org/10.1016/j.ejc.2016.10.004.
-/

namespace OMA.R_wp_ryser_s_conjecture_R2_H2_R1

private def CanShrink {V : Type} (H : Finset (Finset V)) (e : Finset V) : Prop :=
  (∃ a ∈ e, ∀ f ∈ H, f ≠ e → a ∈ f → ∃ w ∈ f, w ∈ e ∧ w ≠ a) ∨
  (∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ ∃ c : V,
    ∀ f ∈ H, f ≠ e → (a ∈ f ∨ b ∈ f) → c ∈ f)

private theorem uniform_card {V : Type} [Fintype V] {r : ℕ} (part : V → Fin r)
    (e : Finset V) (h : ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) : e.card = r := by
  have hBij : Function.Bijective (fun v : e => part v) := by
    constructor
    · intro a b hab
      obtain ⟨v, _, huniq⟩ := h (part a)
      exact Subtype.ext ((huniq a.1 ⟨a.2, rfl⟩).trans (huniq b.1 ⟨b.2, hab.symm⟩).symm)
    · intro i
      obtain ⟨v, ⟨hv, hi⟩, _⟩ := h i
      exact ⟨⟨v, hv⟩, hi⟩
  simpa using Fintype.card_congr (Equiv.ofBijective _ hBij)

private theorem shrink_edge {V : Type} [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    (H : Finset (Finset V)) (e : Finset V) (he : e.card = r) (hs : CanShrink H e) :
    ∃ B : Finset V, B.card ≤ r - 1 ∧
      ∀ f ∈ H, (f ∩ e).Nonempty → (f ∩ B).Nonempty := by
  classical
  unfold CanShrink at hs
  rcases hs with ⟨a, ha, hErase⟩ | ⟨a, ha, b, hb, hab, c, hReplace⟩
  · refine ⟨e.erase a, by simp [Finset.card_erase_of_mem ha, he], ?_⟩
    intro f hf hfe
    by_cases h : f = e
    · subst f
      have hpos : 0 < (e.erase a).card := by
        rw [Finset.card_erase_of_mem ha, he]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2, hx⟩⟩
    · obtain ⟨x, hx⟩ := hfe
      obtain ⟨hxf, hxe⟩ := Finset.mem_inter.mp hx
      by_cases hxa : x = a
      · subst x
        obtain ⟨w, hwf, hwe, hwa⟩ := hErase f hf h hxf
        exact ⟨w, Finset.mem_inter.mpr ⟨hwf, Finset.mem_erase.mpr ⟨hwa, hwe⟩⟩⟩
      · exact ⟨x, Finset.mem_inter.mpr ⟨hxf, Finset.mem_erase.mpr ⟨hxa, hxe⟩⟩⟩
  · let B := (e.erase a).erase b
    have hb' : b ∈ e.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hB : B.card = r - 2 := by
      change ((e.erase a).erase b).card = r - 2
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, he] <;> omega
    refine ⟨insert c B, (Finset.card_insert_le _ _).trans (by rw [hB]; omega), ?_⟩
    intro f hf hfe
    by_cases h : f = e
    · subst f
      have hpos : 0 < B.card := by rw [hB]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hxe : x ∈ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      exact ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_insert.mpr (Or.inr hx)⟩⟩
    · obtain ⟨x, hx⟩ := hfe
      obtain ⟨hxf, hxe⟩ := Finset.mem_inter.mp hx
      by_cases hxab : x = a ∨ x = b
      · have habf : a ∈ f ∨ b ∈ f := by
          rcases hxab with rfl | rfl
          · exact Or.inl hxf
          · exact Or.inr hxf
        exact ⟨c, Finset.mem_inter.mpr ⟨hReplace f hf h habf, Finset.mem_insert_self _ _⟩⟩
      · have hxB : x ∈ B := Finset.mem_erase.mpr ⟨fun h => hxab (Or.inr h),
          Finset.mem_erase.mpr ⟨fun h => hxab (Or.inl h), hxe⟩⟩
        exact ⟨x, Finset.mem_inter.mpr ⟨hxf, Finset.mem_insert.mpr (Or.inr hxB)⟩⟩

private theorem cover_from_matching {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 3 ≤ r) (part : V → Fin r) (H M : Finset (Finset V))
    (hH : ∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i)
    (hMH : M ⊆ H) (hDis : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)
    (hMax : ∀ f ∈ H, ∃ e ∈ M, (f ∩ e).Nonempty)
    (hShrink : ∀ e ∈ M, CanShrink H e) :
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card := by
  classical
  have hLocal (e : Finset V) (hm : e ∈ M) :=
    shrink_edge hr H e (uniform_card part e (hH e (hMH hm))) (hShrink e hm)
  let cover (e : Finset V) : Finset V := if hm : e ∈ M then Classical.choose (hLocal e hm) else ∅
  have hCover (e : Finset V) (hm : e ∈ M) : (cover e).card ≤ r - 1 ∧
      ∀ f ∈ H, (f ∩ e).Nonempty → (f ∩ cover e).Nonempty := by
    simpa only [cover, dif_pos hm] using Classical.choose_spec (hLocal e hm)
  let T := M.biUnion cover
  refine ⟨T, ?_, M, hMH, hDis, ?_⟩
  · intro f hf
    obtain ⟨e, he, hfe⟩ := hMax f hf
    obtain ⟨v, hv⟩ := (hCover e he).2 f hf hfe
    obtain ⟨hvf, hve⟩ := Finset.mem_inter.mp hv
    exact ⟨v, Finset.mem_inter.mpr ⟨hvf, Finset.mem_biUnion.mpr ⟨e, he, hve⟩⟩⟩
  · exact (Finset.card_biUnion_le_card_mul M cover (r - 1) (fun e he => (hCover e he).1)).trans_eq
      (Nat.mul_comm _ _)

/-- Rank two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin 2)
    (H : Finset (Finset V)), 2 ≤ H.card →
    (∀ e ∈ H, ∀ i : Fin 2, ∃! v, v ∈ e ∧ part v = i) →
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ M.card

/-- Higher rank with no matching that meets every edge and can be shrunk locally. -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)), r ≤ H.card →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
    (¬ ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ f ∈ H, ∃ e ∈ M, (f ∩ e).Nonempty) ∧
      ∀ e ∈ M,
        (∃ a ∈ e, ∀ f ∈ H, f ≠ e → a ∈ f → ∃ w ∈ f, w ∈ e ∧ w ≠ a) ∨
        (∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ ∃ c : V,
          ∀ f ∈ H, f ≠ e → (a ∈ f ∨ b ∈ f) → c ∈ f)) →
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card

theorem main : H1 → H2 → OMA.R_wp_ryser_s_conjecture_R2.H2 := by
  classical
  intro hRankTwo hResidual r hr V _ _ part H hcard hH
  by_cases h2 : r = 2
  · subst r
    simpa using hRankTwo V part H hcard hH
  · have hr' : 3 ≤ r := by omega
    by_cases hm : ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
        (∀ f ∈ H, ∃ e ∈ M, (f ∩ e).Nonempty) ∧ ∀ e ∈ M, CanShrink H e
    · obtain ⟨M, hMH, hDis, hMax, hShrink⟩ := hm
      exact cover_from_matching hr' part H M hH hMH hDis hMax hShrink
    · exact hResidual r hr' V part H hcard hH hm

end OMA.R_wp_ryser_s_conjecture_R2_H2_R1
