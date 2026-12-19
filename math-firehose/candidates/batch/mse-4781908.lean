import OMAStatements.S_mse_4781908

/-!
Candidate proof for `OMA.S_mse_4781908.main` (mse-4781908): the doubled-graph
reduction for two dominating sets.

UNVERIFIED: local Lean is disabled on this host; the kernel check happens in CI.

Proof outline.
* Forward: from a dominating set `S` of `G`, take
  `A = S.image (fun v => (v, true))` and `B = S.image (fun v => (v, false))`.
  Both dominate the doubled graph (the two copies of a vertex are adjacent,
  and every copy of a neighbour is adjacent to every copy of the vertex),
  they are disjoint, and `A.card`, `B.card` are both at most `S.card`.
* Backward: if `A` and `B` dominate the doubled graph, then their first
  projections dominate `G`; picking the smaller one gives a dominating set of
  `G` of cardinality `≤ min A.card B.card ≤ k`.
-/

open OMA.S_mse_4781908

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V instV G k
  -- Unfold the adjacency of the doubled graph once, explicitly.
  have hd : ∀ u v : V × Bool,
      (doubled G).Adj u v ↔ G.Adj u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by
    intro u v
    dsimp [doubled]
    exact Iff.rfl
  constructor
  · -- Forward: one dominating set of G gives two disjoint ones in doubled G.
    rintro ⟨S, hdom, hcard⟩
    have hdom' : ∀ b : Bool, dominates (doubled G) (S.image (fun v => (v, b))) := by
      intro b w
      obtain ⟨v, b'⟩ := w
      obtain ⟨u, huS, huv⟩ := hdom v
      refine ⟨(u, b), Finset.mem_image.mpr ⟨u, huS, rfl⟩, ?_⟩
      rcases huv with h | hadj
      · -- u = v: the two copies of the same vertex
        rw [h]
        cases b <;> cases b'
        · left; rfl
        · right
          exact (hd (v, false) (v, true)).mpr
            (Or.inr ⟨rfl, by simp [Bool.false_eq_true]⟩)
        · right
          exact (hd (v, true) (v, false)).mpr
            (Or.inr ⟨rfl, by simp [Bool.true_eq_false]⟩)
        · left; rfl
      · -- u adjacent to v: first disjunct of the doubled adjacency.
        right
        exact (hd (u, b) (v, b')).mpr (Or.inl hadj)
    refine ⟨S.image (fun v => (v, true)), S.image (fun v => (v, false)),
      hdom' true, hdom' false, ?_⟩
    have hA : (S.image (fun v => (v, true))).card ≤ S.card := Finset.card_image_le
    have hB : (S.image (fun v => (v, false))).card ≤ S.card := Finset.card_image_le
    have hI : ((S.image (fun v => (v, true))) ∩ (S.image (fun v => (v, false)))).card = 0 := by
      have hsub : ((S.image (fun v => (v, true))) ∩ (S.image (fun v => (v, false)))) ⊆ ∅ := by
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_image] at hx
        obtain ⟨⟨u, _, h1⟩, ⟨w, _, h2⟩⟩ := hx
        -- (u, true) = x = (w, false) is impossible.
        have h : (u, true) = (w, false) := h1.trans h2.symm
        rw [Prod.mk.injEq, Bool.true_eq_false] at h
        exact h.2.elim
      have hle := Finset.card_le_card hsub
      rw [Finset.card_empty] at hle
      omega
    omega
  · -- Backward: two dominating sets of doubled G project to dominating sets of G.
    rintro ⟨A, B, hA, hB, hcard⟩
    have hproj : ∀ (C : Finset (V × Bool)),
        dominates (doubled G) C → dominates G (C.image Prod.fst) := by
      intro C hC v
      obtain ⟨⟨u, c⟩, hu, huv⟩ := hC (v, false)
      refine ⟨u, Finset.mem_image.mpr ⟨(u, c), hu, rfl⟩, ?_⟩
      rcases huv with h | h
      · rw [Prod.mk.injEq] at h
        exact Or.inl h.1
      · rcases (hd (u, c) (v, false)).mp h with h2 | ⟨h2, _⟩
        · exact Or.inr h2
        · exact Or.inl h2
    have hA' := hproj A hA
    have hB' := hproj B hB
    rcases le_total A.card B.card with hle | hle
    · refine ⟨A.image Prod.fst, hA', ?_⟩
      calc
        (A.image Prod.fst).card ≤ A.card := Finset.card_image_le
        _ ≤ k := by omega
    · refine ⟨B.image Prod.fst, hB', ?_⟩
      calc
        (B.image Prod.fst).card ≤ B.card := Finset.card_image_le
        _ ≤ k := by omega
