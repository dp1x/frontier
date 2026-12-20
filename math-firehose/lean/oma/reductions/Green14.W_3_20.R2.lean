import FormalConjectures.GreensOpenProblems.«14»

/-! Restriction to the first 349 points and a lower-bound certificate.
Credit: @bigdegenenergy -/
namespace OMA.R_Green14_W_3_20_R2
open Green14 Set

-- The smaller threshold is an explicit premise because its upstream proof is missing.
def H1 : Prop :=
  W 3 19 = 349 → ∀ c : Icc 1 (389 : ℕ) → Fin 2,
    (¬ ∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 19 ∧
      ∀ x ∈ s, x.val ≤ 349 ∧ c x = 1) →
    ∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0

def H2 : Prop :=
  ∀ c : Icc 1 (389 : ℕ) → Fin 2,
    (∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 19 ∧
      ∀ x ∈ s, x.val ≤ 349 ∧ c x = 1) →
    (∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 20 ∧ ∀ x ∈ s, c x = 1)

def H3 : Prop := W 3 19 = 349

-- A good partition at 388 suffices; no assumption about the infimum is needed.
def H4 : Prop := 388 ∉ mixedMonoAPGuaranteeSet 3 20

lemma liftAP {m n k : ℕ} (h : m ≤ n) (c : Icc 1 n → Fin 2) (b : Fin 2)
    (hs : ∃ s : Finset (Icc 1 m), ({(i : ℕ) | i ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, c ⟨x.val, x.property.1, x.property.2.trans h⟩ = b) :
    ∃ s : Finset (Icc 1 n), ({(i : ℕ) | i ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, x.val ≤ m ∧ c x = b := by
  obtain ⟨s, hap, hc⟩ := hs
  let f : Icc 1 m → Icc 1 n := fun x => ⟨x.val, x.property.1, x.property.2.trans h⟩
  refine ⟨s.image f, ?_, ?_⟩
  · have he : {(i : ℕ) | i ∈ s.image f} = {(i : ℕ) | i ∈ s} := by
      ext i
      simp only [Set.mem_setOf_eq, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
    rwa [he]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y.property.2, hc y hy⟩

lemma restriction : H1 := by
  intro hw c hn
  have hne : (mixedMonoAPGuaranteeSet 3 19).Nonempty := by
    by_contra he
    rw [W, Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at hw
    contradiction
  have hg : 349 ∈ mixedMonoAPGuaranteeSet 3 19 := by
    rw [← hw]
    exact Nat.sInf_mem hne
  have h : 349 ≤ (389 : ℕ) := by decide
  rcases hg (fun x => c ⟨x.val, x.property.1, x.property.2.trans h⟩) with hr | hb
  · obtain ⟨s, hs, hc⟩ := liftAP h c 0 hr
    exact ⟨s, hs, fun x hx => (hc x hx).2⟩
  · exact (hn (liftAP h c 1 hb)).elim

theorem main : H1 → H2 → H3 → H4 → type_of% @Green14.W_3_20 := by
  intro hr hb hw hbad
  have hg : 389 ∈ mixedMonoAPGuaranteeSet 3 20 := by
    intro c
    by_cases h : ∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 19 ∧
        ∀ x ∈ s, x.val ≤ 349 ∧ c x = 1
    · exact hb c h
    · exact Or.inl (hr hw c h)
  unfold W
  refine le_antisymm (Nat.sInf_le hg) (le_csInf ⟨389, hg⟩ ?_)
  intro m hm
  by_contra! hlt
  have h : m ≤ 388 := by omega
  apply hbad
  intro c
  rcases hm (fun x => c ⟨x.val, x.property.1, x.property.2.trans h⟩) with r | b
  · obtain ⟨s, hs, hc⟩ := liftAP h c 0 r
    exact Or.inl ⟨s, hs, fun x hx => (hc x hx).2⟩
  · obtain ⟨s, hs, hc⟩ := liftAP h c 1 b
    exact Or.inr ⟨s, hs, fun x hx => (hc x hx).2⟩

end OMA.R_Green14_W_3_20_R2
