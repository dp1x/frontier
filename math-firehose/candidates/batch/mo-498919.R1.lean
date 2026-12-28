import OMAStatements.S_mo_498919

/-!
# Reduction of mo-498919 via involution width (Malcolm, arXiv:1611.06900)

The target asserts two lower bounds on the number I of involutions:
* Nat.card G <= 1 + sum_{j < 4} I * (I - 1)^j for every nonabelian finite simple group G;
* Nat.card A_n <= 1 + sum_{j < 3} I * (I - 1)^j for every n >= 5.

This reduction isolates the two group-theoretic involution-width theorems:
* H1: every element of a nonabelian finite simple group is a product of at most
  4 involutions (Malcolm, arXiv:1611.06900, Theorem 1);
* H2: every element of alternatingGroup (Fin n) (n >= 5) is a product of at most
  3 involutions (Theorem 2.3).

main proves the entire combinatorial counting lemma: a shortest involution word for each
element has no equal adjacent letters (since a * a = 1), and the number of reduced words
of length <= d over an alphabet of size I is 1 + sum j in range d, I * (I - 1)^j.
-/

namespace OMA.R_mo_498919_R1

open OMA.S_mo_498919

private def IsReduced {G : Type} [Group G] : List G → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ IsReduced (b :: rest)

private def reducedWords {α : Type} [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | 1 => Finset.univ.image fun a => [a]
  | k + 2 =>
      (reducedWords (k + 1)).biUnion fun l =>
        match l with
        | [] => ∅
        | b :: _ => (Finset.univ.erase b).image fun a => a :: l

private def liftWord {G : Type} (P : G → Prop) :
    (w : List G) → (∀ a ∈ w, P a) → List {g : G // P g}
  | [], _ => []
  | a :: rest, hw =>
      ⟨a, hw a (by simp)⟩ :: liftWord P rest (fun x hx => hw x (by simp [hx]))

/-- Involution width <= 4 for nonabelian finite simple groups (arXiv:1611.06900, Thm. 1). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) →
    ∀ g : G, ∃ l : List G, l.length ≤ 4 ∧ (∀ a ∈ l, orderOf a = 2) ∧ l.prod = g

/-- Involution width <= 3 for alternating groups A_n, n >= 5 (arXiv:1611.06900, Thm. 2.3). -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    ∀ g : alternatingGroup (Fin n),
      ∃ l : List (alternatingGroup (Fin n)),
        l.length ≤ 3 ∧ (∀ a ∈ l, orderOf a = 2) ∧ l.prod = g

lemma exists_reduced_word {G : Type} [Group G] (g : G) (d : ℕ)
    (h : ∃ l : List G, l.length ≤ d ∧ (∀ a ∈ l, orderOf a = 2) ∧ l.prod = g) :
    ∃ l : List G, l.length ≤ d ∧ (∀ a ∈ l, orderOf a = 2) ∧ IsReduced l ∧ l.prod = g := by
  classical
  have hex : ∃ m : ℕ, ∃ l : List G, l.length = m ∧ l.length ≤ d ∧
      (∀ a ∈ l, orderOf a = 2) ∧ l.prod = g := by
    obtain ⟨l, hlen, hord, hprod⟩ := h
    exact ⟨l.length, l, rfl, hlen, hord, hprod⟩
  let m := Nat.find hex
  obtain ⟨l, hlm, hld, hord, hprod⟩ := Nat.find_spec hex
  refine ⟨l, hld, hord, ?_, hprod⟩
  suffices hred : ∀ (p q : List G), l = p ++ q → IsReduced q by
    exact hred [] l rfl
  intro p q heq
  induction q generalizing p with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tail =>
      refine ⟨?_, ih (p ++ [a]) (by rw [heq, List.append_assoc]; rfl)⟩
      intro hab
      subst hab
      have hsq : a * a = 1 := by
        have ha : orderOf a = 2 := hord a (by rw [heq]; simp)
        calc a * a = a ^ 2 := by rw [pow_two]
          _ = a ^ orderOf a := by rw [ha]
          _ = 1 := pow_orderOf_eq_one a
      let l' := p ++ tail
      have hl'_len : l'.length < m := by
        have h1 : l.length = p.length + (tail.length + 2) := by
          rw [heq]; simp [List.length_append]
        have h2 : l'.length = p.length + tail.length := by simp [l', List.length_append]
        omega
      have hl'_d : l'.length ≤ d := by omega
      have hl'_ord : ∀ x ∈ l', orderOf x = 2 := by
        intro x hx
        apply hord
        rw [heq]
        simp only [l', List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hp | ht
        · exact Or.inl hp
        · exact Or.inr (Or.inr (Or.inr ht))
      have hl'_prod : l'.prod = g := by
        rw [← hprod, heq]
        simp only [l', List.prod_append, List.prod_cons]
        rw [← mul_assoc a a tail.prod, hsq, one_mul]
      exact Nat.find_min hex hl'_len ⟨l', rfl, hl'_d, hl'_ord, hl'_prod⟩

lemma mem_reducedWords {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (l : List α),
      l ∈ reducedWords k ↔ l.length = k ∧
        match l with
        | [] => True
        | [_] => True
        | a :: b :: rest => a ≠ b ∧ ∀ (s : List α), s = b :: rest → s ∈ reducedWords (k - 1)
  | 0, l => by
    cases l with
    | nil => simp [reducedWords]
    | cons a rest =>
      cases rest <;> simp [reducedWords]
  | 1, l => by
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩
      simp
    · intro ⟨hl, _⟩
      cases l with
      | nil => simp at hl
      | cons a rest =>
        cases rest with
        | nil => simp [reducedWords]
        | cons b t => simp at hl
  | k + 2, l => by
    simp only [reducedWords, Finset.mem_biUnion]
    constructor
    · rintro ⟨w, hw, hmem⟩
      cases w with
      | nil => simp at hmem
      | cons b rest =>
        rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
        have hab : a ≠ b := (Finset.mem_erase.mp ha).1
        have hw_len : (b :: rest).length = k + 1 :=
          ((mem_reducedWords (k + 1) (b :: rest)).mp hw).1
        refine ⟨by simp [hw_len], hab, fun s hs => ?_⟩
        rw [hs]
        simpa using hw
    · intro ⟨hl, hcond⟩
      cases l with
      | nil => simp at hl
      | cons a rest =>
        cases rest with
        | nil => simp at hl
        | cons b tail =>
          obtain ⟨hab, hrest⟩ := hcond
          refine ⟨b :: tail, by simpa using hrest (b :: tail) rfl, ?_⟩
          simp only [Finset.mem_image, Finset.mem_erase]
          exact ⟨a, ⟨hab, Finset.mem_univ a⟩, rfl⟩

lemma card_reducedWords_succ {α : Type} [Fintype α] [DecidableEq α] (j : ℕ) :
    (reducedWords (α := α) (j + 1)).card =
      Fintype.card α * (Fintype.card α - 1) ^ j := by
  induction j with
  | zero =>
    simp only [reducedWords, pow_zero, mul_one]
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ]
  | succ j ih =>
    simp only [reducedWords]
    rw [Finset.card_biUnion]
    · have hcard : ∀ w ∈ reducedWords (α := α) (j + 1),
          (match w with
            | [] => (∅ : Finset (List α))
            | b :: _ => (Finset.univ.erase b).image fun a => a :: w).card =
            Fintype.card α - 1 := by
        intro w hw
        have hlen : w.length = j + 1 := ((mem_reducedWords (j + 1) w).mp hw).1
        cases w with
        | nil => simp at hlen
        | cons b rest =>
          rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
          rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, ih, pow_succ]
      ring
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l h1 h2
      cases w₁ with
      | nil => simp at h1
      | cons b₁ r₁ =>
        cases w₂ with
        | nil => simp at h2
        | cons b₂ r₂ =>
          rcases Finset.mem_image.mp h1 with ⟨a₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨a₂, _, heq⟩
          have : b₁ :: r₁ = b₂ :: r₂ := (List.cons.inj heq).2.symm
          exact hne this

lemma card_le_wordBound {G : Type} [Group G] [Finite G] (d : ℕ)
    (hwidth : ∀ g : G, ∃ l : List G, l.length ≤ d ∧ (∀ a ∈ l, orderOf a = 2) ∧ l.prod = g) :
    Nat.card G ≤ wordBound (involutions G) d := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let Inv := {g : G // orderOf g = 2}
  let allRed : Finset (List Inv) :=
    (Finset.range (d + 1)).biUnion fun k => reducedWords (α := Inv) k
  have hmap_sub : ∀ g : G, ∃ l ∈ allRed, (l.map Subtype.val).prod = g := by
    intro g
    obtain ⟨l, hld, hord, hred, hprod⟩ := exists_reduced_word g d (hwidth g)
    have hlift_map : ∀ (w : List G) (hw : ∀ a ∈ w, orderOf a = 2),
        (liftWord (fun g : G => orderOf g = 2) w hw).map Subtype.val = w := by
      intro w
      induction w with
      | nil => intro hw; rfl
      | cons a rest ih =>
        intro hw
        simp [liftWord, ih]
    have hlift_len : ∀ (w : List G) (hw : ∀ a ∈ w, orderOf a = 2),
        (liftWord (fun g : G => orderOf g = 2) w hw).length = w.length := by
      intro w hw
      calc (liftWord (fun g : G => orderOf g = 2) w hw).length
          = ((liftWord (fun g : G => orderOf g = 2) w hw).map Subtype.val).length := by
              rw [List.length_map]
        _ = w.length := by rw [hlift_map]
    have hlift_mem : ∀ (w : List G) (hw : ∀ a ∈ w, orderOf a = 2),
        IsReduced w → liftWord (fun g : G => orderOf g = 2) w hw ∈ reducedWords (α := Inv) w.length := by
      intro w
      induction w with
      | nil => intro hw _; simp [liftWord, reducedWords]
      | cons a rest ih =>
        intro hw hr
        cases rest with
        | nil => simp [liftWord, reducedWords]
        | cons b tail =>
          obtain ⟨hab, hrt⟩ := hr
          have hsub_mem := ih (fun x hx => hw x (by simp [hx])) hrt
          have hlen : (liftWord (fun g : G => orderOf g = 2) (a :: b :: tail) hw).length = tail.length + 2 := by
            rw [hlift_len]; rfl
          rw [show (a :: b :: tail).length = tail.length + 2 by rfl]
          rw [mem_reducedWords (tail.length + 2) (liftWord (fun g : G => orderOf g = 2) (a :: b :: tail) hw)]
          simp only [liftWord]
          refine ⟨hlen, ?_, ?_⟩
          · intro hEq; exact hab (congrArg Subtype.val hEq)
          · intro s hs; rw [hs]; simpa [liftWord] using hsub_mem
    refine ⟨liftWord (fun g : G => orderOf g = 2) l hord, ?_, by rw [hlift_map]; exact hprod⟩
    refine Finset.mem_biUnion.mpr ⟨l.length, Finset.mem_range.mpr (by omega), ?_⟩
    exact hlift_mem l hord hred
  have hle_all : Fintype.card G ≤ allRed.card := by
    let img := allRed.image (fun l => (l.map Subtype.val).prod)
    have huniv : Finset.univ ⊆ img := by
      intro g _
      obtain ⟨l, hl, hg⟩ := hmap_sub g
      exact Finset.mem_image.mpr ⟨l, hl, hg⟩
    calc Fintype.card G = (Finset.univ : Finset G).card := rfl
      _ ≤ img.card := Finset.card_le_card huniv
      _ ≤ allRed.card := Finset.card_image_le
  have hall_card : allRed.card ≤ wordBound (involutions G) d := by
    have hbound : allRed.card ≤ ∑ k ∈ Finset.range (d + 1), (reducedWords (α := Inv) k).card :=
      Finset.card_biUnion_le
    have hsum : ∑ k ∈ Finset.range (d + 1), (reducedWords (α := Inv) k).card =
        wordBound (Fintype.card Inv) d := by
      rw [Finset.sum_range_succ']
      simp only [reducedWords, Finset.card_singleton, wordBound]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => card_reducedWords_succ j
    rw [show involutions G = Fintype.card Inv from Nat.card_eq_fintype_card]
    exact hbound.trans hsum.le
  rw [Nat.card_eq_fintype_card]
  exact hle_all.trans hall_card

theorem main : H1 → H2 → type_of% @OMA.S_mo_498919.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro G _ _ _ hna
    exact card_le_wordBound 4 (h1 G hna)
  · intro n hn
    exact card_le_wordBound 3 (h2 n hn)

end OMA.R_mo_498919_R1
