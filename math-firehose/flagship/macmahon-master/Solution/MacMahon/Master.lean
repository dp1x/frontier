import Mathlib

import Solution.MacMahon.Cycle
import Solution.MacMahon.Words

open scoped BigOperators
open Finset

namespace MacMahon

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A family of words: for every vertex `i`, a head in `Fin n` for each of the `k i` darts at `i`. -/
def WordFamily (k : Fin n → ℕ) : Type := (i : Fin n) → Fin (k i) → Fin n

instance (k : Fin n → ℕ) : Fintype (WordFamily k) :=
  inferInstanceAs (Fintype ((i : Fin n) → Fin (k i) → Fin n))

instance (k : Fin n → ℕ) : DecidableEq (WordFamily k) :=
  inferInstanceAs (DecidableEq ((i : Fin n) → Fin (k i) → Fin n))

/-- Removing the indicator of `S` from a multiplicity function. -/
def kSub (m : Fin n →₀ ℕ) (S : Finset (Fin n)) : Fin n → ℕ :=
  fun i => if i ∈ S then m i - 1 else m i

lemma kSub_of_mem {m : Fin n →₀ ℕ} {S : Finset (Fin n)} {i : Fin n} (h : i ∈ S) :
    kSub m S i = m i - 1 := by simp [kSub, h]

lemma kSub_of_not_mem {m : Fin n →₀ ℕ} {S : Finset (Fin n)} {i : Fin n} (h : i ∉ S) :
    kSub m S i = m i := by simp [kSub, h]

lemma pos_of_mem_support {m : Fin n →₀ ℕ} {i : Fin n} (h : i ∈ m.support) : 0 < m i :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)

/-! ## Cast lemmas for `Fin` -/

lemma fin_cast_cast_self {p q : ℕ} (h : p = q) (h' : q = p) (x : Fin p) :
    Fin.cast h' (Fin.cast h x) = x := by
  apply Fin.ext
  rfl

lemma fin_cast_cast {p q r : ℕ} (h : p = q) (h' : q = r) (x : Fin p) :
    Fin.cast h' (Fin.cast h x) = Fin.cast (h.trans h') x := by
  apply Fin.ext
  rfl

/-! ## Appending a last letter and taking prefixes -/

variable {m : Fin n →₀ ℕ} {S : Finset (Fin n)}

/-- Append the letter `σ i` at the last position of the word at `i` (for `i ∈ S`). -/
def appendAt (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (hS : S ⊆ m.support)
    (σ : (i : S) → Fin n) (W : WordFamily (kSub m S)) (i : Fin n) : Fin (m i) → Fin n :=
  if h : i ∈ S then
    fun d => Fin.snoc (α := fun _ => Fin n) (fun e => W i (Fin.cast (kSub_of_mem h).symm e))
      (σ ⟨i, h⟩)
      (Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm d)
  else
    fun d => W i (Fin.cast (kSub_of_not_mem h).symm d)

/-- The prefix of a word family, dropping the last letter at every `i ∈ S`. -/
def prefAt (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (hS : S ⊆ m.support)
    (V : WordFamily (fun i => m i)) (i : Fin n) : Fin (kSub m S i) → Fin n :=
  if h : i ∈ S then
    fun d => V i (Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h))))
      (Fin.castSucc (Fin.cast (kSub_of_mem h) d)))
  else
    fun d => V i (Fin.cast (kSub_of_not_mem h) d)

/-- Append the letters of `σ` to the words of `W`. -/
def append (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (hS : S ⊆ m.support)
    (σ : (i : S) → Fin n) (W : WordFamily (kSub m S)) : WordFamily (fun i => m i) :=
  fun i => appendAt m S hS σ W i

/-- Take prefixes, dropping the last letter at every `i ∈ S`. -/
def pref (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (hS : S ⊆ m.support)
    (V : WordFamily (fun i => m i)) : WordFamily (kSub m S) :=
  fun i => prefAt m S hS V i

lemma append_apply_of_mem (hS : S ⊆ m.support) (σ : (i : S) → Fin n)
    (W : WordFamily (kSub m S)) {i : Fin n} (h : i ∈ S) (d : Fin (m i)) :
    append m S hS σ W i d =
      Fin.snoc (α := fun _ => Fin n) (fun e => W i (Fin.cast (kSub_of_mem h).symm e))
        (σ ⟨i, h⟩)
        (Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm d) := by
  simp only [append, appendAt, dif_pos h]

lemma append_apply_of_not_mem (hS : S ⊆ m.support) (σ : (i : S) → Fin n)
    (W : WordFamily (kSub m S)) {i : Fin n} (h : i ∉ S) (d : Fin (m i)) :
    append m S hS σ W i d = W i (Fin.cast (kSub_of_not_mem h).symm d) := by
  simp only [append, appendAt, dif_neg h]

lemma pref_apply_of_mem (hS : S ⊆ m.support) (V : WordFamily (fun i => m i))
    {i : Fin n} (h : i ∈ S) (d : Fin (kSub m S i)) :
    pref m S hS V i d = V i (Fin.cast
      (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h))))
      (Fin.castSucc (Fin.cast (kSub_of_mem h) d))) := by
  simp only [pref, prefAt, dif_pos h]

lemma pref_apply_of_not_mem (hS : S ⊆ m.support) (V : WordFamily (fun i => m i))
    {i : Fin n} (h : i ∉ S) (d : Fin (kSub m S i)) :
    pref m S hS V i d = V i (Fin.cast (kSub_of_not_mem h) d) := by
  simp only [pref, prefAt, dif_neg h]

lemma fin_cast_sub_one_self {a : ℕ} (h : a ≠ 0) (x : Fin (a - 1 + 1)) :
    Fin.cast (Nat.sub_one_add_one h).symm (Fin.cast (Nat.sub_one_add_one h) x) = x :=
  fin_cast_cast_self _ _ _

lemma fin_cast_kSub_self_mem {i : Fin n} (h : i ∈ S) (x : Fin (kSub m S i)) :
    Fin.cast (kSub_of_mem h).symm (Fin.cast (kSub_of_mem h) x) = x :=
  fin_cast_cast_self _ _ _

lemma fin_cast_kSub_self_mem' {i : Fin n} (h : i ∈ S) (x : Fin (m i - 1)) :
    Fin.cast (kSub_of_mem h) (Fin.cast (kSub_of_mem h).symm x) = x :=
  fin_cast_cast_self _ _ _

lemma fin_cast_sub_one_self' {a : ℕ} (h : a ≠ 0) (x : Fin a) :
    Fin.cast (Nat.sub_one_add_one h) (Fin.cast (Nat.sub_one_add_one h).symm x) = x :=
  fin_cast_cast_self _ _ _

lemma fin_cast_kSub_self_not_mem {i : Fin n} (h : i ∉ S) (x : Fin (m i)) :
    Fin.cast (kSub_of_not_mem h) (Fin.cast (kSub_of_not_mem h).symm x) = x :=
  fin_cast_cast_self _ _ _

lemma fin_cast_kSub_self_not_mem' {i : Fin n} (h : i ∉ S) (x : Fin (kSub m S i)) :
    Fin.cast (kSub_of_not_mem h).symm (Fin.cast (kSub_of_not_mem h) x) = x :=
  fin_cast_cast_self _ _ _

/-- The last-letter map of a word family. -/
def tau (m : Fin n →₀ ℕ) (V : WordFamily (fun i => m i)) (i : Fin n) : Fin n :=
  if h : m i = 0 then i else V i ⟨m i - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩

lemma tau_apply_of_pos {V : WordFamily (fun i => m i)} {i : Fin n} (h : 0 < m i) :
    tau m V i = V i ⟨m i - 1, Nat.sub_lt h Nat.one_pos⟩ := by
  simp only [tau, dif_neg (by omega : ¬ m i = 0)]

/-- Taking the prefix of an appended family gives back the original family. -/
lemma pref_append (hS : S ⊆ m.support) (σ : (i : S) → Fin n) (W : WordFamily (kSub m S)) :
    pref m S hS (append m S hS σ W) = W := by
  funext i d
  by_cases h : i ∈ S
  · rw [pref_apply_of_mem hS _ h, append_apply_of_mem hS σ W h]
    have h1 : Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm
        (Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h))))
          (Fin.castSucc (Fin.cast (kSub_of_mem h) d)))
        = Fin.castSucc (Fin.cast (kSub_of_mem h) d) :=
      fin_cast_cast_self _ _ _
    rw [h1, Fin.snoc_castSucc]
    exact congrArg (W i) (fin_cast_cast_self _ _ _)
  · rw [pref_apply_of_not_mem hS _ h, append_apply_of_not_mem hS σ W h]
    exact congrArg (W i) (fin_cast_cast_self _ _ _)

/-- Appending the last letters to the prefix of a family gives back the family. -/
lemma append_pref (hS : S ⊆ m.support) (V : WordFamily (fun i => m i)) :
    append m S hS (fun i : S => tau m V i) (pref m S hS V) = V := by
  funext i d
  by_cases h : i ∈ S
  · rw [append_apply_of_mem hS _ _ h]
    cases hd : Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm d
      using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      have hd' : d = Fin.cast
          (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))) (Fin.last (m i - 1)) := by
        have hh : Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h))))
            (Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm d) = d :=
          fin_cast_cast_self _ _ _
        have hcongr := congrArg (Fin.cast
          (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h))))) hd
        rwa [hh] at hcongr
      rw [hd', tau_apply_of_pos (pos_of_mem_support (hS h))]
      exact congrArg (V i) (Fin.ext rfl)
    | cast e =>
      rw [Fin.snoc_castSucc]
      have hd' : d = Fin.cast
          (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))) (Fin.castSucc e) := by
        have hh : Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h))))
            (Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm d) = d :=
          fin_cast_cast_self _ _ _
        have hcongr := congrArg (Fin.cast
          (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h))))) hd
        rwa [hh] at hcongr
      rw [hd', pref_apply_of_mem hS V h]
      exact congrArg (V i) (by
        rw [show Fin.cast (kSub_of_mem h) (Fin.cast (kSub_of_mem h).symm e) = e from
          fin_cast_cast_self _ _ _])
  · rw [append_apply_of_not_mem hS _ _ h, pref_apply_of_not_mem hS V h]
    exact congrArg (V i) (fin_cast_cast_self _ _ _)

/-! ## Content and weight of an appended family -/

section ContentWeight

variable {A : Matrix (Fin n) (Fin n) R}

/-- The product of matrix entries over all darts of a word family. -/
def weight (A : Matrix (Fin n) (Fin n) R) {k : Fin n → ℕ} (W : WordFamily k) : R :=
  ∏ i, ∏ d, A i (W i d)

lemma prod_append_fin (hS : S ⊆ m.support) (σ : (i : S) → Fin n)
    (W : WordFamily (kSub m S)) (i : Fin n) :
    (∏ d : Fin (m i), A i (append m S hS σ W i d))
      = (∏ d : Fin (kSub m S i), A i (W i d)) *
        (if h : i ∈ S then A i (σ ⟨i, h⟩) else 1) := by
  by_cases h : i ∈ S
  · rw [dif_pos h]
    have hne : m i ≠ 0 := ne_of_gt (pos_of_mem_support (hS h))
    rw [← Equiv.prod_comp (finCongr (Nat.sub_one_add_one hne))
      (fun d : Fin (m i) => A i (append m S hS σ W i d))]
    simp only [finCongr_apply]
    have hq : (∏ a : Fin ((m i - 1) + 1),
          A i (append m S hS σ W i (Fin.cast (Nat.sub_one_add_one hne) a)))
        = ∏ a : Fin ((m i - 1) + 1),
            A i (Fin.snoc (α := fun _ => Fin n)
              (fun e => W i (Fin.cast (kSub_of_mem h).symm e)) (σ ⟨i, h⟩) a) := by
      apply Finset.prod_congr rfl
      intro a _
      rw [append_apply_of_mem hS σ W h,
        fin_cast_cast_self (Nat.sub_one_add_one hne) (Nat.sub_one_add_one hne).symm a]
    rw [hq, Fin.prod_univ_castSucc]
    simp_rw [Fin.snoc_castSucc (α := fun _ => Fin n), Fin.snoc_last (α := fun _ => Fin n)]
    have hprod : (∏ e : Fin (m i - 1), A i (W i (Fin.cast (kSub_of_mem h).symm e)))
        = ∏ d : Fin (kSub m S i), A i (W i d) := by
      rw [← Equiv.prod_comp (finCongr (kSub_of_mem h).symm)
        (fun d : Fin (kSub m S i) => A i (W i d))]
      simp only [finCongr_apply]
    rw [hprod]
  · rw [dif_neg h, mul_one]
    rw [← Equiv.prod_comp (finCongr (kSub_of_not_mem h))
      (fun d : Fin (m i) => A i (append m S hS σ W i d))]
    simp only [finCongr_apply]
    apply Finset.prod_congr rfl
    intro a _
    rw [append_apply_of_not_mem hS σ W h]
    have hx : Fin.cast (kSub_of_not_mem h).symm (Fin.cast (kSub_of_not_mem h) a) = a :=
      fin_cast_cast_self _ _ _
    rw [hx]

lemma weight_append (hS : S ⊆ m.support) (σ : (i : S) → Fin n)
    (W : WordFamily (kSub m S)) :
    weight A (append m S hS σ W) = weight A W * ∏ i : S, A i (σ i) := by
  rw [show weight A (append m S hS σ W)
      = ∏ i, ∏ d : Fin (m i), A i (append m S hS σ W i d) from rfl]
  rw [show weight A W = ∏ i, ∏ d : Fin (kSub m S i), A i (W i d) from rfl]
  simp_rw [prod_append_fin hS σ W]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => by rw [dif_neg hi])]
  have h2 : (∏ i ∈ S, (if h : i ∈ S then A i (σ ⟨i, h⟩) else 1)) = ∏ i : S, A i (σ i) := by
    rw [← Finset.prod_coe_sort S
      (fun i : Fin n => if h : i ∈ S then A i (σ ⟨i, h⟩) else 1)]
    apply Finset.prod_congr rfl
    intro i _
    rw [dif_pos i.2]
  exact h2

lemma sum_append_fin (hS : S ⊆ m.support) (σ : (i : S) → Fin n)
    (W : WordFamily (kSub m S)) (i : Fin n) :
    (∑ d : Fin (m i), Finsupp.single (append m S hS σ W i d) 1)
      = (∑ d : Fin (kSub m S i), Finsupp.single (W i d) 1) +
        (if h : i ∈ S then Finsupp.single (σ ⟨i, h⟩) 1 else 0) := by
  by_cases h : i ∈ S
  · rw [dif_pos h]
    have hne : m i ≠ 0 := ne_of_gt (pos_of_mem_support (hS h))
    rw [← Equiv.sum_comp (finCongr (Nat.sub_one_add_one hne))
      (fun d : Fin (m i) => Finsupp.single (append m S hS σ W i d) 1)]
    simp only [finCongr_apply]
    have hq : (∑ a : Fin ((m i - 1) + 1),
          Finsupp.single (append m S hS σ W i (Fin.cast (Nat.sub_one_add_one hne) a)) 1)
        = ∑ a : Fin ((m i - 1) + 1),
            Finsupp.single (Fin.snoc (α := fun _ => Fin n)
              (fun e => W i (Fin.cast (kSub_of_mem h).symm e)) (σ ⟨i, h⟩) a) 1 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [append_apply_of_mem hS σ W h,
        fin_cast_cast_self (Nat.sub_one_add_one hne) (Nat.sub_one_add_one hne).symm a]
    rw [hq, Fin.sum_univ_castSucc]
    simp_rw [Fin.snoc_castSucc (α := fun _ => Fin n), Fin.snoc_last (α := fun _ => Fin n)]
    have hsum : (∑ e : Fin (m i - 1),
          Finsupp.single (W i (Fin.cast (kSub_of_mem h).symm e)) 1)
        = ∑ d : Fin (kSub m S i), Finsupp.single (W i d) 1 := by
      rw [← Equiv.sum_comp (finCongr (kSub_of_mem h).symm)
        (fun d : Fin (kSub m S i) => Finsupp.single (W i d) 1)]
      simp only [finCongr_apply]
    rw [hsum]
  · rw [dif_neg h, add_zero]
    rw [← Equiv.sum_comp (finCongr (kSub_of_not_mem h))
      (fun d : Fin (m i) => Finsupp.single (append m S hS σ W i d) 1)]
    simp only [finCongr_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [append_apply_of_not_mem hS σ W h]
    have hx : Fin.cast (kSub_of_not_mem h).symm (Fin.cast (kSub_of_not_mem h) a) = a :=
      fin_cast_cast_self _ _ _
    rw [hx]

/-- Rewriting a sum over a subtype as a sum over the ambient type with an indicator. -/
lemma sum_ite_eq_sum_subtype {M : Type*} [AddCommMonoid M] {S : Finset (Fin n)}
    (f : (i : S) → M) :
    (∑ i : S, f i) = ∑ i, (if h : i ∈ S then f ⟨i, h⟩ else 0) := by
  have hL : (∑ i : S, f i) = ∑ i ∈ S.attach, f i := rfl
  rw [hL, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [dif_neg hi])]
  rw [← Finset.sum_attach S (fun i : Fin n => if h : i ∈ S then f ⟨i, h⟩ else 0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos i.2]

lemma content_append (hS : S ⊆ m.support) (σ : (i : S) → Fin n)
    (W : WordFamily (kSub m S)) :
    content (append m S hS σ W) = content W + ∑ i : S, Finsupp.single (σ i) 1 := by
  calc content (append m S hS σ W)
      = ∑ i, ∑ d : Fin (m i), Finsupp.single (append m S hS σ W i d) 1 := rfl
    _ = ∑ i, ((∑ d : Fin (kSub m S i), Finsupp.single (W i d) 1)
          + (if h : i ∈ S then Finsupp.single (σ ⟨i, h⟩) 1 else 0)) :=
        Finset.sum_congr rfl (fun i _ => sum_append_fin hS σ W i)
    _ = (∑ i, ∑ d : Fin (kSub m S i), Finsupp.single (W i d) 1)
          + ∑ i, (if h : i ∈ S then Finsupp.single (σ ⟨i, h⟩) 1 else 0) :=
        Finset.sum_add_distrib
    _ = content W + ∑ i : S, Finsupp.single (σ i) 1 := by
        rw [← sum_ite_eq_sum_subtype (fun i : S => Finsupp.single (σ i) 1)]
        rfl

lemma letters_perm {S : Finset (Fin n)} (σ : Equiv.Perm S) :
    (∑ i : S, Finsupp.single ((σ i : S) : Fin n) 1) = one S := by
  ext j
  rw [one_apply]
  have hsum : (∑ i : S, Finsupp.single ((σ i : S) : Fin n) 1) j
      = ∑ i : S, (if ((σ i : S) : Fin n) = j then 1 else 0) := by
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.single_apply]
  rw [hsum, ← Finset.card_filter]
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    have hfib : (Finset.univ.filter (fun i : S => ((σ i : S) : Fin n) = j))
        = {σ.symm ⟨j, hj⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        have h' : σ i = ⟨j, hj⟩ := Subtype.ext hi
        calc i = σ.symm (σ i) := (σ.symm_apply_apply i).symm
          _ = σ.symm ⟨j, hj⟩ := by rw [h']
      · intro hi
        rw [hi]
        exact congrArg Subtype.val (σ.apply_symm_apply ⟨j, hj⟩)
    rw [hfib, Finset.card_singleton]
  · rw [if_neg hj]
    have hfib : (Finset.univ.filter (fun i : S => ((σ i : S) : Fin n) = j)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hj (hi ▸ (σ i).2)
    rw [hfib, Finset.card_empty]
/-! ## The reindexing bijection for a fixed `S` -/

/-- The last letter of the word at `i ∈ S`, when appending `σ`. -/
lemma append_last (hS : S ⊆ m.support) (σ : (i : S) → Fin n) (W : WordFamily (kSub m S))
    {i : Fin n} (h : i ∈ S) :
    append m S hS σ W i ⟨m i - 1, Nat.sub_lt (pos_of_mem_support (hS h)) Nat.one_pos⟩
      = σ ⟨i, h⟩ := by
  rw [append_apply_of_mem hS σ W h]
  have hlast : Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm
      ⟨m i - 1, Nat.sub_lt (pos_of_mem_support (hS h)) Nat.one_pos⟩ = Fin.last (m i - 1) :=
    Fin.ext rfl
  rw [hlast, Fin.snoc_last (α := fun _ => Fin n)]

lemma tau_append (hS : S ⊆ m.support) (σ : (i : S) → Fin n) (W : WordFamily (kSub m S))
    {i : Fin n} (h : i ∈ S) : tau m (append m S hS σ W) i = σ ⟨i, h⟩ := by
  rw [tau_apply_of_pos (pos_of_mem_support (hS h))]
  exact append_last hS σ W h

lemma image_tau_append (hS : S ⊆ m.support) (σ : Equiv.Perm S) (W : WordFamily (kSub m S)) :
    S.image (tau m (append m S hS (fun i => σ i) W)) = S := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [tau_append hS _ W hx]
    exact (σ ⟨x, hx⟩).2
  · intro y hy
    rw [Finset.mem_image]
    refine ⟨σ.symm ⟨y, hy⟩, (σ.symm ⟨y, hy⟩).2, ?_⟩
    rw [tau_append hS _ W (σ.symm ⟨y, hy⟩).2]
    exact congrArg Subtype.val (σ.apply_symm_apply ⟨y, hy⟩)

lemma content_append_perm (hS : S ⊆ m.support) (σ : Equiv.Perm S) (W : WordFamily (kSub m S))
    (hW : content W = kSub m S) :
    content (append m S hS (fun i => σ i) W) = m := by
  have hWi : ∀ i, content W i = kSub m S i := fun i => congrFun hW i
  rw [content_append, letters_perm]
  ext i
  rw [Finsupp.add_apply, one_apply, hWi i]
  by_cases hi : i ∈ S
  · rw [if_pos hi, kSub_of_mem hi]
    have := pos_of_mem_support (hS hi)
    omega
  · rw [if_neg hi, kSub_of_not_mem hi, add_zero]

/-- Appending the permutation letters and then taking prefixes recovers the permutation
and the word family. -/
lemma append_pref_perm (hS : S ⊆ m.support) (V : WordFamily (fun i => m i))
    (hP : S.image (tau m V) = S) :
    append m S hS (fun i : S => permOf (tau m V) S hP i) (pref m S hS V) = V := by
  have hfun : (fun i : S => (permOf (tau m V) S hP i : Fin n)) = (fun i : S => tau m V i) := by
    funext i
    exact permOf_apply _ _ _ i
  rw [hfun]
  exact append_pref hS V

lemma content_pref (hS : S ⊆ m.support) (V : WordFamily (fun i => m i))
    (hV : content V = m) (hP : S.image (tau m V) = S) :
    content (pref m S hS V) = kSub m S := by
  have happ : append m S hS (fun i : S => permOf (tau m V) S hP i) (pref m S hS V) = V :=
    append_pref_perm hS V hP
  have hc := content_append hS (fun i : S => permOf (tau m V) S hP i) (pref m S hS V)
  rw [happ, hV, letters_perm] at hc
  have hci : ∀ i, m i = content (pref m S hS V) i + one S i := by
    intro i
    have h' := congrArg (fun f : Fin n →₀ ℕ => f i) hc
    rwa [Finsupp.add_apply] at h'
  ext i
  have h' := hci i
  rw [one_apply] at h'
  by_cases hi : i ∈ S
  · rw [if_pos hi] at h'
    rw [kSub_of_mem hi]
    omega
  · rw [if_neg hi, add_zero] at h'
    rw [kSub_of_not_mem hi]
    exact h'.symm

/-- The sign of the permutation induced by `τ` on `S`, as an element of `R`, with value
`0` when `S` is not `τ`-invariant. -/
def sgnR (τ : Fin n → Fin n) (S : Finset (Fin n)) : R :=
  if h : S.image τ = S then (Equiv.Perm.sign (permOf τ S h) : R) else 0

/-- The reindexing identity for a fixed `S`: the signed word sum equals the signed sum
over full families whose last-letter map is invariant on `S`. -/
theorem sum_perm_words (hS : S ⊆ m.support) :
    (∑ σ : Equiv.Perm S, ∑ W : WordFamily (kSub m S),
        (if content W = kSub m S then
          (Equiv.Perm.sign σ : R) * (∏ i : S, A i (σ i)) * weight A W
        else 0))
      = ∑ V : WordFamily (fun i => m i),
          if content V = m then weight A V * sgnR (tau m V) S else 0 := by
  classical
  have hleft : (∑ σ : Equiv.Perm S, ∑ W : WordFamily (kSub m S),
        (if content W = kSub m S then
          (Equiv.Perm.sign σ : R) * (∏ i : S, A i (σ i)) * weight A W
        else 0))
      = ∑ x : Equiv.Perm S × WordFamily (kSub m S),
          if content x.2 = kSub m S then
            (Equiv.Perm.sign x.1 : R) * (∏ i : S, A i (x.1 i)) * weight A x.2
          else 0 := by
    rw [← Finset.sum_product (f := fun x : Equiv.Perm S × WordFamily (kSub m S) =>
      if content x.2 = kSub m S then
        (Equiv.Perm.sign x.1 : R) * (∏ i : S, A i (x.1 i)) * weight A x.2
      else 0)]
    rw [Finset.univ_product_univ]
  rw [hleft]
  have hL2 : (∑ x : Equiv.Perm S × WordFamily (kSub m S),
        if content x.2 = kSub m S then
          (Equiv.Perm.sign x.1 : R) * (∏ i : S, A i (x.1 i)) * weight A x.2
        else 0)
      = ∑ x ∈ Finset.univ.filter
          (fun x : Equiv.Perm S × WordFamily (kSub m S) => content x.2 = kSub m S),
          (Equiv.Perm.sign x.1 : R) * (∏ i : S, A i (x.1 i)) * weight A x.2 := by
    rw [← Finset.sum_filter (s := Finset.univ)
      (p := fun x : Equiv.Perm S × WordFamily (kSub m S) => content x.2 = kSub m S)]
  rw [hL2]
  have hR2 : (∑ V : WordFamily (fun i => m i),
        if content V = m then weight A V * sgnR (tau m V) S else 0)
      = ∑ V ∈ Finset.univ.filter (fun V : WordFamily (fun i => m i) => content V = m),
          weight A V * sgnR (tau m V) S := by
    have h := Finset.sum_filter (s := (Finset.univ : Finset (WordFamily (fun i => m i))))
      (p := fun V : WordFamily (fun i => m i) => content V = m)
      (f := fun V => weight A V * sgnR (tau m V) S)
    simpa using h.symm
  rw [hR2]
  have hsub : (∑ V ∈ Finset.univ.filter (fun V : WordFamily (fun i => m i) => content V = m),
        weight A V * sgnR (tau m V) S)
      = ∑ V ∈ Finset.univ.filter (fun V : WordFamily (fun i => m i) =>
          content V = m ∧ S.image (tau m V) = S), weight A V * sgnR (tau m V) S := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro V hV
      rw [Finset.mem_filter] at hV ⊢
      exact ⟨Finset.mem_univ _, hV.2.1⟩
    · intro V hVt hVnotin
      rw [Finset.mem_filter] at hVt
      have hP : ¬ S.image (tau m V) = S := by
        intro hc
        exact hVnotin (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hVt.2, hc⟩)
      rw [sgnR, dif_neg hP, mul_zero]
  rw [hsub]
  refine Finset.sum_bij'
    (fun a _ => append m S hS (fun i => a.1 i) a.2)
    (fun V hV => (permOf (tau m V) S (Finset.mem_filter.mp hV).2.2, pref m S hS V))
    (fun a ha => ?_) (fun V hV => ?_) (fun a ha => ?_) (fun V hV => ?_) (fun a ha => ?_)
  · -- membership of the image
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, content_append_perm hS a.1 a.2 ha.2, image_tau_append hS a.1 a.2⟩
  · -- membership of the inverse image
    rw [Finset.mem_filter] at hV ⊢
    exact ⟨Finset.mem_univ _, content_pref hS V hV.2.1 hV.2.2⟩
  · -- left inverse
    rw [Finset.mem_filter] at ha
    apply Prod.ext
    · ext i
      rw [permOf_apply]
      exact tau_append hS _ _ i.2
    · exact pref_append hS _ _
  · -- right inverse
    rw [Finset.mem_filter] at hV
    exact append_pref_perm hS V hV.2.2
  · -- the summands agree
    rw [Finset.mem_filter] at ha
    have hp : permOf (tau m (append m S hS (fun i => a.1 i) a.2)) S
        (image_tau_append hS a.1 a.2) = a.1 := by
      ext i
      rw [permOf_apply]
      exact tau_append hS _ _ i.2
    show (Equiv.Perm.sign a.1 : R) * (∏ i : S, A i (a.1 i)) * weight A a.2
      = weight A (append m S hS (fun i => a.1 i) a.2)
          * sgnR (tau m (append m S hS (fun i => a.1 i) a.2)) S
    rw [sgnR, dif_pos (image_tau_append hS a.1 a.2), hp, weight_append hS]
    ring
end ContentWeight

end

end MacMahon
