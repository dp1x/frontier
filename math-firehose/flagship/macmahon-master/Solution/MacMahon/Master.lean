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

end

end MacMahon
