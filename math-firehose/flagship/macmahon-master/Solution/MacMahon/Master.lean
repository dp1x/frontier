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
    fun d => Fin.snoc (fun e => W i (Fin.cast (kSub_of_mem h).symm e)) (σ ⟨i, h⟩)
      (Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm d)
  else
    fun d => W i (Fin.cast (kSub_of_not_mem h) d)

/-- The prefix of a word family, dropping the last letter at every `i ∈ S`. -/
def prefixAt (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (hS : S ⊆ m.support)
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
def prefix (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (hS : S ⊆ m.support)
    (V : WordFamily (fun i => m i)) : WordFamily (kSub m S) :=
  fun i => prefixAt m S hS V i

lemma append_apply_of_mem (hS : S ⊆ m.support) (σ : (i : S) → Fin n)
    (W : WordFamily (kSub m S)) {i : Fin n} (h : i ∈ S) (d : Fin (m i)) :
    append m S hS σ W i d =
      Fin.snoc (fun e => W i (Fin.cast (kSub_of_mem h).symm e)) (σ ⟨i, h⟩)
        (Fin.cast (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h)))).symm d) := by
  simp only [append, appendAt, dif_pos h]

lemma append_apply_of_not_mem (hS : S ⊆ m.support) (σ : (i : S) → Fin n)
    (W : WordFamily (kSub m S)) {i : Fin n} (h : i ∉ S) (d : Fin (m i)) :
    append m S hS σ W i d = W i (Fin.cast (kSub_of_not_mem h) d) := by
  simp only [append, appendAt, dif_neg h]

lemma prefix_apply_of_mem (hS : S ⊆ m.support) (V : WordFamily (fun i => m i))
    {i : Fin n} (h : i ∈ S) (d : Fin (kSub m S i)) :
    prefix m S hS V i d = V i (Fin.cast
      (Nat.sub_one_add_one (ne_of_gt (pos_of_mem_support (hS h))))
      (Fin.castSucc (Fin.cast (kSub_of_mem h) d))) := by
  simp only [prefix, prefixAt, dif_pos h]

lemma prefix_apply_of_not_mem (hS : S ⊆ m.support) (V : WordFamily (fun i => m i))
    {i : Fin n} (h : i ∉ S) (d : Fin (kSub m S i)) :
    prefix m S hS V i d = V i (Fin.cast (kSub_of_not_mem h) d) := by
  simp only [prefix, prefixAt, dif_neg h]

end

end MacMahon
