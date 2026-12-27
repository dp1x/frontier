import Mathlib

open scoped Classical

/-!
# Basic definitions for MacWilliams identities

Hamming weight, weight enumerator, and Euclidean dual code, with basic
product and character-sum lemmas.
-/

/-- Hamming weight of a vector `c : Fin n → F`. -/
noncomputable def hammingWt {F : Type*} [Zero F] {n : ℕ} (c : Fin n → F) : ℕ :=
  by classical exact (Finset.univ.filter fun i : Fin n => c i ≠ 0).card

/-- Weight enumerator of a linear code at `(x, y) ∈ ℂ × ℂ`. -/
noncomputable def weightEnum {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (x y : ℂ) : ℂ :=
  by classical exact
    ∑ c : C, x ^ (n - hammingWt (c : Fin n → F)) * y ^ hammingWt (c : Fin n → F)

/-- Euclidean dual code. -/
def dualCode {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v | ∀ c ∈ C, ∑ i : Fin n, v i * c i = 0}
  add_mem' := fun {u v} hu hv => by
    intro c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hu c hc, hv c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := fun a {v} hv => by
    intro c hc
    have hsum : ∑ i : Fin n, a * v i * c i = a * ∑ i, v i * c i := by
      simp only [mul_assoc, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hsum, hv c hc, mul_zero]

namespace MacWilliams

theorem hammingWt_eq_card {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (c : Fin n → F) :
    hammingWt c = (Finset.univ.filter fun i : Fin n => c i ≠ 0).card := by
  classical
  unfold hammingWt
  congr 1
  ext i
  simp

/-- Product of the coordinate factors equals the monomial weight term. -/
theorem prod_ite_eq_pow {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (x y : ℂ)
    (c : Fin n → F) :
    (∏ i : Fin n, if c i = 0 then x else y) =
      x ^ (n - hammingWt c) * y ^ hammingWt c := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hwt : hammingWt c = (Finset.univ.filter fun i : Fin n => c i ≠ 0).card :=
    hammingWt_eq_card c
  have hnot : (Finset.univ.filter fun i : Fin n => ¬ c i = 0) =
      (Finset.univ.filter fun i : Fin n => c i ≠ 0) := by
    ext i
    simp
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => c i = 0)
  simp only [Finset.card_univ, Fintype.card_fin, hnot] at hcard
  have h0 : (Finset.univ.filter fun i : Fin n => c i = 0).card =
      n - (Finset.univ.filter fun i : Fin n => c i ≠ 0).card := by
    omega
  rw [hwt, hnot, ← h0]

/-- An additive character maps a finite sum to a product of values. -/
theorem char_map_sum_univ {F : Type*} [AddCommGroup F] {ψ : AddChar F ℂ} {n : ℕ}
    (f : Fin n → F) : ψ (∑ i : Fin n, f i) = ∏ i : Fin n, ψ (f i) := by
  classical
  have h : ∀ s : Finset (Fin n), ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  simpa using h Finset.univ

end MacWilliams
