import Mathlib

open scoped BigOperators
open Finset

namespace MacMahon

variable {R : Type*} [CommRing R] {n : ℕ}

/-! Temporary API probe: each `example` tests one name/signature. -/

-- product lemmas
example (s : Finset (Fin 3)) (f : Fin 3 → ℕ) (b : ℕ) (h : ∀ x ∈ s, f x = b) :
    ∏ x ∈ s, f x = b ^ s.card := Finset.prod_eq_pow_card (s := s) (f := f) (b := b) h
example (s : Finset (Fin 3)) (a : ℕ) (f : Fin 3 → ℕ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := Finset.prod_pow_eq_pow_sum s f a

-- empty
example (s : Finset (Fin 3)) : ¬s.Nonempty ↔ s = ∅ := Finset.not_nonempty_iff_eq_empty
example (s : Finset (Fin 3)) : s = ∅ ↔ ∀ x, x ∉ s := by simp

-- card of a Finset type
example (s : Finset (Fin 3)) : Fintype.card s = s.card := by simp

-- polynomial
example (p : Polynomial ℕ) (k : ℕ) (hk : k ∉ p.support) : p.coeff k = 0 :=
  Polynomial.notMem_support.mp hk
example (p : Polynomial ℕ) (k : ℕ) (hk : p.coeff k ≠ 0) : k ∈ p.support :=
  Polynomial.mem_support_iff.mpr hk
example (p : Polynomial ℕ) : p.sum (fun e a => a) = ∑ n ∈ p.support, p.coeff n := rfl

-- matrix
example (f : ℕ →+* ℤ) (M : Matrix (Fin 3) (Fin 3) ℕ) : (M.map f).det = f M.det :=
  Matrix.det_map f M
example (f : ℕ →+* ℤ) (M : Matrix (Fin 3) (Fin 3) ℕ) : (f.mapMatrix M).det = f M.det := by
  rw [← RingHom.map_det]
example (f : ℕ →+* ℤ) (M : Matrix (Fin 3) (Fin 3) ℕ) (i j : Fin 3) :
    f.mapMatrix M i j = f (M i j) := RingHom.mapMatrix_apply

-- attach
example (s : Finset (Fin 3)) : (Finset.univ : Finset s) = s.attach := Finset.univ_eq_attach s
example (s : Finset (Fin 3)) (f : Fin 3 → ℕ) : ∏ i ∈ s.attach, f i = ∏ i ∈ s, f i :=
  Finset.prod_attach s f

end MacMahon
