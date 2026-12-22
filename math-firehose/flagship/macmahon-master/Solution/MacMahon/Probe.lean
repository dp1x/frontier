import Mathlib

open scoped BigOperators
open Finset

namespace MacMahon

variable {R : Type*} [CommRing R] {n : ℕ}

/-! Temporary API probe: each `example` tests one name/signature. -/

-- Finsupp addition application
example (f g : Fin 3 →₀ ℕ) (j : Fin 3) : (f + g) j = f j + g j := by rw [Finsupp.add_apply]

-- product lemmas
example (s : Finset (Fin 3)) (f : Fin 3 → ℕ) (b : ℕ) (h : ∀ x ∈ s, f x = b) :
    ∏ x ∈ s, f x = b ^ s.card := Finset.prod_eq_pow_card (s := s) (f := f) (b := b) h
example (s : Finset (Fin 3)) (a : ℕ) (f : Fin 3 → ℕ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := Finset.prod_pow_eq_pow_sum s f a

-- polynomial support
example (p : Polynomial ℤ) (k : ℕ) (hk : k ∉ p.support) : p.coeff k = 0 :=
  Function.notMem_support.mp hk
example (p : Polynomial ℤ) (k : ℕ) (hk : p.coeff k ≠ 0) : k ∈ p.support := by
  by_contra h
  exact hk (Function.notMem_support.mp h)
example (p : Polynomial ℤ) : p.sum (fun e a => a) = ∑ n ∈ p.support, p.coeff n := rfl

-- matrix
example (f : ℕ →+* ℤ) (M : Matrix (Fin 3) (Fin 3) ℕ) : (M.map f).det = f M.det :=
  Matrix.det_map f M
example (f : ℕ →+* ℤ) (M : Matrix (Fin 3) (Fin 3) ℕ) : f.mapMatrix M = M.map f :=
  RingHom.mapMatrix_apply f M

-- attach
example (s : Finset (Fin 3)) : (Finset.univ : Finset s) = s.attach := Finset.univ_eq_attach s
example (s : Finset (Fin 3)) (f : Fin 3 → ℕ) : ∏ i ∈ s.attach, f i = ∏ i ∈ s, f i :=
  Finset.prod_attach s f

end MacMahon
