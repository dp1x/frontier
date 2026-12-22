import Mathlib

open scoped BigOperators
open Finset

namespace MacMahon

variable {R : Type*} [CommRing R] {n : ℕ}

/-! Temporary API probe: each `example` tests one name/signature. -/

-- polynomial support membership
example (p : Polynomial ℤ) (k : ℕ) : k ∈ p.support ↔ p.coeff k ≠ 0 :=
  Polynomial.mem_support_iff
example (p : Polynomial ℤ) (k : ℕ) : k ∈ p.support ↔ p.coeff k ≠ 0 :=
  Finsupp.mem_support_iff
example (p : Polynomial ℤ) (k : ℕ) : k ∈ p.support ↔ p.coeff k ≠ 0 := by simp
example (p : Polynomial ℤ) : p.sum (fun e a => a) = ∑ n ∈ p.support, p.coeff n := rfl

-- matrix
example (f : ℕ →+* ℤ) (M : Matrix (Fin 3) (Fin 3) ℕ) : (M.map f).det = f M.det :=
  Matrix.det_map f M

end MacMahon
