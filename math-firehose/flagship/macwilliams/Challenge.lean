import Mathlib

/-- Hamming weight of a vector `c : Fin n → F`. -/
noncomputable def hammingWt {F : Type*} [Zero F] {n : ℕ} (c : Fin n → F) : ℕ :=
  by classical exact (Finset.univ.filter fun i : Fin n => c i ≠ 0).card

/-- Weight enumerator of a linear code `C : Submodule F (Fin n → F)` at `(x, y) ∈ ℂ × ℂ`. -/
noncomputable def weightEnum {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (x y : ℂ) : ℂ :=
  ∑ c : C, x ^ (n - hammingWt (c : Fin n → F)) * y ^ hammingWt (c : Fin n → F)

/-- Euclidean dual code `C⊥ = {v | ∀ c ∈ C, ∑ i, v i * c i = 0}`. -/
def dualCode {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v | ∀ c ∈ C, ∑ i : Fin n, v i * c i = 0}
  add_mem' := fun {u v} hu hv => by
    intro c hc
    have hsum : ∑ i : Fin n, (u i + v i) * c i = (∑ i, u i * c i) + ∑ i, v i * c i := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsum, hu c hc, hv c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := fun a {v} hv => by
    intro c hc
    have hsum : ∑ i : Fin n, (a * v i) * c i = a * ∑ i, v i * c i := by
      simp only [mul_assoc, Finset.mul_sum]
    rw [hsum, hv c hc, mul_zero]

/-- **MacWilliams identities (1963)** for any linear code over any finite field `F` of size `q`. -/
theorem macwilliams_identity
    {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (x y : ℂ) :
    weightEnum (dualCode C) x y =
      (Nat.card C : ℂ)⁻¹ *
        weightEnum C (x + ((Fintype.card F : ℂ) - 1) * y) (x - y) := by
  sorry
