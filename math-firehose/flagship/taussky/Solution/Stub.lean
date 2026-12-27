import Mathlib

/-- A square matrix `A` is *irreducible* (strongly connected off-diagonal support graph). -/
def MatrixIrreducible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ A a b ≠ 0) i j

/-- **Taussky's theorem (1948).** An irreducible, weakly diagonally dominant complex matrix
    with at least one strictly diagonally dominant row is invertible. -/
theorem taussky_invertible {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hIrr : MatrixIrreducible A)
    (hWeak : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖)
    (hStrict : ∃ i₀ : Fin n, ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ < ‖A i₀ i₀‖) :
    IsUnit A.det := by
  sorry
