import Mathlib

/-!
# The determinant as a function on square matrices

Source: https://mathoverflow.net/questions/306032
Credit: @vince-gonzalez

The post asks whether there are two symplectic structures on the space of real $2n \times 2n$
matrices making the determinant completely integrable as a Hamiltonian.

Formalized here are the algebraic properties of the function the post wants to treat as a
Hamiltonian: the determinant is multiplicative, it is unchanged by transposition, and a matrix is
invertible exactly when its determinant is a unit. The last is what makes the level set where the
determinant vanishes the natural singular locus for such a Hamiltonian.

NOT captured: the symplectic structures, the Poisson bracket, complete integrability, and the
existence question the post poses.
-/

namespace OMA.S_mo_306032

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    (A * B).det = A.det * B.det ∧ A.transpose.det = A.det ∧ (IsUnit A ↔ IsUnit A.det) := by
  sorry

end OMA.S_mo_306032
