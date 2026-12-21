import Mathlib

/-!
# Gram matrices are Hermitian

Source: https://mathoverflow.net/questions/158669
Credit: @vince-gonzalez

The post asks for algorithms computing the gap between the smallest positive eigenvalues of
symmetric sparse matrices.

Formalized here is the property that makes those eigenvalues real and the gap well defined: for any
real matrix $A$, both $A^*A$ and $AA^*$ are Hermitian. Symmetric matrices are exactly the
self-adjoint ones in this sense, and the spectral theorem for them is what the algorithms in the
post compute with.

NOT captured: sparsity, the eigenvalue algorithms themselves, their complexity, and the gap between
the smallest positive eigenvalues the post wants to compute.
-/

namespace OMA.S_mo_158669

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    ((Matrix.conjTranspose A) * A).IsHermitian ∧ (A * (Matrix.conjTranspose A)).IsHermitian := by
  sorry

end OMA.S_mo_158669
