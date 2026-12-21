import Mathlib

/-!
# Marcus's block-permanent inequality for Hermitian positive semidefinite matrices

Source: https://yair-lavi.com/mincs-list/conjecture-9/
Credit: @JieMing-0625

For integers `m ≥ 1` and `k ≥ 1`, let `A ∈ ℂ^{(mk) × (mk)}` be Hermitian positive
semidefinite and partitioned into `m²` contiguous `k × k` blocks `A_{i,j}`.  Let
`G ∈ ℂ^{m × m}` be the matrix whose `(i,j)` entry is `per(A_{i,j})`, where `per` is the
permanent.  The conjecture states that `per(A) ≥ per(G)`, and that when `k ≥ 2` and every
diagonal block `A_{i,i}` is positive definite, equality holds if and only if `A` is
block-diagonal (`A_{i,j} = 0` for all `i ≠ j`).

The source states that `per(A)` and `per(G)` are real because `A` and `G` are Hermitian;
the inequalities below compare their real parts in `ℂ`.
-/

open Matrix

namespace OMA.S_minc_marcus_block_permanent_inequality

/-- A complex matrix is Hermitian positive semidefinite when it is Hermitian and every
quadratic form `xᴴ * A * x` has nonnegative real part. -/
def IsHermitianPSD {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : n → ℂ,
    0 ≤ (∑ i : n, star (x i) * ∑ j : n, A i j * x j).re

/-- A complex matrix is Hermitian positive definite when it is Hermitian and every
nonzero quadratic form `xᴴ * A * x` has positive real part. -/
def IsHermitianPD {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : n → ℂ, x ≠ 0 →
    0 < (∑ i : n, star (x i) * ∑ j : n, A i j * x j).re

/-- The `(i,j)` contiguous `k × k` block of an `(m*k) × (m*k)` matrix, using zero-based
`Fin m` and `Fin k` indices. -/
def block {m k : ℕ} (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (i j : Fin m) : Matrix (Fin k) (Fin k) ℂ :=
  fun r s => A (i, r) (j, s)

/-- The `m × m` block-permanent matrix `G`, with entries `per(A_{i,j})`. -/
noncomputable def blockPermanentMatrix {m k : ℕ}
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => Matrix.permanent (block A i j)

theorem main :
    (∀ (m k : ℕ), 1 ≤ m → 1 ≤ k →
      ∀ A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ,
        IsHermitianPSD A →
          (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re) ∧
    (∀ (m k : ℕ), 1 ≤ m → 2 ≤ k →
      ∀ A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ,
        IsHermitianPSD A →
          (∀ i : Fin m, IsHermitianPD (block A i i)) →
            ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
              ∀ i j : Fin m, i ≠ j → block A i j = 0)) := by
  sorry

end OMA.S_minc_marcus_block_permanent_inequality