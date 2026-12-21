import Mathlib

/-!
# Integrality of the minimum permanent on constant-line-sum nonnegative integer matrices

Source: https://yair-lavi.com/mincs-list/conjecture-24/
Credit: @JieMing-0625

For integers `1 ≤ k ≤ n`, let `Λ̄_n^k` be the finite set of all `n × n` matrices with
nonnegative integer entries whose every row sum and every column sum equals `k`, and let
`Λ_n^k ⊆ Λ̄_n^k` be the subset of matrices whose entries all lie in `{0, 1}`.
The conjecture asks whether, for all `1 ≤ k ≤ n`, the permanent attains its minimum
over `Λ̄_n^k` at a `(0, 1)`-matrix, i.e. whether
  min_{A ∈ Λ̄_n^k} per(A) = min_{A ∈ Λ_n^k} per(A).
-/

namespace OMA.S_minc_integer_regular_minimum_permanent

/-- An `n × n` matrix of natural numbers with every row sum and every column sum equal to `k`. -/
def IsLineRegular (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i, ∑ j, A i j = k) ∧ (∀ j, ∑ i, A i j = k)

/-- An `n × n` matrix of natural numbers whose entries are all `0` or `1`. -/
def IsZeroOne (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

theorem main :
    ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k A →
        ∃ B : Matrix (Fin n) (Fin n) ℕ,
          IsLineRegular n k B ∧ IsZeroOne n B ∧
            Matrix.permanent B ≤ Matrix.permanent A := by
  sorry

end OMA.S_minc_integer_regular_minimum_permanent