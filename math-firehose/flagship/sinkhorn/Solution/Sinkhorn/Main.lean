import Solution.Sinkhorn.Uniqueness
import Solution.Sinkhorn.Existence

/-- **Sinkhorn's theorem** (Sinkhorn 1964).  Let `A` be a square matrix with strictly positive
real entries.  Then there are positive diagonal matrices `diagonal r` and `diagonal s` such that
`diagonal r * A * diagonal s` is doubly stochastic, and the scaling is unique up to the
one-parameter ambiguity `(r, s) ↦ (c • r, c⁻¹ • s)`. -/
theorem sinkhorn {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ (r s : Fin n → ℝ), (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧
      (Matrix.diagonal r * A * Matrix.diagonal s ∈ doublyStochastic ℝ (Fin n)) ∧
      (∀ r' s' : Fin n → ℝ, (∀ i, 0 < r' i) → (∀ j, 0 < s' j) →
        Matrix.diagonal r' * A * Matrix.diagonal s' ∈ doublyStochastic ℝ (Fin n) →
        ∃ c : ℝ, 0 < c ∧ (∀ i, r' i = c * r i) ∧ (∀ j, s' j = c⁻¹ * s j)) := by
  obtain ⟨r, s, hr, hs, hB⟩ := Sinkhorn.exists_scaling hn A hA
  exact ⟨r, s, hr, hs, hB, fun r' s' hr' hs' hB' =>
    Sinkhorn.uniqueness hn A hA r s r' s' hr hs hr' hs' hB hB'⟩
