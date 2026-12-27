import Solution.Taussky.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem taussky_invertible {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hIrr : MatrixIrreducible A)
    (hWeak : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖)
    (hStrict : ∃ i₀ : Fin n, ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ < ‖A i₀ i₀‖) :
    IsUnit A.det := by
  exact Taussky.taussky_invertible_aux hn A hIrr hWeak hStrict
