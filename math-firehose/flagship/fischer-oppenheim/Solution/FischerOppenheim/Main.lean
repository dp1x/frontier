import Solution.FischerOppenheim.Fischer
import Solution.FischerOppenheim.Oppenheim

open scoped Matrix ComplexOrder

namespace FischerOppenheim

theorem fischer_and_oppenheim_aux :
    (∀ {m n : ℕ}
      (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
      (C : Matrix (Fin n) (Fin n) ℂ),
      (Matrix.fromBlocks A B Bᴴ C).PosSemidef →
      ((Matrix.fromBlocks A B Bᴴ C).det).re ≤ (A.det).re * (C.det).re) ∧
    (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ),
      A.PosSemidef → B.PosSemidef →
      (A.det).re * ∏ i : Fin n, (B i i).re ≤ ((A.hadamard B).det).re) := by
  refine ⟨?_, ?_⟩
  · intro m n A B C hM
    exact fischer_posSemidef A B C hM
  · intro n A B hA hB
    exact oppenheim_posSemidef A B hA hB

end FischerOppenheim
