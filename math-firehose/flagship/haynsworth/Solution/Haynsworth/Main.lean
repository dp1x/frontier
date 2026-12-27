import Solution.Haynsworth.Blocks

open scoped Matrix Classical
open Matrix

namespace Haynsworth

theorem haynsworth_main {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hC : C.IsHermitian) (hAinv : IsUnit A.det) :
    let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
      Matrix.fromBlocks A B Bᴴ C
    let S : Matrix (Fin n) (Fin n) ℂ := C - Bᴴ * A⁻¹ * B
    ∃ (hM : M.IsHermitian) (hS : S.IsHermitian),
      posInertia M hM = posInertia A hA + posInertia S hS ∧
      negInertia M hM = negInertia A hA + negInertia S hS ∧
      zeroInertia M hM = zeroInertia A hA + zeroInertia S hS := by
  classical
  let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ := Matrix.fromBlocks A B Bᴴ C
  let S : Matrix (Fin n) (Fin n) ℂ := C - Bᴴ * A⁻¹ * B
  change ∃ (hM : M.IsHermitian) (hS : S.IsHermitian),
    posInertia M hM = posInertia A hA + posInertia S hS ∧
    negInertia M hM = negInertia A hA + negInertia S hS ∧
    zeroInertia M hM = zeroInertia A hA + zeroInertia S hS
  have hAinvH : (A⁻¹).IsHermitian := hA.inv
  have hM : M.IsHermitian := hA.fromBlocks rfl hC
  have hS : S.IsHermitian := hC.sub (isHermitian_conjTranspose_mul_mul B hAinvH)
  let P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (-(A⁻¹ * B)) 0 1
  have hP' : Pᴴ = Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0
      (-(Bᴴ * A⁻¹)) (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [P, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_mul, hAinvH.eq]
  have hPdet : P.det = 1 := by
    simp [P]
  have hPunit : IsUnit P.det := by
    rw [hPdet]
    exact isUnit_one
  have hPMP : Pᴴ * M * P = Matrix.fromBlocks A 0 0 S := by
    rw [hP']
    dsimp only [P, M, S]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        add_zero]
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        add_zero, Matrix.mul_neg, Matrix.mul_nonsing_inv_cancel_left A B hAinv,
        neg_add_cancel]
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
        add_zero, Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAinv,
        neg_add_cancel]
    · have hU21 : (-(Bᴴ * A⁻¹)) * A + (1 : Matrix (Fin n) (Fin n) ℂ) * Bᴴ = 0 := by
        rw [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul A hAinv, Matrix.mul_one, neg_add_cancel]
      have hU22 : (-(Bᴴ * A⁻¹)) * B + (1 : Matrix (Fin n) (Fin n) ℂ) * C = S := by
        dsimp only [S]
        rw [Matrix.neg_mul, Matrix.one_mul, sub_eq_add_neg]
        exact add_comm _ _
      rw [hU21, hU22, Matrix.zero_mul, Matrix.mul_one, zero_add]
  have hBlock : (Matrix.fromBlocks A 0 0 S).IsHermitian := hA.fromBlocks (by simp) hS
  have hposM : posInertia M hM = posInertia A hA + posInertia S hS := by
    have hconv := (posInertia_conj P hPunit hM).symm
    calc posInertia M hM = posInertia (Pᴴ * M * P) _ := hconv
      _ = posInertia (Matrix.fromBlocks A 0 0 S) hBlock := by simp only [hPMP]
      _ = posInertia A hA + posInertia S hS :=
          posInertia_fromBlocks_add A S hA hS hBlock
  have hnegM : negInertia M hM = negInertia A hA + negInertia S hS := by
    have hconv := (negInertia_conj P hPunit hM).symm
    calc negInertia M hM = negInertia (Pᴴ * M * P) _ := hconv
      _ = negInertia (Matrix.fromBlocks A 0 0 S) hBlock := by simp only [hPMP]
      _ = negInertia A hA + negInertia S hS :=
          negInertia_fromBlocks_add A S hA hS hBlock
  have hzeroM : zeroInertia M hM = zeroInertia A hA + zeroInertia S hS := by
    have hconv := (zeroInertia_conj P hPunit hM).symm
    calc zeroInertia M hM = zeroInertia (Pᴴ * M * P) _ := hconv
      _ = zeroInertia (Matrix.fromBlocks A 0 0 S) hBlock := by simp only [hPMP]
      _ = zeroInertia A hA + zeroInertia S hS :=
          zeroInertia_fromBlocks_add A S hA hS hBlock
  exact ⟨hM, hS, hposM, hnegM, hzeroM⟩

end Haynsworth
