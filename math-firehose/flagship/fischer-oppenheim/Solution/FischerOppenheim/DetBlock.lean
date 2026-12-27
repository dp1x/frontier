import Solution.FischerOppenheim.SchurProduct

open scoped Matrix Classical ComplexOrder MatrixOrder
open Matrix

namespace FischerOppenheim

lemma fromBlocks_hadamard {ι κ : Type*} (A A' : Matrix ι ι ℂ)
    (B B' : Matrix ι κ ℂ) (C C' : Matrix κ ι ℂ) (D D' : Matrix κ κ ℂ) :
    (Matrix.fromBlocks A B C D).hadamard (Matrix.fromBlocks A' B' C' D') =
      Matrix.fromBlocks (A.hadamard A') (B.hadamard B')
        (C.hadamard C') (D.hadamard D') := by
  ext i j
  cases i <;> cases j <;> rfl

lemma add_hadamard_left {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ) :
    (A + B).hadamard C = A.hadamard C + B.hadamard C := by
  ext i j
  simp [Matrix.hadamard, Matrix.add_apply, add_mul]

lemma zero_hadamard {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    (0 : Matrix ι ι ℂ).hadamard B = 0 := by
  ext i j
  simp [Matrix.hadamard]

lemma det_add_last_entry {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (c : ℂ) :
    (M.updateRow (Fin.last n)
        (M (Fin.last n) + Pi.single (Fin.last n) c)).det =
      M.det + c * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  classical
  let i : Fin (n + 1) := Fin.last n
  let v : Fin (n + 1) → ℂ := Pi.single i c
  rw [Matrix.det_updateRow_add M i (M i) v]
  have hself : (M.updateRow i (M i)).det = M.det := by
    rw [Matrix.updateRow_eq_self]
  rw [hself]
  have hdetv : (M.updateRow i v).det =
      c * (M.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_row (M.updateRow i v) i]
    rw [Finset.sum_eq_single i]
    · have hrow : (M.updateRow i v) i i = c := by
        simp [Matrix.updateRow, v, Pi.single]
      have hsucc : i.succAbove = Fin.castSucc := by
        simpa [i] using (Fin.succAbove_last (n := n))
      have hminor : (M.updateRow i v).submatrix i.succAbove i.succAbove =
          M.submatrix Fin.castSucc Fin.castSucc := by
        rw [hsucc]
        ext a b
        have hne : Fin.castSucc a ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
        simp [Matrix.submatrix, Matrix.updateRow, hne]
      have hsign : (-1 : ℂ) ^ ((i : ℕ) + (i : ℕ)) = 1 := by
        have hi : (i : ℕ) = n := rfl
        rw [hi]
        have hn : n + n = 2 * n := by omega
        rw [hn, pow_mul]
        norm_num
      rw [hrow, hminor]
      have hsign' : (-1 : ℂ) ^ ((i : ℕ) + (i : ℕ)) = 1 := hsign
      rw [hsign']
      ring
    · intro j _ hj
      simp [Matrix.updateRow, v, Pi.single, hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdetv]

end FischerOppenheim
