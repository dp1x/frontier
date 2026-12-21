import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Real.Basic

/-!
# Brualdi's cohesiveness question for an almost-all-ones matrix

Source: Brualdi's family `C_n`, discussed under Problem 14 of Minc's list,
https://yair-lavi.com/mincs-list/problem-14/ and in the update by Cheon and
Wanless, https://doi.org/10.1016/j.laa.2005.02.030.

The support `C_n` includes every position except the diagonal positions other
than the first. The conjecture asks whether for every `n ≥ 4` the permanent on
its doubly stochastic face is minimized by a matrix positive at every allowed
position, that is, in the relative interior of the face.
-/

namespace OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix

/-- Off-diagonal positions and the first diagonal position belong to `C_n`. -/
def Allowed {n : ℕ} (i j : Fin n) : Prop := i ≠ j ∨ i.val = 0

/-- The doubly stochastic face with the support constraints of `C_n`. -/
def InFace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧
  (∀ i, ∑ j, X i j = 1) ∧
  (∀ j, ∑ i, X i j = 1) ∧
  (∀ i j, ¬ Allowed i j → X i j = 0)

theorem main : ∀ n : ℕ, 4 ≤ n →
    ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      InFace Y ∧ (∀ i j, Allowed i j → 0 < Y i j) ∧
        ∀ X : Matrix (Fin n) (Fin n) ℝ, InFace X → Y.permanent ≤ X.permanent := by
  sorry

end OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix
