import Solution.MacMahon.Basic

open scoped BigOperators

/-!
# MacMahon's Master Theorem: auxiliary lemmas

Each lemma is a node of the DAG in `PROOF_PLAN.md`.
-/

namespace MacMahon

variable {R : Type*} [CommRing R] {n : ℕ}

/-- M01: the determinant `det (1 - diag x * A)` has constant coefficient `1`
(at `x = 0` it is `det 1 = 1`). -/
theorem constantCoeff_det_one_sub_diagonal_mul (A : Matrix (Fin n) (Fin n) R) :
    MvPowerSeries.constantCoeff
      (Matrix.det (1 - Matrix.diagonal
        (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
        A.map MvPowerSeries.C)) = 1 := by
  rw [RingHom.map_det]
  have h : (MvPowerSeries.constantCoeff :
        MvPowerSeries (Fin n) R →+* R).mapMatrix
      (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
        A.map MvPowerSeries.C) = 1 := by
    ext i j
    simp [Matrix.map_apply, Matrix.diagonal, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, MvPowerSeries.constantCoeff_X]
  rw [h, Matrix.det_one]

/-- M01b: the power-series inverse of the determinant has constant coefficient
`1`; this is what makes `invOfUnit ... 1` the genuine inverse. -/
theorem constantCoeff_invOfUnit_det_one_sub_diagonal_mul (A : Matrix (Fin n) (Fin n) R) :
    MvPowerSeries.constantCoeff
      (MvPowerSeries.invOfUnit
        (Matrix.det (1 - Matrix.diagonal
          (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
          A.map MvPowerSeries.C)) 1) = 1 := by
  rw [MvPowerSeries.constantCoeff_invOfUnit]
  rfl

end MacMahon
