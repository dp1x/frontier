import Mathlib

import Solution.MacMahon.Assembly

open scoped BigOperators

/-!
# MacMahon's Master Theorem

The proof is decomposed in `PROOF_PLAN.md`; `Solution/MacMahon/Assembly.lean`
contains the coefficient-wise argument and the final inverse identification.
-/

/-- MacMahon's Master Theorem (1916). -/
theorem macmahon_master {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m
        (MvPowerSeries.invOfUnit
          (Matrix.det (1 - Matrix.diagonal
              (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
            A.map MvPowerSeries.C)) 1)
      = MvPowerSeries.coeff m
          (∏ i, (∑ j, MvPowerSeries.C (A i j) * MvPowerSeries.X j) ^ (m i)) := by
  have hD : MacMahon.masterDet A = Matrix.det (1 - Matrix.diagonal
      (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * A.map MvPowerSeries.C) := rfl
  rw [← hD, ← MacMahon.macmahonSeries_eq_invOfUnit A, MvPowerSeries.coeff_apply]
  rfl
