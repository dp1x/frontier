import Mathlib

import Solution.MacMahon.DetAux
import Solution.MacMahon.Words
import Solution.MacMahon.DetExpand

open scoped BigOperators

/-!
# MacMahon's Master Theorem

Smoke-test stub.  The final proof is decomposed in `PROOF_PLAN.md`; the
declaration below must match `Challenge.lean` exactly.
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
  sorry
