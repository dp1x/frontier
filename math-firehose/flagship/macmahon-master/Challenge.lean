import Mathlib

open scoped BigOperators

/-- MacMahon's Master Theorem (1916).  For a square matrix `A` over a commutative
ring and a multi-index `m`, the coefficient of `x ^ m` in
`∏ᵢ (∑ⱼ Aᵢⱼ xⱼ) ^ mᵢ` equals the coefficient of `x ^ m` in
`(det (1 - diag x * A))⁻¹`, the latter read as a formal power series via
`MvPowerSeries.invOfUnit` (its constant coefficient is `1`). -/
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
