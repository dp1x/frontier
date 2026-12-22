import Mathlib

open scoped BigOperators
open Finset

namespace MacMahon

variable {R : Type*} [CommRing R] {n : ℕ}

noncomputable section

/-- `det (1 + M)` as the sum of the determinants of all principal submatrices.
Derived from `Matrix.coeff_det_one_add_X_smul_eq_sum_minors` by evaluating at `X = 1`. -/
theorem det_one_add_eq_sum_submatrix (M : Matrix (Fin n) (Fin n) R) :
    Matrix.det (1 + M) =
      ∑ s : Finset (Fin n),
        Matrix.det (M.submatrix (fun i : s => (i : Fin n)) (fun i : s => (i : Fin n))) := by
  classical
  set F : Finset (Fin n) → R :=
    fun s => Matrix.det (M.submatrix (fun i : s => (i : Fin n)) (fun i : s => (i : Fin n)))
    with hF
  set p : Polynomial R :=
    Matrix.det (1 + (Polynomial.X : Polynomial R) • M.map Polynomial.C) with hp
  have hcoeff : ∀ k, p.coeff k = ∑ s ∈ Finset.univ.powersetCard k, F s := by
    intro k
    rw [hp]
    exact Matrix.coeff_det_one_add_X_smul_eq_sum_minors M k
  have hleft : Polynomial.eval (1 : R) p = Matrix.det (1 + M) := by
    rw [hp, ← Polynomial.coe_evalRingHom (1 : R)]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    split_ifs <;> simp
  have hright : Polynomial.eval (1 : R) p = ∑ s : Finset (Fin n), F s := by
    rw [Polynomial.eval_eq_sum]
    simp only [one_pow, mul_one]
    change (∑ k ∈ p.support, p.coeff k) = ∑ s, F s
    have hsupp : p.support ⊆ Finset.range (n + 1) := by
      intro k hk
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra h
      rw [not_le] at h
      have hz : (∑ s ∈ Finset.univ.powersetCard k, F s) = 0 := by
        have hempty : (Finset.univ : Finset (Finset (Fin n))).powersetCard k = ∅ := by
          rw [← Finset.not_nonempty_iff_eq_empty]
          intro hne
          obtain ⟨s, hs⟩ := hne
          rw [Finset.mem_powersetCard] at hs
          have hle : s.card ≤ n := by
            simpa using Finset.card_le_card (s₁ := s) (s₂ := Finset.univ) hs.1
          omega
        rw [hempty]
        exact Finset.sum_empty
      have hc : p.coeff k ≠ 0 := by
        rw [← Polynomial.mem_support_iff]
        exact hk
      rw [hcoeff k, hz] at hc
      exact hc rfl
    calc (∑ k ∈ p.support, p.coeff k)
        = ∑ k ∈ p.support, ∑ s ∈ Finset.univ.powersetCard k, F s :=
          Finset.sum_congr rfl fun k _ => hcoeff k
      _ = ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.univ.powersetCard k, F s := by
          rw [Finset.sum_subset hsupp]
          intro k _ hk
          rw [← hcoeff k]
          by_contra hc
          exact hk (Polynomial.mem_support_iff.mpr hc)
      _ = ∑ s ∈ Finset.univ.powerset, F s := by
          rw [← Finset.sum_powerset]
          simp only [Finset.card_univ, Fintype.card_fin]
      _ = ∑ s : Finset (Fin n), F s := by rw [Finset.powerset_univ]
  rw [← hleft, hright]

/-- The principal minor expansion of `det (1 - B)`. -/
theorem det_one_sub_eq_sum_submatrix (B : Matrix (Fin n) (Fin n) R) :
    Matrix.det (1 - B) =
      ∑ S : Finset (Fin n), (-1 : R) ^ S.card *
        Matrix.det (B.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))) := by
  classical
  have h := det_one_add_eq_sum_submatrix (-B)
  rw [show (1 : Matrix (Fin n) (Fin n) R) + -B = 1 - B by rw [sub_eq_add_neg]] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro S _
  have hneg : (-B).submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
      = -(B.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))) := by
    ext i j
    simp
  rw [hneg, Matrix.det_neg, Fintype.card_coe]

/-- The principal minor expansion of `det (1 - diag X * A)`, with `X i` the
`i`-th formal variable. -/
theorem det_one_sub_diagonal_mul (A : Matrix (Fin n) (Fin n) R) :
    Matrix.det (1 - Matrix.diagonal
        (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * A.map MvPowerSeries.C)
      = ∑ S : Finset (Fin n), (-1 : MvPowerSeries (Fin n) R) ^ S.card *
          MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => (i : Fin n))
            (fun i : S => (i : Fin n)))) *
          ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R) := by
  classical
  rw [det_one_sub_eq_sum_submatrix]
  apply Finset.sum_congr rfl
  intro S _
  have hsub : (Matrix.diagonal
        (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * A.map MvPowerSeries.C).submatrix
        (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
      = Matrix.diagonal (fun i : S => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
        (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).map
          MvPowerSeries.C := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply]
    have hl : (∑ b : Fin n, Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R))
          (i : Fin n) b * MvPowerSeries.C (A b (j : Fin n))) =
        MvPowerSeries.X (i : Fin n) * MvPowerSeries.C (A (i : Fin n) (j : Fin n)) := by
      rw [Finset.sum_eq_single ((i : Fin n))]
      · rw [Matrix.diagonal_apply_eq]
      · intro b _ hb
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ ((i : Fin n))) hi
    have hr : (∑ b : S, Matrix.diagonal (fun i : S =>
          (MvPowerSeries.X (i : Fin n) : MvPowerSeries (Fin n) R)) i b *
          MvPowerSeries.C (A (b : Fin n) (j : Fin n))) =
        MvPowerSeries.X (i : Fin n) * MvPowerSeries.C (A (i : Fin n) (j : Fin n)) := by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq]
      · intro b _ hb
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hl, hr]
  have hdet : Matrix.det ((A.submatrix (fun i : S => (i : Fin n))
        (fun i : S => (i : Fin n))).map (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R))
      = (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R)
        (Matrix.det (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n)))) := by
    rw [show (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).map
          (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R)
        = (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R).mapMatrix
          (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))) from rfl]
    rw [← RingHom.map_det]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, hdet]
  have hprod : (∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R))
      = ∏ i : S, (MvPowerSeries.X (i : Fin n) : MvPowerSeries (Fin n) R) := by
    rw [Finset.univ_eq_attach, Finset.prod_attach]
  rw [hprod]
  ring

end

end MacMahon
