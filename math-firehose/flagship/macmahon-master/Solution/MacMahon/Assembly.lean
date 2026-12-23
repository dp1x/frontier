import Mathlib

import Solution.MacMahon.DetAux
import Solution.MacMahon.DetExpand
import Solution.MacMahon.Toggle

open scoped BigOperators
open Finset

namespace MacMahon

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ## M6: assembly of MacMahon's master theorem

`macmahonSeries A` is the series whose `m`-th coefficient is the right-hand side of
the theorem.  We prove `masterDet A * macmahonSeries A = 1` by comparing
coefficients: for `m ≠ 0` the coefficient is a signed sum over invariant subsets
which cancels (M4), and the constant coefficient is `1`.  Then both
`macmahonSeries A` and `invOfUnit (masterDet A) 1` are inverses of `masterDet A`. -/

/-- The candidate inverse series: the `m`-th coefficient is the right-hand side of
MacMahon's theorem. -/
def macmahonSeries (A : Matrix (Fin n) (Fin n) R) : MvPowerSeries (Fin n) R :=
  fun m => MvPowerSeries.coeff m
    (∏ i, (∑ j, MvPowerSeries.C (A i j) * MvPowerSeries.X j) ^ (m i))

/-- The determinant `det (1 - diag x * A)`. -/
def masterDet (A : Matrix (Fin n) (Fin n) R) : MvPowerSeries (Fin n) R :=
  Matrix.det (1 - Matrix.diagonal
    (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * A.map MvPowerSeries.C)

lemma prod_X_eq_monomial (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R))
      = MvPowerSeries.monomial (one S) 1 := by
  have h : ∀ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R)
      = MvPowerSeries.monomial (Finsupp.single i 1) 1 := fun i _ => by
    rw [← MvPowerSeries.X_pow_eq i 1, pow_one]
  rw [Finset.prod_congr rfl h, MvPowerSeries.prod_monomial]
  simp [one]

lemma coeff_monomial_one_mul (m : Fin n →₀ ℕ) (S : Finset (Fin n))
    (G : MvPowerSeries (Fin n) R) :
    MvPowerSeries.coeff m (MvPowerSeries.monomial (one S) 1 * G)
      = if S ⊆ m.support then MvPowerSeries.coeff (m - one S) G else 0 := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp only [one_mul]
  by_cases h : S ⊆ m.support
  · rw [ite_eq_left ((one_le_iff S m).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h ((one_le_iff S m).mp hh)), ite_eq_right h]

lemma coeff_macmahonSeries (A : Matrix (Fin n) (Fin n) R) (k : Fin n →₀ ℕ) :
    macmahonSeries A k
      = ∑ W : WordFamily (fun i => k i), if content W = k then weight A W else 0 := by
  show MvPowerSeries.coeff k
      (∏ i, (∑ j, MvPowerSeries.C (A i j) * MvPowerSeries.X j) ^ (k i)) = _
  exact coeff_prod_pow A k

lemma C_neg_one_pow (k : ℕ) :
    (-1 : MvPowerSeries (Fin n) R) ^ k = MvPowerSeries.C ((-1 : R) ^ k) := by
  rw [show (-1 : MvPowerSeries (Fin n) R) = MvPowerSeries.C (-1 : R) by simp]
  rw [← map_pow]

lemma coeff_masterDet_mul (A : Matrix (Fin n) (Fin n) R) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (masterDet A * macmahonSeries A)
      = ∑ S ∈ m.support.powerset,
          (-1 : R) ^ S.card *
            Matrix.det (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))) *
            (∑ W : WordFamily (kSub m S), if content W = kSub m S then weight A W else 0) := by
  classical
  have hD : masterDet A
      = ∑ S : Finset (Fin n), (-1 : MvPowerSeries (Fin n) R) ^ S.card *
          MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => (i : Fin n))
            (fun i : S => (i : Fin n)))) *
          ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R) := by
    rw [show masterDet A = Matrix.det (1 - Matrix.diagonal
        (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * A.map MvPowerSeries.C)
      from rfl, det_one_sub_diagonal_mul]
  have hterm : ∀ S : Finset (Fin n),
      ((-1 : MvPowerSeries (Fin n) R) ^ S.card *
          MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => (i : Fin n))
            (fun i : S => (i : Fin n)))) *
          ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * macmahonSeries A
        = MvPowerSeries.C ((-1 : R) ^ S.card *
            Matrix.det (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n)))) *
          ((∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * macmahonSeries A) := by
    intro S
    rw [C_neg_one_pow, ← map_mul]
    ring
  have hcoeff : ∀ S : Finset (Fin n),
      MvPowerSeries.coeff (m - one S) (macmahonSeries A)
        = ∑ W : WordFamily (kSub m S), if content W = kSub m S then weight A W else 0 := by
    intro S
    rw [MvPowerSeries.coeff_apply, coeff_macmahonSeries]
    apply Finset.sum_congr rfl
    intro W _
    have hiff : (content W = m - one S) ↔ (content W = kSub m S) := by
      constructor
      · intro h
        funext i
        rw [h]
      · intro h
        ext i
        have hi := congrFun h i
        rwa [show kSub m S i = (m - one S) i from rfl] at hi
    by_cases h : content W = kSub m S
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  calc MvPowerSeries.coeff m (masterDet A * macmahonSeries A)
      = MvPowerSeries.coeff m ((∑ S : Finset (Fin n), (-1 : MvPowerSeries (Fin n) R) ^ S.card *
          MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => (i : Fin n))
            (fun i : S => (i : Fin n)))) *
          ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * macmahonSeries A) := by
        rw [hD]
    _ = MvPowerSeries.coeff m (∑ S : Finset (Fin n),
          ((-1 : MvPowerSeries (Fin n) R) ^ S.card *
            MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => (i : Fin n))
              (fun i : S => (i : Fin n)))) *
            ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * macmahonSeries A) := by
        rw [Finset.sum_mul]
    _ = ∑ S : Finset (Fin n), MvPowerSeries.coeff m
          (((-1 : MvPowerSeries (Fin n) R) ^ S.card *
            MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => (i : Fin n))
              (fun i : S => (i : Fin n)))) *
            ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) * macmahonSeries A) := by
        rw [map_sum]
    _ = ∑ S : Finset (Fin n), (-1 : R) ^ S.card *
          Matrix.det (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))) *
          (if S ⊆ m.support then MvPowerSeries.coeff (m - one S) (macmahonSeries A) else 0) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [hterm, MvPowerSeries.coeff_C_mul, prod_X_eq_monomial, coeff_monomial_one_mul]
    _ = ∑ S ∈ m.support.powerset, (-1 : R) ^ S.card *
          Matrix.det (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))) *
          (∑ W : WordFamily (kSub m S), if content W = kSub m S then weight A W else 0) := by
        simp_rw [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        have hf : (Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ m.support))
            = m.support.powerset := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
        rw [hf]
        apply Finset.sum_congr rfl
        intro S _
        rw [hcoeff S]

lemma det_submatrix_eq_sum_sign (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    Matrix.det (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n)))
      = ∑ σ : Equiv.Perm S, (Equiv.Perm.sign σ : R) * ∏ i : S, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply]

lemma sum_det_mul (A : Matrix (Fin n) (Fin n) R) (m : Fin n →₀ ℕ) (S : Finset (Fin n))
    (hS : S ⊆ m.support) :
    Matrix.det (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))) *
        (∑ W : WordFamily (kSub m S), if content W = kSub m S then weight A W else 0)
      = ∑ V : WordFamily (fun i => m i),
          if content V = m then weight A V * sgnR (tau m V) S else 0 := by
  rw [det_submatrix_eq_sum_sign, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← sum_perm_words (A := A) (m := m) (S := S) hS]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro W _
  by_cases h : content W = kSub m S
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

lemma coeff_masterDet_mul' (A : Matrix (Fin n) (Fin n) R) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (masterDet A * macmahonSeries A)
      = ∑ S ∈ m.support.powerset, (-1 : R) ^ S.card *
          (∑ V : WordFamily (fun i => m i),
            if content V = m then weight A V * sgnR (tau m V) S else 0) := by
  rw [coeff_masterDet_mul]
  apply Finset.sum_congr rfl
  intro S hS
  rw [mul_assoc, sum_det_mul A m S (Finset.mem_powerset.mp hS)]

lemma coeff_masterDet_mul_eq_sum (A : Matrix (Fin n) (Fin n) R) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (masterDet A * macmahonSeries A)
      = ∑ V : WordFamily (fun i => m i),
          if content V = m then weight A V *
            (∑ S ∈ m.support.powerset, (-1 : R) ^ S.card * sgnR (tau m V) S) else 0 := by
  rw [coeff_masterDet_mul']
  have hstep : (∑ S ∈ m.support.powerset, (-1 : R) ^ S.card *
        ∑ V : WordFamily (fun i => m i),
          if content V = m then weight A V * sgnR (tau m V) S else 0)
      = ∑ S ∈ m.support.powerset, ∑ V : WordFamily (fun i => m i),
          (-1 : R) ^ S.card *
            (if content V = m then weight A V * sgnR (tau m V) S else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro V _
  by_cases hV : content V = m
  · rw [ite_eq_left hV, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [ite_eq_left hV]
    ring
  · rw [ite_eq_right hV]
    apply Finset.sum_eq_zero
    intro S _
    rw [ite_eq_right hV, mul_zero]

omit [CommRing R] in
lemma tau_mem_support (m : Fin n →₀ ℕ)
    (V : (i : Fin n) → Fin (m i) → Fin n) (hV : content V = m) :
    ∀ x ∈ m.support, tau m V x ∈ m.support := by
  intro x hx
  have hxpos : 0 < m x := pos_of_mem_support hx
  rw [tau_apply_of_pos hxpos]
  rw [Finsupp.mem_support_iff]
  intro hzero
  have hcont := DFunLike.ext_iff.mp hV (V x ⟨m x - 1, Nat.sub_lt hxpos Nat.one_pos⟩)
  have hpos : 0 < content V (V x ⟨m x - 1, Nat.sub_lt hxpos Nat.one_pos⟩) := by
    rw [content_apply]
    have hle : (Finset.univ.filter (fun d : Fin (m x) =>
          V x d = V x ⟨m x - 1, Nat.sub_lt hxpos Nat.one_pos⟩)).card
        ≤ ∑ i, (Finset.univ.filter (fun d : Fin (m i) =>
          V i d = V x ⟨m x - 1, Nat.sub_lt hxpos Nat.one_pos⟩)).card :=
      Finset.single_le_sum (f := fun i => (Finset.univ.filter (fun d : Fin (m i) =>
          V i d = V x ⟨m x - 1, Nat.sub_lt hxpos Nat.one_pos⟩)).card)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
    have hsingle : 0 < (Finset.univ.filter (fun d : Fin (m x) =>
          V x d = V x ⟨m x - 1, Nat.sub_lt hxpos Nat.one_pos⟩)).card :=
      Finset.card_pos.mpr ⟨⟨m x - 1, Nat.sub_lt hxpos Nat.one_pos⟩, by simp⟩
    omega
  rw [hcont] at hpos
  exact absurd hzero (ne_of_gt hpos)

lemma coeff_masterDet_mul_eq_zero (A : Matrix (Fin n) (Fin n) R) (m : Fin n →₀ ℕ)
    (hm : m ≠ 0) :
    MvPowerSeries.coeff m (masterDet A * macmahonSeries A) = 0 := by
  have hT : m.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hm (Finsupp.support_eq_empty.mp h)
  rw [coeff_masterDet_mul_eq_sum]
  apply Finset.sum_eq_zero
  intro V _
  by_cases hV : content V = m
  · rw [ite_eq_left hV, sum_neg_one_pow_sgnR_eq_zero (T := m.support) (τ := tau m V) hT
      (tau_mem_support m V hV), mul_zero]
  · rw [ite_eq_right hV]

lemma constantCoeff_masterDet_mul (A : Matrix (Fin n) (Fin n) R) :
    MvPowerSeries.constantCoeff (masterDet A * macmahonSeries A) = 1 := by
  rw [map_mul]
  have hD : MvPowerSeries.constantCoeff (masterDet A) = 1 :=
    constantCoeff_det_one_sub_diagonal_mul A
  have hG : MvPowerSeries.constantCoeff (macmahonSeries A) = 1 := by
    show MvPowerSeries.coeff (0 : Fin n →₀ ℕ)
      (∏ i, (∑ j, MvPowerSeries.C (A i j) * MvPowerSeries.X j)
        ^ ((0 : Fin n →₀ ℕ) i)) = 1
    simp
  rw [hD, hG, mul_one]

theorem masterDet_mul_macmahonSeries_eq_one (A : Matrix (Fin n) (Fin n) R) :
    masterDet A * macmahonSeries A = 1 := by
  ext m
  rw [MvPowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left rfl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_masterDet_mul A
  · rw [ite_eq_right hm]
    exact coeff_masterDet_mul_eq_zero A m hm

theorem macmahonSeries_eq_invOfUnit (A : Matrix (Fin n) (Fin n) R) :
    macmahonSeries A = MvPowerSeries.invOfUnit (masterDet A) 1 := by
  have h1 : masterDet A * macmahonSeries A = 1 := masterDet_mul_macmahonSeries_eq_one A
  have h2 : masterDet A * MvPowerSeries.invOfUnit (masterDet A) 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ _ (by
      rw [Units.val_one]
      exact constantCoeff_det_one_sub_diagonal_mul A)
  calc macmahonSeries A = 1 * macmahonSeries A := (one_mul _).symm
    _ = (MvPowerSeries.invOfUnit (masterDet A) 1 * masterDet A) * macmahonSeries A := by
        rw [mul_comm (MvPowerSeries.invOfUnit (masterDet A) 1) (masterDet A), h2]
    _ = MvPowerSeries.invOfUnit (masterDet A) 1 * (masterDet A * macmahonSeries A) :=
        mul_assoc _ _ _
    _ = MvPowerSeries.invOfUnit (masterDet A) 1 * 1 := by rw [h1]
    _ = MvPowerSeries.invOfUnit (masterDet A) 1 := mul_one _

end

end MacMahon
