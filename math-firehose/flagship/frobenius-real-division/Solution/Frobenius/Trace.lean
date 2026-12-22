import Solution.Frobenius.Quadratic

namespace Frobenius

open Module

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- Elements anticommuting with `j`. -/
def Dneg (j : D) : Submodule ℝ D where
  carrier := {x | j * x = -(x * j)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [mul_add, add_mul, hx, hy, neg_add]
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Algebra.smul_def,
      ← mul_assoc j (algebraMap ℝ D r) x, ← Algebra.commutes r j,
      mul_assoc (algebraMap ℝ D r) j x, hx, mul_neg, mul_assoc]

/-- Elements commuting with `j`. -/
def Dpos (j : D) : Submodule ℝ D where
  carrier := {x | j * x = x * j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [mul_add, add_mul, hx, hy]
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Algebra.smul_def,
      ← mul_assoc j (algebraMap ℝ D r) x, ← Algebra.commutes r j,
      mul_assoc (algebraMap ℝ D r) j x, hx, mul_assoc]

omit [FiniteDimensional ℝ D] in
@[simp] lemma mem_Dneg {j x : D} : x ∈ Dneg j ↔ j * x = -(x * j) := Iff.rfl

omit [FiniteDimensional ℝ D] in
@[simp] lemma mem_Dpos {j x : D} : x ∈ Dpos j ↔ j * x = x * j := Iff.rfl

/-- Conjugation by `j`. -/
noncomputable def conjBy (j : D) : D →ₗ[ℝ] D :=
  (LinearMap.mulLeft ℝ j).comp (LinearMap.mulRight ℝ j⁻¹)

omit [FiniteDimensional ℝ D] in
lemma conjBy_apply (j x : D) : conjBy j x = j * x * j⁻¹ := by
  simp [conjBy, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

omit [Algebra ℝ D] [FiniteDimensional ℝ D] in
lemma inv_eq_neg {j : D} (hj : j * j = -1) : j⁻¹ = -j :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, hj, neg_neg])

lemma conjBy_eq_neg {j : D} (hj : j * j = -1) (x : D) : conjBy j x = -(j * x * j) := by
  rw [conjBy_apply, inv_eq_neg hj, mul_neg]

lemma conjBy_involutive {j : D} (hj : j * j = -1) (x : D) : conjBy j (conjBy j x) = x := by
  rw [conjBy_eq_neg hj, conjBy_eq_neg hj, mul_neg, neg_mul, neg_neg]
  calc j * (j * x * j) * j = (j * j) * x * (j * j) := by noncomm_ring
    _ = x := by rw [hj]; noncomm_ring

lemma mem_Dpos_iff_conjBy {j x : D} (hj : j * j = -1) : x ∈ Dpos j ↔ conjBy j x = x := by
  rw [mem_Dpos, conjBy_eq_neg hj]
  constructor
  · intro h
    rw [h, mul_assoc, hj, mul_neg, mul_one, neg_neg]
  · intro h
    have hh := congrArg (fun z => z * j) h
    simpa [neg_mul, mul_assoc, hj] using hh

lemma mem_Dneg_iff_conjBy {j x : D} (hj : j * j = -1) : x ∈ Dneg j ↔ conjBy j x = -x := by
  rw [mem_Dneg, conjBy_eq_neg hj]
  constructor
  · intro h
    rw [h, neg_mul, neg_neg, mul_assoc, hj, mul_neg, mul_one]
  · intro h
    have hh := congrArg (fun z => z * j) h
    simpa [neg_mul, mul_assoc, hj] using hh

theorem isCompl_Dpos_Dneg {j : D} (hj : j * j = -1) : IsCompl (Dpos j) (Dneg j) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    rw [mem_Dpos] at hx
    rw [mem_Dneg] at hy
    have h2 : x * j = -(x * j) := hx.symm.trans hy
    have h4 : x * j + x * j = 0 := by
      nth_rewrite 1 [h2]
      exact neg_add_cancel _
    have h2ne : (2 : D) ≠ 0 := by
      have h : (2 : D) = algebraMap ℝ D 2 := (map_ofNat (algebraMap ℝ D) 2).symm
      rw [h, show (0 : D) = algebraMap ℝ D 0 from (map_zero _).symm]
      exact fun hh => (by norm_num : (2 : ℝ) ≠ 0) ((algebraMap ℝ D).injective hh)
    have h4' : (2 : D) * (x * j) = 0 := by rwa [two_mul]
    have h5 : x * j = 0 := (mul_eq_zero.mp h4').resolve_left h2ne
    rcases mul_eq_zero.mp h5 with h | h
    · exact h
    · exfalso
      rw [h, mul_zero] at hj
      norm_num at hj
  · rw [codisjoint_iff]
    apply eq_top_iff.mpr
    intro x _
    have hx : x = (2 : ℝ)⁻¹ • (x + conjBy j x) + (2 : ℝ)⁻¹ • (x - conjBy j x) := by
      rw [smul_add, smul_sub]
      module
    rw [hx]
    apply Submodule.add_mem_sup
    · rw [mem_Dpos_iff_conjBy hj, map_smul, map_add, conjBy_involutive hj]
      rw [add_comm]
    · rw [mem_Dneg_iff_conjBy hj, map_smul, map_sub, conjBy_involutive hj]
      module

end Frobenius
