import Solution.Frobenius.Quadratic

namespace Frobenius

open Module

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- The `ℝ`-span of `1` and `j`. -/
def K (j : D) : Submodule ℝ D := (Algebra.linearMap ℝ D).range ⊔ Submodule.span ℝ {j}

/-- Elements anticommuting with `j`. -/
def Dneg (j : D) : Submodule ℝ D where
  carrier := {x | j * x = -(x * j)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [mul_add, add_mul, hx, hy, neg_add]
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [Algebra.smul_def, Algebra.smul_def,
      ← mul_assoc j (algebraMap ℝ D r) x, ← Algebra.commutes r j,
      mul_assoc (algebraMap ℝ D r) j x, hx, mul_neg, mul_assoc]

/-- Elements commuting with `j`. -/
def Dpos (j : D) : Submodule ℝ D where
  carrier := {x | j * x = x * j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [mul_add, add_mul, hx, hy]
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [Algebra.smul_def, Algebra.smul_def,
      ← mul_assoc j (algebraMap ℝ D r) x, ← Algebra.commutes r j,
      mul_assoc (algebraMap ℝ D r) j x, hx, mul_assoc]

@[simp] lemma mem_Dneg {j x : D} : x ∈ Dneg j ↔ j * x = -(x * j) := Iff.rfl

@[simp] lemma mem_Dpos {j x : D} : x ∈ Dpos j ↔ j * x = x * j := Iff.rfl

/-- Conjugation by `j`. -/
noncomputable def conjBy (j : D) : D →ₗ[ℝ] D where
  toFun x := j * x * j⁻¹
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by
    rw [Algebra.smul_def, Algebra.smul_def,
      ← mul_assoc j (algebraMap ℝ D r) x, ← Algebra.commutes r j,
      mul_assoc (algebraMap ℝ D r) j x, mul_assoc (algebraMap ℝ D r) (j * x) j⁻¹,
      mul_assoc j x j⁻¹]

lemma conjBy_apply (j x : D) : conjBy j x = j * x * j⁻¹ := rfl

lemma inv_eq_neg {j : D} (hj : j * j = -1) : j⁻¹ = -j := by
  rw [inv_eq_of_mul_eq_one_right]
  rw [hj, neg_neg]

lemma conjBy_eq_neg {j : D} (hj : j * j = -1) (x : D) : conjBy j x = -(j * x * j) := by
  rw [conjBy_apply, inv_eq_neg hj, mul_neg, neg_neg]

lemma conjBy_involutive {j : D} (hj : j * j = -1) (x : D) : conjBy j (conjBy j x) = x := by
  rw [conjBy_eq_neg hj, conjBy_eq_neg hj]
  rw [mul_neg, mul_neg, neg_neg]
  calc j * (j * x * j) * j = (j * j) * x * (j * j) := by noncomm_ring
    _ = x := by rw [hj]; noncomm_ring

lemma mem_Dpos_iff_conjBy {j x : D} (hj : j * j = -1) : x ∈ Dpos j ↔ conjBy j x = x := by
  rw [mem_Dpos, conjBy_apply, inv_eq_neg hj]
  constructor
  · intro h
    rw [h, mul_neg, mul_assoc, hj, neg_mul, one_mul, neg_neg]
  · intro h
    have := congrArg (fun z => z * j) h
    simpa [mul_assoc, hj] using this

lemma mem_Dneg_iff_conjBy {j x : D} (hj : j * j = -1) : x ∈ Dneg j ↔ conjBy j x = -x := by
  rw [mem_Dneg, conjBy_apply, inv_eq_neg hj]
  constructor
  · intro h
    rw [h, mul_neg, mul_assoc, hj, neg_mul, one_mul, neg_neg]
  · intro h
    have := congrArg (fun z => z * j) h
    simpa [mul_assoc, hj, neg_mul] using this

lemma two_ne_zero' : (2 : D) ≠ 0 := two_ne_zero

theorem isCompl_Dpos_Dneg {j : D} (hj : j * j = -1) : IsCompl (Dpos j) (Dneg j) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    rw [mem_Dpos] at hx
    rw [mem_Dneg] at hy
    have h2 : x * j = -(x * j) := by rw [← hx, hy]
    have h4 : (2 : D) * (x * j) = 0 := by
      rw [two_mul, h2, neg_add_cancel]
    have h5 : x * j = 0 := (mul_eq_zero.mp h4).resolve_left two_ne_zero'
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
    · rw [mem_Dpos_iff_conjBy hj]
      rw [map_add, conjBy_involutive hj]
      abel
    · rw [mem_Dneg_iff_conjBy hj]
      rw [map_sub, conjBy_involutive hj]
      abel

end Frobenius
