import Solution.Frobenius.Trace

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- A quadratic element `a` with `a * a = p • a - q • 1` satisfies
`(a - (p / 2) • 1) ^ 2 = -r ^ 2 • 1` for any `r` with `r ^ 2 = q - p ^ 2 / 4`. -/
omit [FiniteDimensional ℝ D] in
theorem sub_half_sq {a : D} {p q r : ℝ} (hr : r ^ 2 = q - p ^ 2 / 4)
    (h : a * a = p • a - q • (1 : D)) :
    (a - (p / 2) • 1) * (a - (p / 2) • 1) = -(r ^ 2) • (1 : D) := by
  set s : ℝ := p / 2 with hs
  have hp : p = s + s := by rw [hs]; ring
  have hq : q = s * s + r * r := by rw [hs]; nlinarith [hr]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    h, hp, hq]
  module

/-- If `j * j = -1`, the `+1`-eigenspace of conjugation by `j` is `ℝ + ℝ j`. -/
theorem Dpos_eq_span {j : D} (hj : j * j = -1) :
    Dpos j = Submodule.span ℝ ({1, j} : Set D) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_Dpos] at hx
    rcases real_or_quadratic x with ⟨t, ht⟩ | ⟨p, q, hpq, hquad⟩
    · rw [ht, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · set s : ℝ := p / 2 with hs
      set r : ℝ := Real.sqrt (q - p ^ 2 / 4) with hr
      have hr2 : r ^ 2 = q - p ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
      have hquad' : x * x = p • x - q • (1 : D) := by
        rw [hquad, Algebra.algebraMap_eq_smul_one]
      have hyy : (x - s • 1) * (x - s • 1) = -(r ^ 2) • (1 : D) :=
        sub_half_sq hr2 hquad'
      have hcomm : (x - s • 1) * j = j * (x - s • 1) := by
        rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hx]
      have hzero : (x - s • 1 - r • j) * (x - s • 1 + r • j) = 0 := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          hj, hcomm, hyy]
        module
      rcases mul_eq_zero.mp hzero with h | h
      · have hx' : x = s • 1 + r • j := by
          have h1 : x - s • 1 = r • j := sub_eq_zero.mp h
          calc x = x - s • 1 + s • 1 := (sub_add_cancel _ _).symm
            _ = r • j + s • 1 := by rw [h1]
            _ = s • 1 + r • j := add_comm _ _
        rw [hx']
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · have hx' : x = s • 1 + (-r) • j := by
          have h1 : x - s • 1 = -(r • j) := eq_neg_of_add_eq_zero_left h
          calc x = x - s • 1 + s • 1 := (sub_add_cancel _ _).symm
            _ = -(r • j) + s • 1 := by rw [h1]
            _ = s • 1 + (-r) • j := by rw [neg_smul, add_comm]
        rw [hx']
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · rw [h]
      exact mem_Dpos.mpr (by simp)
    · rw [h]
      exact mem_Dpos.mpr (by simp)

/-- The product of two purely imaginary elements is in the `+1`-eigenspace. -/
theorem Dneg_mul_mem_Dpos {j x y : D} (hx : x ∈ Dneg j) (hy : y ∈ Dneg j) :
    x * y ∈ Dpos j := by
  rw [mem_Dneg] at hx hy
  rw [mem_Dpos]
  calc j * (x * y) = j * x * y := by rw [mul_assoc]
    _ = -(x * j) * y := by rw [hx]
    _ = -(x * (j * y)) := by noncomm_ring
    _ = -(x * -(y * j)) := by rw [hy]
    _ = x * y * j := by noncomm_ring

/-- A nonzero purely imaginary element has a negative square: `x * x = -q • 1`, `q > 0`. -/
theorem exists_sq_eq_neg_smul_one {j x : D} (hj : j * j = -1)
    (hx : x ∈ Dneg j) (hx0 : x ≠ 0) :
    ∃ q : ℝ, 0 < q ∧ x * x = -(q • (1 : D)) := by
  rcases real_or_quadratic x with ⟨t, ht⟩ | ⟨p, q, hpq, hquad⟩
  · exfalso
    apply hx0
    have hxpos : x ∈ Dpos j := by
      rw [ht, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (by rw [mem_Dpos]; simp)
    exact Submodule.disjoint_def.mp (isCompl_Dpos_Dneg hj).1 x hxpos hx
  · have hquad' : x * x = p • x - q • (1 : D) := by
      rw [hquad, Algebra.algebraMap_eq_smul_one]
    have hxxDpos : x * x ∈ Dpos j := Dneg_mul_mem_Dpos hx hx
    have hqDpos : q • (1 : D) ∈ Dpos j := by
      rw [mem_Dpos]
      simp
    have hpxDpos : p • x ∈ Dpos j := by
      have hpx : p • x = x * x + q • (1 : D) := by
        rw [hquad', sub_add_cancel]
      rw [hpx]
      exact Submodule.add_mem _ hxxDpos hqDpos
    have hpxDneg : p • x ∈ Dneg j := Submodule.smul_mem _ _ hx
    have hpx0 : p • x = 0 :=
      Submodule.disjoint_def.mp (isCompl_Dpos_Dneg hj).1 _ hpxDpos hpxDneg
    have hp0 : p = 0 := by
      rcases smul_eq_zero.mp hpx0 with hp | hx'
      · exact hp
      · exact absurd hx' hx0
    refine ⟨q, by nlinarith, ?_⟩
    calc x * x = p • x - q • (1 : D) := hquad'
      _ = -(q • (1 : D)) := by rw [hp0, zero_smul, zero_sub]

/-- A nonzero purely imaginary element can be normalized to a square root of `-1`. -/
theorem exists_sq_eq_neg_one_of_mem_Dneg {j : D} (hj : j * j = -1) (h : Dneg j ≠ ⊥) :
    ∃ e : D, e ∈ Dneg j ∧ e * e = -1 := by
  have hex : ∃ e : D, e ∈ Dneg j ∧ e ≠ 0 := by
    by_contra h'
    push Not at h'
    apply h
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact h' x hx
  obtain ⟨e₀, he₀, he₀0⟩ := hex
  obtain ⟨q, hqpos, hq⟩ := exists_sq_eq_neg_smul_one hj he₀ he₀0
  refine ⟨(Real.sqrt q)⁻¹ • e₀, Submodule.smul_mem _ _ he₀, ?_⟩
  rw [smul_mul_smul, hq, smul_neg, smul_smul]
  have hcoef : (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ * q = 1 := by
    set s : ℝ := Real.sqrt q with hs
    have hsne : s ≠ 0 := by
      rw [hs]
      exact ne_of_gt (Real.sqrt_pos.mpr hqpos)
    have hq2 : s * s = q := by
      rw [hs, ← pow_two, Real.sq_sqrt (le_of_lt hqpos)]
    rw [← hq2]
    calc s⁻¹ * s⁻¹ * (s * s) = (s⁻¹ * s) * (s⁻¹ * s) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hsne]; ring
  rw [hcoef, one_smul]

/-- The `-1`-eigenspace is spanned by `e₁` and `j * e₁` when `e₁ * e₁ = -1`. -/
theorem exists_eq_smul_add_smul_of_mem_Dneg {j e₁ w : D} (hj : j * j = -1)
    (he₁ : e₁ ∈ Dneg j) (he₁sq : e₁ * e₁ = -1) (hw : w ∈ Dneg j) :
    ∃ c d : ℝ, w = c • e₁ + d • (j * e₁) := by
  have he₁ne : e₁ ≠ 0 := by
    intro h0
    have h : (0 : D) = -1 := by
      rw [h0, zero_mul] at he₁sq
      exact he₁sq
    exact neg_ne_zero.mpr one_ne_zero h.symm
  have hprod : e₁ * w ∈ Dpos j := Dneg_mul_mem_Dpos he₁ hw
  rw [Dpos_eq_span hj, Submodule.mem_span_pair] at hprod
  obtain ⟨a, b, hab⟩ := hprod
  have he₁j : e₁ * j = -(j * e₁) := by
    have h := he₁
    rw [mem_Dneg] at h
    calc e₁ * j = -(-(e₁ * j)) := by rw [neg_neg]
      _ = -(j * e₁) := by rw [← h]
  have hinv : e₁⁻¹ = -e₁ :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, he₁sq, neg_neg])
  refine ⟨-a, b, ?_⟩
  calc w = e₁⁻¹ * (e₁ * w) := by rw [← mul_assoc, inv_mul_cancel₀ he₁ne, one_mul]
    _ = -e₁ * (a • 1 + b • j) := by rw [← hab, hinv]
    _ = (-a) • e₁ + b • (j * e₁) := by
          rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, neg_mul, he₁j, neg_neg]
          module

/-- A quadratic relation with negative discriminant produces a square root of `-1`. -/
theorem exists_sq_eq_neg_one_of_quadratic {a : D} {p q : ℝ} (hpq : p ^ 2 < 4 * q)
    (h : a * a = p • a - q • (1 : D)) : ∃ j : D, j * j = -1 := by
  set r : ℝ := Real.sqrt (q - p ^ 2 / 4) with hr
  have hr2 : r ^ 2 = q - p ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hrne : r ≠ 0 := ne_of_gt hrpos
  refine ⟨r⁻¹ • (a - (p / 2) • 1), ?_⟩
  rw [smul_mul_smul, sub_half_sq hr2 h, smul_smul]
  have hcoef : r⁻¹ * r⁻¹ * -(r ^ 2) = -1 := by
    calc r⁻¹ * r⁻¹ * -(r ^ 2) = -((r⁻¹ * r) * (r⁻¹ * r)) := by ring
      _ = -1 := by rw [inv_mul_cancel₀ hrne]; ring
  rw [hcoef]
  simp

end Frobenius
