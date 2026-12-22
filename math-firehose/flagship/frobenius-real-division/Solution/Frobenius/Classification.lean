import Solution.Frobenius.Geometry

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- Case 1: if `D` has no square root of `-1`, then `D` is `ℝ`. -/
theorem exists_algEquiv_real_of_no_neg_one (h : ¬ ∃ j : D, j * j = -1) :
    Nonempty (D ≃ₐ[ℝ] ℝ) := by
  have hreal : ∀ a : D, ∃ t : ℝ, a = algebraMap ℝ D t := by
    intro a
    rcases real_or_quadratic a with h1 | ⟨p, q, hpq, hquad⟩
    · exact h1
    · exfalso
      apply h
      refine exists_sq_eq_neg_one_of_quadratic (a := a) (p := p) (q := q) hpq ?_
      rw [hquad, Algebra.algebraMap_eq_smul_one]
  refine ⟨(AlgEquiv.ofBijective (Algebra.ofId ℝ D) ⟨(algebraMap ℝ D).injective, ?_⟩).symm⟩
  intro a
  obtain ⟨t, ht⟩ := hreal a
  exact ⟨t, ht.symm⟩

/-- Case 2a: if the `-1`-eigenspace is trivial, then `D` is `ℂ`. -/
theorem exists_algEquiv_complex {j : D} (hj : j * j = -1) (hbot : Dneg j = ⊥) :
    Nonempty (D ≃ₐ[ℝ] ℂ) := by
  have htop : Dpos j = ⊤ := by
    have h := codisjoint_iff.mp (isCompl_Dpos_Dneg hj).2
    rw [hbot, sup_bot_eq] at h
    exact h
  have hadj : Algebra.adjoin ℝ ({j} : Set D) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span ℝ ({1, j} : Set D) := by
      rw [← Dpos_eq_span hj, htop]
      trivial
    rw [Submodule.mem_span_pair] at hx
    obtain ⟨a, b, hab⟩ := hx
    rw [← hab, ← Algebra.algebraMap_eq_smul_one a]
    exact add_mem (algebraMap_mem _ a)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) b)
  have hrange' : (Complex.liftAux j hj).range = ⊤ := by
    rw [Complex.range_liftAux j hj, hadj]
  let φ : ℂ →ₐ[ℝ] D := Complex.liftAux j hj
  have hrange : φ.range = ⊤ := hrange'
  have hinj : Function.Injective φ := (φ : ℂ →+* D).injective
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x ∈ φ.range := by rw [hrange]; simp
    change ∃ y, φ y = x at hx
    exact hx
  exact ⟨(AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

/-- Case 2b: if the `-1`-eigenspace is nontrivial, then `D` is `ℍ`. -/
theorem exists_algEquiv_quaternion {j : D} (hj : j * j = -1) (hne : Dneg j ≠ ⊥) :
    Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) := by
  obtain ⟨e₁, he₁, he₁sq⟩ := exists_sq_eq_neg_one_of_mem_Dneg hj hne
  have he₁j : e₁ * j = -(j * e₁) := by
    have h := he₁
    rw [mem_Dneg] at h
    calc e₁ * j = -(-(e₁ * j)) := by rw [neg_neg]
      _ = -(j * e₁) := by rw [← h]
  let qb : QuaternionAlgebra.Basis D (-1 : ℝ) 0 (-1 : ℝ) :=
    { i := e₁
      j := j
      k := e₁ * j
      i_mul_i := by rw [he₁sq]; simp
      j_mul_j := by rw [hj]; simp
      i_mul_j := rfl
      j_mul_i := by rw [he₁j]; simp }
  let φ : Quaternion ℝ →ₐ[ℝ] D := QuaternionAlgebra.Basis.liftHom qb
  have hφ : ∀ a b c d : ℝ,
      φ ⟨a, b, c, d⟩ = a • (1 : D) + b • e₁ + c • j + d • (e₁ * j) := by
    intro a b c d
    have h1 : φ ⟨a, b, c, d⟩ = QuaternionAlgebra.Basis.lift qb ⟨a, b, c, d⟩ := rfl
    rw [h1]
    simp [QuaternionAlgebra.Basis.lift, qb, Algebra.algebraMap_eq_smul_one]
  have hinj : Function.Injective φ := (φ : Quaternion ℝ →+* D).injective
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x ∈ Dpos j ⊔ Dneg j := by
      have htop : Dpos j ⊔ Dneg j = ⊤ := codisjoint_iff.mp (isCompl_Dpos_Dneg hj).2
      rw [htop]
      trivial
    rw [Submodule.mem_sup] at hx
    obtain ⟨xp, hxp, xn, hxn, hxsum⟩ := hx
    rw [Dpos_eq_span hj, Submodule.mem_span_pair] at hxp
    obtain ⟨a, b, hab⟩ := hxp
    obtain ⟨c, d, hcd⟩ := exists_eq_smul_add_smul_of_mem_Dneg hj he₁ he₁sq hxn
    refine ⟨⟨a, c, b, -d⟩, ?_⟩
    rw [hφ a c b (-d), ← hxsum, ← hab, hcd, he₁j]
    module
  exact ⟨(AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

/-- Frobenius (1878): every finite-dimensional associative division algebra over `ℝ`
is isomorphic to `ℝ`, `ℂ`, or `ℍ = Quaternion ℝ`. -/
theorem frobenius_classification :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨
      Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) := by
  classical
  by_cases h : ∃ j : D, j * j = -1
  · obtain ⟨j, hj⟩ := h
    by_cases hbot : Dneg j = ⊥
    · exact Or.inr (Or.inl (exists_algEquiv_complex hj hbot))
    · exact Or.inr (Or.inr (exists_algEquiv_quaternion hj hbot))
  · exact Or.inl (exists_algEquiv_real_of_no_neg_one h)

end Frobenius
