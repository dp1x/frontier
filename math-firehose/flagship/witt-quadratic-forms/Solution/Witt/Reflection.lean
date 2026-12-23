import Solution.Witt.Basic

/-!
# Reflections and transitivity on vectors of equal norm

For a symmetric bilinear form `B` on a `K`-vector space with `2 ≠ 0`:

* `Witt.exists_reflection`: reflection in an anisotropic vector is an isometry.
* `Witt.exists_isometry_of_norm`: two anisotropic vectors of equal norm are related by an
  isometry of the whole space.

Adapted (and specialized to symmetric forms in odd characteristic) from the Apache-2.0
licensed development `AxiomMath/LeanEval-solutions`, file
`cfsg/LeanEval/NikolovSegal/Inputs/APRForms27/FormsWitt.lean`.
-/

namespace Witt

open LinearMap

variable {K : Type*} [Field K] [NeZero (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Reflection in an anisotropic vector, for a symmetric bilinear form. -/
theorem exists_reflection {B : LinearMap.BilinForm K V} (hS : B.IsSymm)
    (a : V) (ha : B a a ≠ 0) :
    ∃ φ : V ≃ₗ[K] V, (∀ y z, B (φ y) (φ z) = B y z) ∧
      (∀ y, φ y = y - (2 * B a y / B a a) • a) := by
  let f : V →ₗ[K] K := (2 / B a a) • B a
  have hf : f a = 2 := by
    simp only [f, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨Module.reflection hf, fun y z => ?_, fun y => ?_⟩
  · rw [Module.reflection_apply, Module.reflection_apply]
    simp only [f, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hS.eq y a, hS.eq z a]
    field_simp
    ring
  · rw [Module.reflection_apply]
    simp only [f, LinearMap.smul_apply, smul_eq_mul]
    rw [show 2 / B a a * B a y = 2 * B a y / B a a by ring]

/-- Two anisotropic vectors of equal norm are conjugate under an isometry. -/
theorem exists_isometry_of_norm {B : LinearMap.BilinForm K V} (hS : B.IsSymm)
    (p q : V) (hpq : B p p = B q q) (hp : B p p ≠ 0) :
    ∃ φ : V ≃ₗ[K] V, (∀ y z, B (φ y) (φ z) = B y z) ∧ φ p = q := by
  have hq : B q q ≠ 0 := by rw [← hpq]; exact hp
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  by_cases h1 : B (p - q) (p - q) ≠ 0
  · obtain ⟨φ, hφ, hφ'⟩ := exists_reflection hS (p - q) h1
    refine ⟨φ, hφ, ?_⟩
    rw [hφ']
    have e : 2 * B (p - q) p / B (p - q) (p - q) = 1 := by
      rw [div_eq_one_iff_eq h1]
      simp only [map_sub, LinearMap.sub_apply, hS.eq q p, hpq]
      ring
    rw [e, one_smul]
    abel
  · push_neg at h1
    have h3 : B (p + q) (p + q) ≠ 0 := by
      intro h
      apply hp
      have e : B (p - q) (p - q) + B (p + q) (p + q) = 4 * B p p := by
        simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hS.eq q p, hpq]
        ring
      have h0 : 4 * B p p = 0 := by
        rw [← e, h1, h]
        simp
      exact (mul_eq_zero.mp h0).resolve_left h4
    obtain ⟨φ1, hφ1, hφ1'⟩ := exists_reflection hS (p + q) h3
    obtain ⟨φ2, hφ2, hφ2'⟩ := exists_reflection hS q hq
    refine ⟨φ1.trans φ2, fun y z => ?_, ?_⟩
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hφ2, hφ1]
    · rw [LinearEquiv.trans_apply, hφ1']
      have e : 2 * B (p + q) p / B (p + q) (p + q) = 1 := by
        rw [div_eq_one_iff_eq h3]
        simp only [map_add, LinearMap.add_apply, hS.eq q p, hpq]
        ring
      rw [e, one_smul]
      have e' : p - (p + q) = -q := by abel
      rw [e']
      have e'' : 2 * B q (-q) / B q q = -2 := by
        rw [map_neg, LinearMap.neg_apply]
        field_simp
      rw [hφ2', e'']
      have e3 : (-2 : K) • q = -(q + q) := by
        rw [show (-2 : K) = -(2 : K) by norm_num, neg_smul, two_smul]
      rw [e3]
      abel

end Witt
