import Mathlib

/-!
# Orthogonal reflections

Basic properties of `orthRefl B u` for a symmetric bilinear form `B` over a field `K`:
linearity formula, action on `u` and on its orthogonal complement, involutivity,
the isometry property, determinant `-1`, and the existence of anisotropic vectors
and hyperbolic partners.
-/

/-- Orthogonal reflection across the hyperplane orthogonal to an anisotropic vector `u`. -/
noncomputable def orthRefl {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (u : V) : V →ₗ[K] V :=
  LinearMap.id - (2 / B u u) • (B.flip u).smulRight u

namespace CartanDieudonne

open LinearMap

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem orthRefl_apply (B : LinearMap.BilinForm K V) (u x : V) :
    orthRefl B u x = x - ((2 / B u u) * B x u) • u := by
  rw [orthRefl]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.BilinForm.flip_apply]
  rw [← smul_smul]

theorem orthRefl_self {B : LinearMap.BilinForm K V} {u : V} (hu : B u u ≠ 0) :
    orthRefl B u u = -u := by
  rw [orthRefl_apply]
  have h : (2 / B u u) * B u u = 2 := by
    field_simp
  rw [h, two_smul]
  abel

theorem orthRefl_of_orth {B : LinearMap.BilinForm K V} {u x : V} (h : B x u = 0) :
    orthRefl B u x = x := by
  rw [orthRefl_apply, h, mul_zero, zero_smul, sub_zero]

theorem orthRefl_orth_self {B : LinearMap.BilinForm K V} {u x : V} (hu : B u u ≠ 0) :
    B (orthRefl B u x) u = -(B x u) := by
  rw [orthRefl_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have h2 : (2 / B u u * B x u) * B u u = 2 * B x u := by
    field_simp
  rw [h2]
  ring

theorem orthRefl_involutive {B : LinearMap.BilinForm K V} {u : V} (hu : B u u ≠ 0) :
    Function.Involutive (orthRefl B u) := by
  intro x
  rw [orthRefl_apply, orthRefl_orth_self hu, orthRefl_apply]
  have hcoeff : (2 / B u u) * -(B x u) = -((2 / B u u) * B x u) := by ring
  rw [hcoeff]
  simp only [neg_smul]
  abel

theorem orthRefl_isometry {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm) {u : V}
    (hu : B u u ≠ 0) (x y : V) :
    B (orthRefl B u x) (orthRefl B u y) = B x y := by
  rw [orthRefl_apply, orthRefl_apply]
  have hsym : B u y = B y u := hSymm.eq u y
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym]
  have hq : B u u ≠ 0 := hu
  field_simp
  ring

noncomputable def orthReflEquiv (B : LinearMap.BilinForm K V) (u : V) (hu : B u u ≠ 0) :
    V ≃ₗ[K] V :=
  LinearEquiv.ofInvolutive (orthRefl B u) (orthRefl_involutive hu)

@[simp] theorem orthReflEquiv_apply (B : LinearMap.BilinForm K V) (u : V) (hu : B u u ≠ 0)
    (x : V) : orthReflEquiv B u hu x = orthRefl B u x := rfl

theorem orthRefl_mem_span_singleton {B : LinearMap.BilinForm K V} {u : V}
    (hu : B u u ≠ 0) {x : V} (hx : x ∈ K ∙ u) :
    orthRefl B u x = -x := by
  rw [Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [map_smul, orthRefl_self hu]
  exact smul_neg a u

theorem orthRefl_of_mem_orthogonal {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    {u x : V} (hx : x ∈ B.orthogonal (K ∙ u)) :
    orthRefl B u x = x := by
  apply orthRefl_of_orth
  rw [hSymm.eq x u]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) u
    (Submodule.subset_span (Set.mem_singleton u))

/-- Reflecting one endpoint of a difference of vectors of equal norm. -/
theorem orthRefl_sub_apply {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm) {v w : V}
    (hnorm : B v v = B w w) (h : B (w - v) (w - v) ≠ 0) : orthRefl B (w - v) w = v := by
  have h2 : (2 : K) * B w (w - v) = B (w - v) (w - v) := by
    have hsym : B v w = B w v := hSymm.eq v w
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsym, ← hnorm]
    ring
  rw [orthRefl_apply]
  have hcoeff : (2 / B (w - v) (w - v)) * B w (w - v) = 1 := by
    rw [div_mul_eq_mul_div, h2, div_self h]
  rw [hcoeff, one_smul]
  abel

/-- A finite-dimensional space of positive dimension has an anisotropic vector. -/
theorem exists_anisotropic [FiniteDimensional K V] [NeZero (2 : K)]
    {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (hpos : 0 < Module.finrank K V) : ∃ v : V, B v v ≠ 0 := by
  by_contra h
  have hdiag : ∀ v : V, B v v = 0 := by
    intro v
    by_contra hv
    exact h ⟨v, hv⟩
  have hBzero : ∀ x y : V, B x y = 0 := by
    intro x y
    have hsum : B (x + y) (x + y) = 0 := hdiag (x + y)
    have hpolar : B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
      simp only [map_add, LinearMap.add_apply]
      ring
    have hsym : B y x = B x y := hSymm.eq y x
    have h2 : (2 : K) * B x y = 0 := by
      have h0 : B x y + B x y = 0 := by
        calc B x y + B x y = B x x + B x y + B y x + B y y := by
              rw [hsym, hdiag x, hdiag y]
              ring
          _ = B (x + y) (x + y) := hpolar.symm
          _ = 0 := hsum
      rw [two_mul]
      exact h0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  haveI : Nontrivial V := Module.finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (hND.1 v (fun y => hBzero v y))

/-- Every nonzero isotropic vector in a nondegenerate symmetric space has a hyperbolic partner. -/
theorem exists_hyperbolic_partner {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    (hND : B.Nondegenerate) [NeZero (2 : K)] {x : V} (hx : x ≠ 0) (hxx : B x x = 0) :
    ∃ y : V, B x y = 1 ∧ B y y = 0 := by
  have hexi : ∃ y₀ : V, B x y₀ ≠ 0 := by
    by_contra h
    have h0 : ∀ y : V, B x y = 0 := by
      intro y
      by_contra hy
      exact h ⟨y, hy⟩
    exact hx (hND.1 x h0)
  obtain ⟨y₀, hy₀⟩ := hexi
  set d : K := B x y₀ with hd_def
  have hd : d ≠ 0 := by rw [hd_def]; exact hy₀
  let y : V := d⁻¹ • y₀ - (d⁻¹ * d⁻¹ * B y₀ y₀ / 2) • x
  refine ⟨y, ?_, ?_⟩
  · have hxy : B x y = d⁻¹ * d := by
      simp only [y, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hxx, mul_zero, sub_zero]
      rw [← hd_def]
    rw [hxy]
    exact inv_mul_cancel₀ hd
  · have hsym : B y₀ x = d := hSymm.eq y₀ x
    simp only [y, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hxx, mul_zero, zero_mul, sub_zero, add_zero, hsym]
    rw [← hd_def]
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    field_simp [hd, htwo]
    ring

/-- The determinant of an orthogonal reflection is `-1`. -/
theorem det_orthRefl {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    [FiniteDimensional K V] {u : V} (hu : B u u ≠ 0) :
    LinearMap.det (orthRefl B u) = -1 := by
  classical
  have hu0 : u ≠ 0 := fun h => hu (by simp [h])
  let p : Submodule K V := K ∙ u
  let U : Submodule K V := B.orthogonal p
  have hcompl : IsCompl p U :=
    LinearMap.BilinForm.isCompl_span_singleton_orthogonal (B := B) hu
  let e : (p × U) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl p U hcompl
  let h : (p × U) →ₗ[K] (p × U) :=
    (e.symm : V →ₗ[K] p × U) ∘ₗ orthRefl B u ∘ₗ (e : p × U →ₗ[K] V)
  have hval : ∀ (x : p) (y : U), h (x, y) = (-x, y) := by
    intro x y
    have hx : orthRefl B u (x : V) = -(x : V) :=
      orthRefl_mem_span_singleton hu x.2
    have hy : orthRefl B u (y : V) = (y : V) := by
      apply orthRefl_of_mem_orthogonal hSymm
      exact y.2
    apply e.injective
    change e (e.symm (orthRefl B u (e (x, y)))) = e (-x, y)
    rw [e.apply_symm_apply]
    have he : e (x, y) = (x : V) + (y : V) :=
      Submodule.coe_prodEquivOfIsCompl' p U hcompl (x, y)
    have he' : e (-x, y) = -(x : V) + (y : V) := by
      rw [Submodule.coe_prodEquivOfIsCompl' p U hcompl (-x, y)]
      simp
    rw [he, he', map_add, hx, hy]
  have hprod : h = LinearMap.prodMap (-LinearMap.id : p →ₗ[K] p) (LinearMap.id : U →ₗ[K] U) := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rw [hval x y]
    simp
  have hdet : LinearMap.det h = (-1 : K) := by
    rw [hprod, LinearMap.det_prodMap]
    have hp1 : Module.finrank K p = 1 := finrank_span_singleton hu0
    have h1 : LinearMap.det (-LinearMap.id : p →ₗ[K] p) = (-1 : K) := by
      rw [show (-LinearMap.id : p →ₗ[K] p) = (-1 : K) • LinearMap.id from by
        ext x; simp]
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, hp1, pow_one]
    have h2 : LinearMap.det (LinearMap.id : U →ₗ[K] U) = 1 := LinearMap.det_id
    rw [h1, h2, mul_one]
  have hconj : LinearMap.det (orthRefl B u) = LinearMap.det h := by
    simpa [h] using (LinearMap.det_conj (orthRefl B u) e.symm).symm
  rw [hconj, hdet]
