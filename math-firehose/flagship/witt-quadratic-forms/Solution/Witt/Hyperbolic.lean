import Solution.Witt.Reflection

/-!
# The radical extension step

If `U` is a degenerate subspace and `F` is an isometric embedding of `U`, then `U` can be
enlarged by one dimension — adding a hyperbolic partner `x` of a radical vector `u` — while
extending `F`.  This is the step that lets the main induction avoid every case split on
`x - z ∈ H ∩ Hᗮ`.

Adapted (and specialized to symmetric forms in odd characteristic) from the Apache-2.0
licensed development `AxiomMath/LeanEval-solutions`, file
`cfsg/LeanEval/NikolovSegal/Inputs/APRForms27/FormsWitt.lean`.
-/

namespace Witt

open LinearMap

variable {K : Type*} [Field K] [NeZero (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- One extension step of Witt's theorem across a radical vector of the domain. -/
theorem witt_extend_step {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    [FiniteDimensional K V]
    (U : Submodule K V) (F : V →ₗ[K] V)
    (hiso : ∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y')
    (hinj : ∀ y ∈ U, F y = 0 → y = 0)
    (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hrad : ∀ y ∈ U, B u y = 0) :
    ∃ (U' : Submodule K V) (F' : V →ₗ[K] V), U < U' ∧ (∀ y ∈ U, F' y = F y) ∧
      (∀ y ∈ U', ∀ y' ∈ U', B (F' y) (F' y') = B y y') ∧
      (∀ y ∈ U', F' y = 0 → y = 0) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨x0, hx0⟩ : ∃ x0, B u x0 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu0 (hB.1 u h)
  set x : V := (B u x0)⁻¹ • x0 with hxdef
  have hx : B u x = 1 := by
    rw [hxdef, map_smul, smul_eq_mul]
    field_simp
  have hker : LinearMap.ker (F.domRestrict U) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    exact Subtype.ext (hinj y y.2 (by simpa using hy))
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective (F.domRestrict U) hker
  let lam : V →ₗ[K] K := (B x) ∘ₗ U.subtype ∘ₗ h
  set x1 : V := (B.toDual hB).symm lam with hx1def
  have hx1 : ∀ w, B x1 w = B x (h w) := by
    intro w
    have h1 := LinearMap.congr_fun ((B.toDual hB).apply_symm_apply lam) w
    rw [LinearMap.BilinForm.toDual_def] at h1
    exact h1
  have hx1U : ∀ y ∈ U, B x1 (F y) = B x y := by
    intro y hy
    rw [hx1]
    have h1 := congrArg (fun t : U →ₗ[K] U => (t ⟨y, hy⟩ : U)) hh
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [show (F.domRestrict U) ⟨y, hy⟩ = F y by rw [LinearMap.domRestrict_apply]] at h1
    rw [h1]
  have hx1U' : ∀ y ∈ U, B (F y) x1 = B y x := by
    intro y hy
    rw [hS.eq (F y) x1, hx1U y hy]
    exact hS.eq x y
  have hBFu : B (F u) (F u) = 0 := by
    rw [hiso u hu u hu]
    exact hrad u hu
  have hxu : B x u = 1 := by
    rw [hS.eq x u]
    exact hx
  have e1 : B x1 (F u) = 1 := by rw [hx1U u hu, hxu]
  have e2 : B (F u) x1 = 1 := by rw [hx1U' u hu, hx]
  have expand : ∀ c : K, B (x1 + c • F u) (x1 + c • F u) = B x1 x1 + c * (1 + 1) := by
    intro c
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      e1, e2, hBFu]
    ring
  obtain ⟨c, hc⟩ : ∃ c : K, B (x1 + c • F u) (x1 + c • F u) = B x x := by
    refine ⟨(B x x - B x1 x1) / 2, ?_⟩
    rw [expand]
    field_simp
    ring
  set x2 : V := x1 + c • F u with hx2def
  have hx2x2 : B x2 x2 = B x x := hc
  have hFx : B (F u) x2 = 1 := by
    rw [hx2def, map_add, map_smul, e2, hBFu]
    simp
  have hx2U : ∀ y ∈ U, B (F y) x2 = B y x := by
    intro y hy
    have hyu : B y u = 0 := by rw [← hS.eq u y, hrad y hy]
    rw [hx2def, map_add, map_smul, hx1U' y hy, hiso y hy u hu, hyu]
    simp
  have hx2U' : ∀ y ∈ U, B x2 (F y) = B x y := by
    intro y hy
    rw [hS.eq x2 (F y), hx2U y hy]
    exact hS.eq y x
  let F' : V →ₗ[K] V := F + (B u).smulRight (x2 - F x)
  have hF'U : ∀ y ∈ U, F' y = F y := by
    intro y hy
    change (F + (B u).smulRight (x2 - F x)) y = F y
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, hrad y hy, smul_zero, add_zero]
  have hF'x : F' x = x2 := by
    change (F + (B u).smulRight (x2 - F x)) x = x2
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, hx, one_smul]
    abel
  have hxU : x ∉ U := by
    intro hxU
    have h1 := hrad x hxU
    rw [hx] at h1
    exact one_ne_zero h1
  have hmem : ∀ z ∈ U ⊔ K ∙ x,
      ∃ y ∈ U, ∃ a : K, z = y + a • x ∧ F' z = F y + a • x2 := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨y, hy, a, rfl, by rw [map_add, map_smul, hF'U y hy, hF'x]⟩
  refine ⟨U ⊔ K ∙ x, F', ?_, hF'U, ?_, ?_⟩
  · refine lt_of_le_of_ne le_sup_left fun h => hxU ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  · intro z hz z' hz'
    obtain ⟨y, hy, a, rfl, h1⟩ := hmem z hz
    obtain ⟨y', hy', a', rfl, h2⟩ := hmem z' hz'
    rw [h1, h2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hiso y hy y' hy', hx2U y hy, hx2U' y' hy', hx2x2]
  · intro z hz hz0
    obtain ⟨y, hy, a, rfl, h1⟩ := hmem z hz
    rw [h1] at hz0
    have h3 := congrArg (B (F u)) hz0
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hFx, mul_one, hiso u hu y hy, hrad y hy] at h3
    have ha : a = 0 := by simpa using h3
    subst ha
    simp only [zero_smul, add_zero] at hz0 ⊢
    exact hinj y hy hz0

end Witt
