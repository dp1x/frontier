import Solution.Witt.Hyperbolic

/-!
# Witt's extension theorem

* `Witt.WittStmt B`: an isometric embedding of a subspace extends to an isometry of the space.
* `Witt.witt_symm_nondeg`: the case of a nondegenerate source subspace, by induction on the
  ambient dimension using the orthogonal complement of an anisotropic vector.
* `Witt.witt_aux`: the general case, by a double strong induction on `finrank K V` and
  `finrank K V - finrank K U`; degenerate `U` is handled by `Witt.witt_extend_step`.
* `Witt.witt_extension_aux`: the statement for a linear isometric embedding `U →ₗ[K] V`.

Adapted (and specialized to symmetric forms in odd characteristic) from the Apache-2.0
licensed development `AxiomMath/LeanEval-solutions`, file
`cfsg/LeanEval/NikolovSegal/Inputs/APRForms27/FormsWitt.lean`.
-/

namespace Witt

open LinearMap

universe u

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- The workhorse statement: every isometric embedding of a subspace extends to an isometry
of the whole space. -/
def WittStmt {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) : Prop :=
  ∀ (U : Submodule K V) (F : V →ₗ[K] V),
    (∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y') →
    (∀ y ∈ U, F y = 0 → y = 0) →
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y

/-- Witt's theorem when the source subspace is nondegenerate.  The induction is on the ambient
dimension: split off an anisotropic `u`, use it to conjugate `F u` back to `u`, and recurse on
`uᗮ`. -/
theorem witt_symm_nondeg {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V →
      (B.restrict W).Nondegenerate → WittStmt (B.restrict W))
    (U : Submodule K V) (F : V →ₗ[K] V)
    (hiso : ∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y')
    (hinj : ∀ y ∈ U, F y = 0 → y = 0)
    (hrad : ∀ u ∈ U, (∀ y ∈ U, B u y = 0) → u = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y := by
  have hR : B.IsRefl := hS.isRefl
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hU : U = ⊥
  · subst hU
    refine ⟨LinearEquiv.refl K V, fun _ _ => rfl, fun y hy => ?_⟩
    rw [Submodule.mem_bot] at hy
    subst hy
    simp
  · obtain ⟨u0, hu0, hu00⟩ := (Submodule.ne_bot_iff U).mp hU
    obtain ⟨u, huU, hu⟩ : ∃ u ∈ U, B u u ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hu00
      apply hrad u0 hu0
      intro y hy
      have h := hcon (u0 + y) (U.add_mem hu0 hy)
      have h0 := hcon u0 hu0
      have h1 := hcon y hy
      have hsum : B (u0 + y) (u0 + y) = B u0 u0 + 2 * B u0 y + B y y := by
        simp only [map_add, LinearMap.add_apply, hS.eq y u0]
        ring
      rw [hsum, h0, h1] at h
      have h' : (2 : K) * B u0 y = 0 := by simpa using h
      exact (mul_eq_zero.mp h').resolve_left h2
    have hu0 : u ≠ 0 := fun h => hu (by simp [h])
    have hFu : B (F u) (F u) = B u u := hiso u huU u huU
    obtain ⟨φ, hφ, hφu⟩ := exists_isometry_of_norm hS (F u) u hFu (by rw [hFu]; exact hu)
    have hφsymm : ∀ a b, B (φ.symm a) (φ.symm b) = B a b := by
      intro a b
      have h := hφ (φ.symm a) (φ.symm b)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
      exact h.symm
    let F1 : V →ₗ[K] V := φ.toLinearMap ∘ₗ F
    have hF1 : ∀ y, F1 y = φ (F y) := fun _ => rfl
    have iso1 : ∀ y ∈ U, ∀ y' ∈ U, B (F1 y) (F1 y') = B y y' := by
      intro y hy y' hy'
      rw [hF1, hF1, hφ]
      exact hiso y hy y' hy'
    have inj1 : ∀ y ∈ U, F1 y = 0 → y = 0 := by
      intro y hy h
      exact hinj y hy (by simpa [hF1] using h)
    have hF1u : F1 u = u := hφu
    set c : K := B u u with hc
    have hc0 : c ≠ 0 := hc ▸ hu
    set V' : Submodule K V := B.orthogonal (K ∙ u) with hV'
    have hmemV' : ∀ v, v ∈ V' ↔ B u v = 0 := by
      intro v
      constructor
      · intro h
        exact h u (Submodule.mem_span_singleton_self u)
      · intro h n hn
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hn
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h, mul_zero]
    have hndV' : (B.restrict V').Nondegenerate :=
      LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hB hR hu
    have hdimV' : Module.finrank K V' < Module.finrank K V := by
      rw [hV', LinearMap.BilinForm.finrank_orthogonal hB, finrank_span_singleton hu0]
      haveI : Nontrivial V := ⟨u, 0, hu0⟩
      have := Module.finrank_pos (R := K) (M := V)
      omega
    let q : V →ₗ[K] V := LinearMap.id - (c⁻¹ • B u).smulRight u
    have hqv : ∀ v, q v = v - (c⁻¹ * B u v) • u := by
      intro v
      simp [q]
    have hq : ∀ v, B u (q v) = 0 := by
      intro v
      rw [hqv]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      ring
    let Q : V →ₗ[K] V' := LinearMap.codRestrict V' q (fun v => (hmemV' _).mpr (hq v))
    have hQ : ∀ v, (Q v : V) = q v := fun _ => rfl
    have hqfix : ∀ v, B u v = 0 → q v = v := by
      intro v hv
      rw [hqv, hv]
      simp
    have hF1y : ∀ y ∈ U, B u y = 0 → B u (F1 y) = 0 := by
      intro y hy h
      have h1 := iso1 u huU y hy
      rwa [hF1u, h] at h1
    let F'' : V' →ₗ[K] V' := Q ∘ₗ F1 ∘ₗ V'.subtype
    have hF'' : ∀ y : V', (y : V) ∈ U → (F'' y : V) = F1 y := by
      intro y hy
      show q (F1 y) = F1 y
      exact hqfix _ (hF1y y hy ((hmemV' _).mp y.2))
    obtain ⟨g', hg'iso, hg'U⟩ := ih V' hdimV' hndV' (U.comap V'.subtype) F''
      (by
        intro y hy y' hy'
        simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          Submodule.coe_subtype]
        rw [hF'' y hy, hF'' y' hy']
        exact iso1 _ hy _ hy')
      (by
        intro y hy h0
        apply Subtype.ext
        show (y : V) = 0
        apply inj1 _ hy
        have h3 := hF'' y hy
        rw [h0] at h3
        simpa using h3.symm)
    let g0 : V →ₗ[K] V := (c⁻¹ • B u).smulRight u + V'.subtype ∘ₗ g'.toLinearMap ∘ₗ Q
    have hg0 : ∀ v, g0 v = (c⁻¹ * B u v) • u + ((g' (Q v) : V') : V) := by
      intro v
      simp [g0]
    have decomp : ∀ v, (c⁻¹ * B u v) • u + q v = v := by
      intro v
      rw [hqv]
      abel
    have hiso' : ∀ v w, B (g0 v) (g0 w) = B v w := by
      intro v w
      have hgx : ∀ v, B u ((g' (Q v) : V') : V) = 0 := fun v => (hmemV' _).mp (g' (Q v)).2
      have hgx' : ∀ v, B ((g' (Q v) : V') : V) u = 0 := fun v => by
        rw [hS.eq ((g' (Q v) : V') : V) u]
        exact hgx v
      have hqx : ∀ v, B (q v) u = 0 := fun v => by
        rw [hS.eq (q v) u]
        exact hq v
      have e1 : B ((g' (Q v) : V')) ((g' (Q w) : V')) = B (q v) (q w) := by
        have h := hg'iso (Q v) (Q w)
        simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          Submodule.coe_subtype] using h
      conv_rhs => rw [← decomp v, ← decomp w]
      rw [hg0, hg0]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hgx, hgx', hqx, hq, e1]
    have hinjg : Function.Injective g0 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply hB.1 v
      intro w
      rw [← hiso' v w, hv]
      simp
    have hsurj : Function.Surjective g0 := (LinearMap.injective_iff_surjective).mp hinjg
    refine ⟨(LinearEquiv.ofBijective g0 ⟨hinjg, hsurj⟩).trans φ.symm, fun x y => ?_, fun y hy => ?_⟩
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hφsymm, LinearEquiv.ofBijective_apply,
        LinearEquiv.ofBijective_apply]
      exact hiso' x y
    · rw [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
      have hqy : q y ∈ U := by
        rw [hqv]
        exact U.sub_mem hy (U.smul_mem _ huU)
      have h1 : ((g' (Q y) : V') : V) = F1 (q y) := by
        have h2 := hg'U (Q y) (by simpa [hQ] using hqy)
        rw [h2, hF'' _ (by simpa [hQ] using hqy)]
        rfl
      have hg0y : g0 y = (c⁻¹ * B u y) • u + F1 (q y) := by
        rw [hg0, h1]
      rw [hg0y]
      have hsum : (c⁻¹ * B u y) • u + F1 (q y) = F1 y := by
        conv_rhs => rw [← decomp y]
        rw [map_add, map_smul, hF1u]
      rw [hsum, hF1, LinearEquiv.symm_apply_apply]

/-- Witt's theorem, by induction on the dimension of the ambient space and, inside, on the
codimension of the subspace. -/
theorem witt_aux : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V), B.Nondegenerate → B.IsSymm → Module.finrank K V = n →
    WittStmt B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro V _ _ _ B hB hS hn
  have key : ∀ d : ℕ, ∀ (U : Submodule K V) (F : V →ₗ[K] V),
      Module.finrank K V - Module.finrank K U = d →
      (∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y') →
      (∀ y ∈ U, F y = 0 → y = 0) →
      ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
    intro U F hd hiso hinj
    by_cases hrad : ∀ u ∈ U, (∀ y ∈ U, B u y = 0) → u = 0
    · exact witt_symm_nondeg hB hS (fun W hW hnd =>
        ihn (Module.finrank K W) (hn ▸ hW) W (B.restrict W) hnd (hS.restrict W) rfl)
        U F hiso hinj hrad
    · push_neg at hrad
      obtain ⟨u, hu, h0, hu0⟩ := hrad
      obtain ⟨U', F', hlt, hF', hiso', hinj'⟩ := witt_extend_step hB hS U F hiso hinj u hu hu0 h0
      have hlt' : Module.finrank K V - Module.finrank K U' < d := by
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_le U'
        omega
      obtain ⟨g, hg, hgU'⟩ := ihd _ hlt' U' F' rfl hiso' hinj'
      exact ⟨g, hg, fun y hy => by rw [hgU' y (hlt.le hy), hF' y hy]⟩
  intro U F hiso hinj
  exact key _ U F rfl hiso hinj

/-- Witt's theorem for an isometric linear embedding `U →ₗ[K] V`: it extends to an isometry
of `V`. -/
theorem witt_extension_aux {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (U : Submodule K V) (f : U →ₗ[K] V) (hinj : Function.Injective f)
    (hiso : ∀ x y : U, B (f x) (f y) = B x y) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ u : U, g u = f u := by
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  have hFu : ∀ u : U, F u = f u := fun u => by simpa using LinearMap.congr_fun hF u
  obtain ⟨g, hg, hgU⟩ := witt_aux (Module.finrank K V) V B hB hS rfl U F
    (fun y hy y' hy' => by
      rw [hFu ⟨y, hy⟩, hFu ⟨y', hy'⟩]
      exact hiso ⟨y, hy⟩ ⟨y', hy'⟩)
    (fun y hy h0 => by
      have h1 : f ⟨y, hy⟩ = 0 := by rw [← hFu ⟨y, hy⟩]; exact h0
      have h2 : (⟨y, hy⟩ : U) = 0 := hinj (by simpa using h1)
      simpa using congrArg Subtype.val h2)
  exact ⟨g, hg, fun u => by rw [hgU u u.2, hFu]⟩

/- Temporary bisect probes, deleted before the final run. -/

theorem probeA {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem probeB {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V →
      (B.restrict W).Nondegenerate → True) : True :=
  trivial

theorem probeC {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V →
      (B.restrict W).Nondegenerate → WittStmt (B.restrict W)) : True :=
  trivial

theorem probeD {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (ih : ∀ (X : Submodule K V), Module.finrank K X < Module.finrank K V →
      (B.restrict X).Nondegenerate → WittStmt (B.restrict X)) : True :=
  trivial

end Witt
