import Mathlib
import Solution.BrauerNesbitt.IdempotentLift
import Solution.BrauerNesbitt.Filtration

namespace BrauerNesbitt

/-- If `f : R →+* S` is a surjective ring homomorphism onto a simple Artinian ring `S`,
and `M₁, M₂` are simple `R`-modules (in possibly different universes) annihilated by `ker f`,
then `M₁` and `M₂` are `R`-linearly isomorphic. -/
theorem nonempty_linearEquiv_of_surjective_ker_le
    {R S M₁ M₂ : Type*} [Ring R] [Ring S] [IsSimpleRing S] [IsArtinianRing S]
    [AddCommGroup M₁] [Module R M₁] [IsSimpleModule R M₁]
    [AddCommGroup M₂] [Module R M₂] [IsSimpleModule R M₂]
    (f : R →+* S) (hf : Function.Surjective f)
    (h₁ : ∀ r, f r = 0 → ∀ m : M₁, r • m = 0)
    (h₂ : ∀ r, f r = 0 → ∀ m : M₂, r • m = 0) :
    Nonempty (M₁ ≃ₗ[R] M₂) := by
  letI smul₁ : SMul S M₁ := ⟨fun s m => (hf s).choose • m⟩
  have hsmul₁ : ∀ r (m : M₁), f r • m = r • m := by
    intro r m
    change (hf (f r)).choose • m = r • m
    have hdiff : f ((hf (f r)).choose - r) = 0 := by
      rw [map_sub, (hf (f r)).choose_spec, sub_self]
    have h0 := h₁ _ hdiff m
    rwa [sub_smul, sub_eq_zero] at h0
  letI mod₁ : Module S M₁ := hf.moduleLeft f hsmul₁
  have hSimple₁ : IsSimpleModule S M₁ := by
    rw [isSimpleModule_iff]
    let eSub : Submodule R M₁ ≃o Submodule S M₁ :=
      { toFun := fun U =>
          { carrier := U
            add_mem' := U.add_mem'
            zero_mem' := U.zero_mem'
            smul_mem' := fun s x hx => by
              obtain ⟨r, rfl⟩ := hf s
              rw [hsmul₁]
              exact U.smul_mem r hx }
        invFun := fun V =>
          { carrier := V
            add_mem' := V.add_mem'
            zero_mem' := V.zero_mem'
            smul_mem' := fun r x hx => by
              rw [← hsmul₁]
              exact V.smul_mem (f r) hx }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact eSub.isSimpleOrder_iff.mp ((isSimpleModule_iff R M₁).mp inferInstance)
  letI smul₂ : SMul S M₂ := ⟨fun s m => (hf s).choose • m⟩
  have hsmul₂ : ∀ r (m : M₂), f r • m = r • m := by
    intro r m
    change (hf (f r)).choose • m = r • m
    have hdiff : f ((hf (f r)).choose - r) = 0 := by
      rw [map_sub, (hf (f r)).choose_spec, sub_self]
    have h0 := h₂ _ hdiff m
    rwa [sub_smul, sub_eq_zero] at h0
  letI mod₂ : Module S M₂ := hf.moduleLeft f hsmul₂
  have hSimple₂ : IsSimpleModule S M₂ := by
    rw [isSimpleModule_iff]
    let eSub : Submodule R M₂ ≃o Submodule S M₂ :=
      { toFun := fun U =>
          { carrier := U
            add_mem' := U.add_mem'
            zero_mem' := U.zero_mem'
            smul_mem' := fun s x hx => by
              obtain ⟨r, rfl⟩ := hf s
              rw [hsmul₂]
              exact U.smul_mem r hx }
        invFun := fun V =>
          { carrier := V
            add_mem' := V.add_mem'
            zero_mem' := V.zero_mem'
            smul_mem' := fun r x hx => by
              rw [← hsmul₂]
              exact V.smul_mem (f r) hx }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact eSub.isSimpleOrder_iff.mp ((isSimpleModule_iff R M₂).mp inferInstance)
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule S M₁ M₂
  exact ⟨{
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add'
    map_smul' := fun r m => by
      simp only [RingHom.id_apply, ← hsmul₁ r m, ← hsmul₂ r (e m)]
      exact e.map_smul (f r) m }⟩

/-- Every simple module over `A` is annihilated by `Ring.jacobson A`. -/
theorem jacobson_smul_eq_zero {A S : Type*} [Ring A] [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] {j : A} (hj : j ∈ Ring.jacobson A) (s : S) : j • s = 0 :=
  Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator A S hj) s

/-- Block decomposition of composition factors of two finite-dimensional `A`-modules
via characteristic-free lifts of central idempotents of `A ⧸ J(A)`. -/
theorem exists_block_idempotents_for_series
    {k A M N : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] [FiniteDimensional k M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N] [FiniteDimensional k N]
    (cM : CompositionSeries (Submodule A M)) (cN : CompositionSeries (Submodule A N)) :
    ∃ (n : ℕ) (e : Fin n → A) (bM : Fin cM.length → Fin n) (bN : Fin cN.length → Fin n),
      (∀ i b, (b = bM i → ∀ s : bnFactor cM i, e b • s = s) ∧
              (b ≠ bM i → ∀ s : bnFactor cM i, e b • s = 0)) ∧
      (∀ j b, (b = bN j → ∀ s : bnFactor cN j, e b • s = s) ∧
              (b ≠ bN j → ∀ s : bnFactor cN j, e b • s = 0)) ∧
      (∀ i₁ i₂, bM i₁ = bM i₂ → Nonempty (bnFactor cM i₁ ≃ₗ[A] bnFactor cM i₂)) ∧
      (∀ j₁ j₂, bN j₁ = bN j₂ → Nonempty (bnFactor cN j₁ ≃ₗ[A] bnFactor cN j₂)) ∧
      (∀ i j, bM i = bN j → Nonempty (bnFactor cM i ≃ₗ[A] bnFactor cN j)) := by
  sorry

end BrauerNesbitt
