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
  classical
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  let J : Ideal A := Ring.jacobson A
  obtain ⟨N₀, hN₀⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hJN : J ^ max N₀ 1 = ⊥ := by
    apply le_bot_iff.mp
    exact (Ideal.pow_le_pow_right (le_max_left N₀ 1)).trans (le_of_eq hN₀)
  have hN1 : 1 ≤ max N₀ 1 := le_max_right N₀ 1
  -- Artin–Wedderburn on `A ⧸ J`.
  obtain ⟨n, D, d, hD, hd, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A ⧸ J)
  let σ : A →+* ∀ b : Fin n, Matrix (Fin (d b)) (Fin (d b)) (D b) :=
    φ.toRingHom.comp (Ideal.Quotient.mk J)
  have hσ_surj : Function.Surjective σ :=
    φ.surjective.comp Ideal.Quotient.mk_surjective
  have hker_σ : ∀ a : A, σ a = 0 → a ∈ J := by
    intro a ha
    have : Ideal.Quotient.mk J a = 0 := φ.injective (by simpa [σ] using ha)
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  let π : Fin n → ∀ b : Fin n, Matrix (Fin (d b)) (Fin (d b)) (D b) :=
    fun b => Pi.single b 1
  have hπ_idem : ∀ b, π b * π b = π b := by
    intro b
    ext b'
    simp [π]
    by_cases h : b' = b <;> simp [h]
  have hπ_orth : ∀ b b', b ≠ b' → π b * π b' = 0 := by
    intro b b' hne
    ext b''
    simp [π]
    by_cases h1 : b'' = b <;> by_cases h2 : b'' = b' <;> simp [h1, h2, hne]
  have hπ_sum : (∑ b : Fin n, π b) = 1 := by
    ext b
    simp [π]
  have hπ_comm : ∀ (b : Fin n) (r : ∀ c, Matrix (Fin (d c)) (Fin (d c)) (D c)),
      r * π b = π b * r := by
    intro b r
    ext b'
    by_cases h : b' = b
    · subst h; simp [π]
    · simp [π, h]
  -- Lift each central idempotent `π b` to an idempotent `e b : A`.
  have hlift : ∀ b : Fin n, ∃ eb : A, eb * eb = eb ∧ σ eb = π b := by
    intro b
    obtain ⟨x, hx⟩ := hσ_surj (π b)
    have hxx : x * x - x ∈ J := by
      apply hker_σ
      rw [map_sub, map_mul, hx, hπ_idem b, sub_self]
    obtain ⟨eb, heb, hmod⟩ := idempotentLift_mod_pow_eq_bot hN1 hJN hxx
    refine ⟨eb, heb, ?_⟩
    change φ (Ideal.Quotient.mk J eb) = π b
    rw [hmod]
    exact hx
  choose e he_idem he_σ using hlift
  -- For any simple `A`-module `S`, there is a unique block `b` where `e b` acts as `id`.
  have hblock_exists : ∀ {S : Type*} [AddCommGroup S] [Module A S] [IsSimpleModule A S],
      ∃ b : Fin n, (∀ s : S, e b • s = s) ∧ (∀ b', b' ≠ b → ∀ s : S, e b' • s = 0) := by
    intro S _ _ _
    have hdich : ∀ b : Fin n, (∀ s : S, e b • s = s) ∨ (∀ s : S, e b • s = 0) := by
      intro b
      let μ : S →ₗ[A] S :=
        { toFun := fun s => e b • s
          map_add' := fun s₁ s₂ => smul_add (e b) s₁ s₂
          map_smul' := fun a s => by
            simp only [RingHom.id_apply]
            have hcomm : e b * a - a * e b ∈ J := by
              apply hker_σ
              rw [map_sub, map_mul, map_mul, he_σ b, hπ_comm b (σ a), sub_self]
            have h0 := jacobson_smul_eq_zero hcomm s
            rw [sub_smul, sub_eq_zero, mul_smul, mul_smul] at h0
            exact h0 }
      rcases LinearMap.bijective_or_eq_zero μ with hbij | hzero
      · left
        intro s
        have hsq : μ (μ s) = μ s := by
          change e b • (e b • s) = e b • s
          rw [← mul_smul, he_idem b]
        exact hbij.1 hsq
      · right
        intro s
        exact congrArg (fun g : S →ₗ[A] S => g s) hzero
    have hsum_id : ∀ s : S, (∑ b : Fin n, e b • s) = s := by
      intro s
      have hmem : (1 - ∑ b : Fin n, e b) ∈ J := by
        apply hker_σ
        rw [map_sub, map_one, map_sum]
        simp_rw [he_σ]
        rw [hπ_sum, sub_self]
      have h0 := jacobson_smul_eq_zero hmem s
      rw [sub_smul, one_smul, Finset.sum_smul, sub_eq_zero] at h0
      exact h0.symm
    obtain ⟨s₀, s₁, hs01⟩ := (IsSimpleModule.nontrivial A S).exists_pair_ne
    have hne : s₁ - s₀ ≠ 0 := sub_ne_zero.mpr hs01.symm
    have hex : ∃ b : Fin n, ¬ (∀ s : S, e b • s = 0) := by
      by_contra hall
      push_neg at hall
      have h := hsum_id (s₁ - s₀)
      simp_rw [hall, Finset.sum_const_zero] at h
      exact hne h.symm
    obtain ⟨b, hb⟩ := hex
    have hbid : ∀ s : S, e b • s = s := (hdich b).resolve_right hb
    refine ⟨b, hbid, fun b' hne' s => ?_⟩
    have hmul : e b' * e b ∈ J := by
      apply hker_σ
      rw [map_mul, he_σ b', he_σ b, hπ_orth b' b hne']
    have h0 := jacobson_smul_eq_zero hmul s
    rw [mul_smul, hbid s] at h0
    exact h0
  -- Any two simple `A`-modules in the same block `b` are `A`-linearly isomorphic.
  have hsame : ∀ {S₁ S₂ : Type*} [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
      [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂] (b : Fin n),
      (∀ s : S₁, e b • s = s) → (∀ s : S₂, e b • s = s) → Nonempty (S₁ ≃ₗ[A] S₂) := by
    intro S₁ S₂ _ _ _ _ _ _ b h₁ h₂
    let σb : A →+* Matrix (Fin (d b)) (Fin (d b)) (D b) :=
      (Pi.evalRingHom _ b).comp σ
    have hσb_surj : Function.Surjective σb :=
      (Function.surjective_eval b).comp hσ_surj
    have hker_kill : ∀ {S : Type*} [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        (∀ s : S, e b • s = s) → ∀ a : A, σb a = 0 → ∀ s : S, a • s = 0 := by
      intro S _ _ _ hb_id a ha s
      have hmem : a * e b ∈ J := by
        apply hker_σ
        ext b' i j
        simp [map_mul, he_σ b]
        by_cases h : b' = b
        · subst h
          simpa [σb, π] using ha
        · simp [π, h]
      have h0 := jacobson_smul_eq_zero hmem s
      rw [mul_smul, hb_id s] at h0
      exact h0
    haveI : NeZero (d b) := hd b
    haveI : Nonempty (Fin (d b)) := ⟨⟨0, NeZero.pos (d b)⟩⟩
    haveI : DivisionRing (D b) := hD b
    haveI : IsSimpleRing (Matrix (Fin (d b)) (Fin (d b)) (D b)) := inferInstance
    haveI : IsArtinianRing (Matrix (Fin (d b)) (Fin (d b)) (D b)) := inferInstance
    exact nonempty_linearEquiv_of_surjective_ker_le σb hσb_surj
      (@hker_kill S₁ _ _ _ h₁) (@hker_kill S₂ _ _ _ h₂)
  -- Assign block indices to every composition factor of `cM` and `cN`.
  haveI hsimpleM : ∀ i : Fin cM.length, IsSimpleModule A (bnFactor cM i) :=
    isSimpleModule_bnFactor cM
  haveI hsimpleN : ∀ j : Fin cN.length, IsSimpleModule A (bnFactor cN j) :=
    isSimpleModule_bnFactor cN
  let bM : Fin cM.length → Fin n := fun i =>
    Classical.choose (@hblock_exists (bnFactor (A := A) (M := M) cM i) _ _ (hsimpleM i))
  have hbM_id : ∀ i : Fin cM.length, ∀ s : bnFactor cM i, e (bM i) • s = s := by
    intro i s
    exact (Classical.choose_spec (@hblock_exists (bnFactor (A := A) (M := M) cM i) _ _ (hsimpleM i))).1 s
  have hbM_zero : ∀ i : Fin cM.length, ∀ b : Fin n, b ≠ bM i → ∀ s : bnFactor cM i, e b • s = 0 := by
    intro i b hne s
    exact (Classical.choose_spec (@hblock_exists (bnFactor (A := A) (M := M) cM i) _ _ (hsimpleM i))).2 b hne s
  let bN : Fin cN.length → Fin n := fun j =>
    Classical.choose (@hblock_exists (bnFactor (A := A) (M := N) cN j) _ _ (hsimpleN j))
  have hbN_id : ∀ j : Fin cN.length, ∀ s : bnFactor cN j, e (bN j) • s = s := by
    intro j s
    exact (Classical.choose_spec (@hblock_exists (bnFactor (A := A) (M := N) cN j) _ _ (hsimpleN j))).1 s
  have hbN_zero : ∀ j : Fin cN.length, ∀ b : Fin n, b ≠ bN j → ∀ s : bnFactor cN j, e b • s = 0 := by
    intro j b hne s
    exact (Classical.choose_spec (@hblock_exists (bnFactor (A := A) (M := N) cN j) _ _ (hsimpleN j))).2 b hne s
  refine ⟨n, e, bM, bN, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b
    exact ⟨fun h => h ▸ hbM_id i, fun h => hbM_zero i b h⟩
  · intro j b
    exact ⟨fun h => h ▸ hbN_id j, fun h => hbN_zero j b h⟩
  · intro i₁ i₂ heq
    exact @hsame (bnFactor cM i₁) (bnFactor cM i₂) _ _ (hsimpleM i₁) _ _ (hsimpleM i₂)
      (bM i₁) (hbM_id i₁) (heq ▸ hbM_id i₂)
  · intro j₁ j₂ heq
    exact @hsame (bnFactor cN j₁) (bnFactor cN j₂) _ _ (hsimpleN j₁) _ _ (hsimpleN j₂)
      (bN j₁) (hbN_id j₁) (heq ▸ hbN_id j₂)
  · intro i j heq
    exact @hsame (bnFactor cM i) (bnFactor cN j) _ _ (hsimpleM i) _ _ (hsimpleN j)
      (bM i) (hbM_id i) (heq ▸ hbN_id j)

end BrauerNesbitt
