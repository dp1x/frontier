import Mathlib
import Solution.BrauerNesbitt.IdempotentLift
import Solution.BrauerNesbitt.Filtration

namespace BrauerNesbitt

/-- If `f : R ΓåÆ+* S` is a surjective ring homomorphism onto a simple Artinian ring `S`,
and `MΓéü, MΓéé` are simple `R`-modules (in possibly different universes) annihilated by `ker f`,
then `MΓéü` and `MΓéé` are `R`-linearly isomorphic. -/
theorem nonempty_linearEquiv_of_surjective_ker_le
    {R S MΓéü MΓéé : Type*} [Ring R] [Ring S] [IsSimpleRing S] [IsArtinianRing S]
    [AddCommGroup MΓéü] [Module R MΓéü] [IsSimpleModule R MΓéü]
    [AddCommGroup MΓéé] [Module R MΓéé] [IsSimpleModule R MΓéé]
    (f : R ΓåÆ+* S) (hf : Function.Surjective f)
    (hΓéü : ΓêÇ r, f r = 0 ΓåÆ ΓêÇ m : MΓéü, r ΓÇó m = 0)
    (hΓéé : ΓêÇ r, f r = 0 ΓåÆ ΓêÇ m : MΓéé, r ΓÇó m = 0) :
    Nonempty (MΓéü ΓëâΓéù[R] MΓéé) := by
  letI smulΓéü : SMul S MΓéü := Γƒ¿fun s m => (hf s).choose ΓÇó mΓƒ⌐
  have hsmulΓéü : ΓêÇ r (m : MΓéü), f r ΓÇó m = r ΓÇó m := by
    intro r m
    change (hf (f r)).choose ΓÇó m = r ΓÇó m
    have hdiff : f ((hf (f r)).choose - r) = 0 := by
      rw [map_sub, (hf (f r)).choose_spec, sub_self]
    have h0 := hΓéü _ hdiff m
    rwa [sub_smul, sub_eq_zero] at h0
  letI modΓéü : Module S MΓéü := hf.moduleLeft f hsmulΓéü
  have hSimpleΓéü : IsSimpleModule S MΓéü := by
    rw [isSimpleModule_iff]
    let eSub : Submodule R MΓéü Γëâo Submodule S MΓéü :=
      { toFun := fun U =>
          { carrier := U
            add_mem' := U.add_mem'
            zero_mem' := U.zero_mem'
            smul_mem' := fun s x hx => by
              obtain Γƒ¿r, rflΓƒ⌐ := hf s
              rw [hsmulΓéü]
              exact U.smul_mem r hx }
        invFun := fun V =>
          { carrier := V
            add_mem' := V.add_mem'
            zero_mem' := V.zero_mem'
            smul_mem' := fun r x hx => by
              rw [ΓåÉ hsmulΓéü]
              exact V.smul_mem (f r) hx }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact eSub.isSimpleOrder_iff.mp ((isSimpleModule_iff R MΓéü).mp inferInstance)
  letI smulΓéé : SMul S MΓéé := Γƒ¿fun s m => (hf s).choose ΓÇó mΓƒ⌐
  have hsmulΓéé : ΓêÇ r (m : MΓéé), f r ΓÇó m = r ΓÇó m := by
    intro r m
    change (hf (f r)).choose ΓÇó m = r ΓÇó m
    have hdiff : f ((hf (f r)).choose - r) = 0 := by
      rw [map_sub, (hf (f r)).choose_spec, sub_self]
    have h0 := hΓéé _ hdiff m
    rwa [sub_smul, sub_eq_zero] at h0
  letI modΓéé : Module S MΓéé := hf.moduleLeft f hsmulΓéé
  have hSimpleΓéé : IsSimpleModule S MΓéé := by
    rw [isSimpleModule_iff]
    let eSub : Submodule R MΓéé Γëâo Submodule S MΓéé :=
      { toFun := fun U =>
          { carrier := U
            add_mem' := U.add_mem'
            zero_mem' := U.zero_mem'
            smul_mem' := fun s x hx => by
              obtain Γƒ¿r, rflΓƒ⌐ := hf s
              rw [hsmulΓéé]
              exact U.smul_mem r hx }
        invFun := fun V =>
          { carrier := V
            add_mem' := V.add_mem'
            zero_mem' := V.zero_mem'
            smul_mem' := fun r x hx => by
              rw [ΓåÉ hsmulΓéé]
              exact V.smul_mem (f r) hx }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact eSub.isSimpleOrder_iff.mp ((isSimpleModule_iff R MΓéé).mp inferInstance)
  obtain Γƒ¿eΓƒ⌐ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule S MΓéü MΓéé
  exact Γƒ¿{
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add'
    map_smul' := fun r m => by
      simp only [RingHom.id_apply, ΓåÉ hsmulΓéü r m, ΓåÉ hsmulΓéé r (e m)]
      exact e.map_smul (f r) m }Γƒ⌐

/-- Every simple module over `A` is annihilated by `Ring.jacobson A`. -/
theorem jacobson_smul_eq_zero {A S : Type*} [Ring A] [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] {j : A} (hj : j Γêê Ring.jacobson A) (s : S) : j ΓÇó s = 0 :=
  Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator A S hj) s

/-- Block decomposition of composition factors of two finite-dimensional `A`-modules
via characteristic-free lifts of central idempotents of `A Γº╕ J(A)`. -/
theorem exists_block_idempotents_for_series
    {k A M N : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] [FiniteDimensional k M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N] [FiniteDimensional k N]
    (cM : CompositionSeries (Submodule A M)) (cN : CompositionSeries (Submodule A N)) :
    Γêâ (n : Γäò) (e : Fin n ΓåÆ A) (bM : Fin cM.length ΓåÆ Fin n) (bN : Fin cN.length ΓåÆ Fin n),
      (ΓêÇ i b, (b = bM i ΓåÆ ΓêÇ s : bnFactor cM i, e b ΓÇó s = s) Γêº
              (b Γëá bM i ΓåÆ ΓêÇ s : bnFactor cM i, e b ΓÇó s = 0)) Γêº
      (ΓêÇ j b, (b = bN j ΓåÆ ΓêÇ s : bnFactor cN j, e b ΓÇó s = s) Γêº
              (b Γëá bN j ΓåÆ ΓêÇ s : bnFactor cN j, e b ΓÇó s = 0)) Γêº
      (ΓêÇ iΓéü iΓéé, bM iΓéü = bM iΓéé ΓåÆ Nonempty (bnFactor cM iΓéü ΓëâΓéù[A] bnFactor cM iΓéé)) Γêº
      (ΓêÇ jΓéü jΓéé, bN jΓéü = bN jΓéé ΓåÆ Nonempty (bnFactor cN jΓéü ΓëâΓéù[A] bnFactor cN jΓéé)) Γêº
      (ΓêÇ i j, bM i = bN j ΓåÆ Nonempty (bnFactor cM i ΓëâΓéù[A] bnFactor cN j)) := by
  classical
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  let J : Ideal A := Ring.jacobson A
  obtain Γƒ¿NΓéÇ, hNΓéÇΓƒ⌐ := IsArtinianRing.isNilpotent_jacobson A
  have hJN : J ^ max NΓéÇ 1 = ΓèÑ := by
    apply le_bot_iff.mp
    exact (Ideal.pow_le_pow_right (le_max_left NΓéÇ 1)).trans (le_of_eq hNΓéÇ)
  have hN1 : 1 Γëñ max NΓéÇ 1 := le_max_right NΓéÇ 1
  -- ArtinΓÇôWedderburn on `A Γº╕ J`.
  obtain Γƒ¿n, D, d, hD, hd, Γƒ¿╧åΓƒ⌐Γƒ⌐ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A Γº╕ J)
  let ╧â : A ΓåÆ+* ΓêÇ b : Fin n, Matrix (Fin (d b)) (Fin (d b)) (D b) :=
    ╧å.toRingHom.comp (Ideal.Quotient.mk J)
  have h╧â_surj : Function.Surjective ╧â :=
    ╧å.surjective.comp Ideal.Quotient.mk_surjective
  have hker_╧â : ΓêÇ a : A, ╧â a = 0 ΓåÆ a Γêê J := by
    intro a ha
    have : Ideal.Quotient.mk J a = 0 := ╧å.injective (by simpa [╧â] using ha)
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  let ╧Ç : Fin n ΓåÆ ΓêÇ b : Fin n, Matrix (Fin (d b)) (Fin (d b)) (D b) :=
    fun b => Pi.single b 1
  have h╧Ç_idem : ΓêÇ b, ╧Ç b * ╧Ç b = ╧Ç b := by
    intro b
    ext b'
    simp [╧Ç]
    by_cases h : b' = b <;> simp [h]
  have h╧Ç_orth : ΓêÇ b b', b Γëá b' ΓåÆ ╧Ç b * ╧Ç b' = 0 := by
    intro b b' hne
    ext b''
    simp [╧Ç]
    by_cases h1 : b'' = b <;> by_cases h2 : b'' = b' <;> simp [h1, h2, hne]
  have h╧Ç_sum : (Γêæ b : Fin n, ╧Ç b) = 1 := by
    ext b
    simp [╧Ç]
  have h╧Ç_comm : ΓêÇ (b : Fin n) (r : ΓêÇ c, Matrix (Fin (d c)) (Fin (d c)) (D c)),
      r * ╧Ç b = ╧Ç b * r := by
    intro b r
    ext b'
    by_cases h : b' = b
    ┬╖ subst h; simp [╧Ç]
    ┬╖ simp [╧Ç, h]
  -- Lift each central idempotent `╧Ç b` to an idempotent `e b : A`.
  have hlift : ΓêÇ b : Fin n, Γêâ eb : A, eb * eb = eb Γêº ╧â eb = ╧Ç b := by
    intro b
    obtain Γƒ¿x, hxΓƒ⌐ := h╧â_surj (╧Ç b)
    have hxx : x * x - x Γêê J := by
      apply hker_╧â
      rw [map_sub, map_mul, hx, h╧Ç_idem b, sub_self]
    obtain Γƒ¿eb, heb, hmodΓƒ⌐ := idempotentLift_mod_pow_eq_bot hN1 hJN hxx
    refine Γƒ¿eb, heb, ?_Γƒ⌐
    change ╧å (Ideal.Quotient.mk J eb) = ╧Ç b
    rw [hmod]
    exact hx
  choose e he_idem he_╧â using hlift
  -- For any simple `A`-module `S`, there is a unique block `b` where `e b` acts as `id`.
  have hblock_exists : ΓêÇ {S : Type*} [AddCommGroup S] [Module A S] [IsSimpleModule A S],
      Γêâ b : Fin n, (ΓêÇ s : S, e b ΓÇó s = s) Γêº (ΓêÇ b', b' Γëá b ΓåÆ ΓêÇ s : S, e b' ΓÇó s = 0) := by
    intro S _ _ _
    have hdich : ΓêÇ b : Fin n, (ΓêÇ s : S, e b ΓÇó s = s) Γê¿ (ΓêÇ s : S, e b ΓÇó s = 0) := by
      intro b
      let ╬╝ : S ΓåÆΓéù[A] S :=
        { toFun := fun s => e b ΓÇó s
          map_add' := fun sΓéü sΓéé => smul_add (e b) sΓéü sΓéé
          map_smul' := fun a s => by
            simp only [RingHom.id_apply]
            have hcomm : e b * a - a * e b Γêê J := by
              apply hker_╧â
              rw [map_sub, map_mul, map_mul, he_╧â b, h╧Ç_comm b (╧â a), sub_self]
            have h0 := jacobson_smul_eq_zero hcomm s
            rw [sub_smul, sub_eq_zero, mul_smul, mul_smul] at h0
            exact h0 }
      rcases LinearMap.bijective_or_eq_zero ╬╝ with hbij | hzero
      ┬╖ left
        intro s
        have hsq : ╬╝ (╬╝ s) = ╬╝ s := by
          change e b ΓÇó (e b ΓÇó s) = e b ΓÇó s
          rw [ΓåÉ mul_smul, he_idem b]
        exact hbij.1 hsq
      ┬╖ right
        intro s
        exact congrArg (fun g : S ΓåÆΓéù[A] S => g s) hzero
    have hsum_id : ΓêÇ s : S, (Γêæ b : Fin n, e b ΓÇó s) = s := by
      intro s
      have hmem : (1 - Γêæ b : Fin n, e b) Γêê J := by
        apply hker_╧â
        rw [map_sub, map_one, map_sum]
        simp_rw [he_╧â]
        rw [h╧Ç_sum, sub_self]
      have h0 := jacobson_smul_eq_zero hmem s
      rw [sub_smul, one_smul, Finset.sum_smul, sub_eq_zero] at h0
      exact h0.symm
    obtain Γƒ¿sΓéÇ, sΓéü, hs01Γƒ⌐ := (IsSimpleModule.nontrivial A S).exists_pair_ne
    have hne : sΓéü - sΓéÇ Γëá 0 := sub_ne_zero.mpr hs01.symm
    have hex : Γêâ b : Fin n, ┬¼ (ΓêÇ s : S, e b ΓÇó s = 0) := by
      by_contra hall
      push_neg at hall
      have h := hsum_id (sΓéü - sΓéÇ)
      simp_rw [hall, Finset.sum_const_zero] at h
      exact hne h.symm
    obtain Γƒ¿b, hbΓƒ⌐ := hex
    have hbid : ΓêÇ s : S, e b ΓÇó s = s := (hdich b).resolve_right hb
    refine Γƒ¿b, hbid, fun b' hne' s => ?_Γƒ⌐
    have hmul : e b' * e b Γêê J := by
      apply hker_╧â
      rw [map_mul, he_╧â b', he_╧â b, h╧Ç_orth b' b hne']
    have h0 := jacobson_smul_eq_zero hmul s
    rw [mul_smul, hbid s] at h0
    exact h0
  -- Any two simple `A`-modules in the same block `b` are `A`-linearly isomorphic.
  have hsame : ΓêÇ {SΓéü SΓéé : Type*} [AddCommGroup SΓéü] [Module A SΓéü] [IsSimpleModule A SΓéü]
      [AddCommGroup SΓéé] [Module A SΓéé] [IsSimpleModule A SΓéé] (b : Fin n),
      (ΓêÇ s : SΓéü, e b ΓÇó s = s) ΓåÆ (ΓêÇ s : SΓéé, e b ΓÇó s = s) ΓåÆ Nonempty (SΓéü ΓëâΓéù[A] SΓéé) := by
    intro SΓéü SΓéé _ _ _ _ _ _ b hΓéü hΓéé
    let ╧âb : A ΓåÆ+* Matrix (Fin (d b)) (Fin (d b)) (D b) :=
      (Pi.evalRingHom _ b).comp ╧â
    have h╧âb_surj : Function.Surjective ╧âb :=
      (Function.surjective_eval b).comp h╧â_surj
    have hker_kill : ΓêÇ {S : Type*} [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        (ΓêÇ s : S, e b ΓÇó s = s) ΓåÆ ΓêÇ a : A, ╧âb a = 0 ΓåÆ ΓêÇ s : S, a ΓÇó s = 0 := by
      intro S _ _ _ hb_id a ha s
      have hmem : a * e b Γêê J := by
        apply hker_╧â
        ext b' i j
        simp [map_mul, he_╧â b]
        by_cases h : b' = b
        ┬╖ subst h
          simpa [╧âb, ╧Ç] using ha
        ┬╖ simp [╧Ç, h]
      have h0 := jacobson_smul_eq_zero hmem s
      rw [mul_smul, hb_id s] at h0
      exact h0
    haveI : NeZero (d b) := hd b
    haveI : Nonempty (Fin (d b)) := Γƒ¿Γƒ¿0, NeZero.pos (d b)Γƒ⌐Γƒ⌐
    haveI : DivisionRing (D b) := hD b
    haveI : IsSimpleRing (Matrix (Fin (d b)) (Fin (d b)) (D b)) := inferInstance
    haveI : IsArtinianRing (Matrix (Fin (d b)) (Fin (d b)) (D b)) := inferInstance
    exact nonempty_linearEquiv_of_surjective_ker_le ╧âb h╧âb_surj
      (@hker_kill SΓéü _ _ _ hΓéü) (@hker_kill SΓéé _ _ _ hΓéé)
  -- Assign block indices to every composition factor of `cM` and `cN`.
  haveI hsimpleM : ΓêÇ i : Fin cM.length, IsSimpleModule A (bnFactor cM i) :=
    isSimpleModule_bnFactor cM
  haveI hsimpleN : ΓêÇ j : Fin cN.length, IsSimpleModule A (bnFactor cN j) :=
    isSimpleModule_bnFactor cN
  let bM : Fin cM.length ΓåÆ Fin n := fun i =>
    Classical.choose (@hblock_exists (bnFactor (A := A) (M := M) cM i) _ _ (hsimpleM i))
  have hbM_id : ΓêÇ i : Fin cM.length, ΓêÇ s : bnFactor cM i, e (bM i) ΓÇó s = s := by
    intro i s
    exact (Classical.choose_spec (@hblock_exists (bnFactor (A := A) (M := M) cM i) _ _ (hsimpleM i))).1 s
  have hbM_zero : ΓêÇ i : Fin cM.length, ΓêÇ b : Fin n, b Γëá bM i ΓåÆ ΓêÇ s : bnFactor cM i, e b ΓÇó s = 0 := by
    intro i b hne s
    exact (Classical.choose_spec (@hblock_exists (bnFactor (A := A) (M := M) cM i) _ _ (hsimpleM i))).2 b hne s
  let bN : Fin cN.length ΓåÆ Fin n := fun j =>
    Classical.choose (@hblock_exists (bnFactor (A := A) (M := N) cN j) _ _ (hsimpleN j))
  have hbN_id : ΓêÇ j : Fin cN.length, ΓêÇ s : bnFactor cN j, e (bN j) ΓÇó s = s := by
    intro j s
    exact (Classical.choose_spec (@hblock_exists (bnFactor (A := A) (M := N) cN j) _ _ (hsimpleN j))).1 s
  have hbN_zero : ΓêÇ j : Fin cN.length, ΓêÇ b : Fin n, b Γëá bN j ΓåÆ ΓêÇ s : bnFactor cN j, e b ΓÇó s = 0 := by
    intro j b hne s
    exact (Classical.choose_spec (@hblock_exists (bnFactor (A := A) (M := N) cN j) _ _ (hsimpleN j))).2 b hne s
  refine Γƒ¿n, e, bM, bN, ?_, ?_, ?_, ?_, ?_Γƒ⌐
  ┬╖ intro i b
    exact Γƒ¿fun h => h Γû╕ hbM_id i, fun h => hbM_zero i b hΓƒ⌐
  ┬╖ intro j b
    exact Γƒ¿fun h => h Γû╕ hbN_id j, fun h => hbN_zero j b hΓƒ⌐
  ┬╖ intro iΓéü iΓéé heq
    exact @hsame (bnFactor cM iΓéü) (bnFactor cM iΓéé) _ _ (hsimpleM iΓéü) _ _ (hsimpleM iΓéé)
      (bM iΓéü) (hbM_id iΓéü) (heq Γû╕ hbM_id iΓéé)
  ┬╖ intro jΓéü jΓéé heq
    exact @hsame (bnFactor cN jΓéü) (bnFactor cN jΓéé) _ _ (hsimpleN jΓéü) _ _ (hsimpleN jΓéé)
      (bN jΓéü) (hbN_id jΓéü) (heq Γû╕ hbN_id jΓéé)
  ┬╖ intro i j heq
    exact @hsame (bnFactor cM i) (bnFactor cN j) _ _ (hsimpleM i) _ _ (hsimpleN j)
      (bM i) (hbM_id i) (heq Γû╕ hbN_id j)

end BrauerNesbitt
