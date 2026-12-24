import Mathlib
import Solution.BrauerNesbitt.Filtration
import Solution.BrauerNesbitt.Semisimple

open Polynomial

/-- **Brauer–Nesbitt theorem** (charpoly form, universe-clean). See `Challenge.lean`. -/
theorem brauer_nesbitt_charpoly
    {k : Type*} [Field k]
    {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {M N : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
      [FiniteDimensional k M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
      [FiniteDimensional k N]
    (hChar : ∀ a : A,
      (Algebra.lsmul k k M a).charpoly = (Algebra.lsmul k k N a).charpoly) :
    ∃ (cM : CompositionSeries (Submodule A M)) (cN : CompositionSeries (Submodule A N))
      (hLen : cM.length = cN.length) (σ : Equiv.Perm (Fin cM.length)),
      ∀ i : Fin cM.length,
        Nonempty (bnFactor cM i ≃ₗ[A] bnFactor cN (hLen ▸ σ i)) := by
  classical
  obtain ⟨cM, hcM0, hcM1⟩ := BrauerNesbitt.exists_compositionSeries (k := k) (A := A) (M := M)
  obtain ⟨cN, hcN0, hcN1⟩ := BrauerNesbitt.exists_compositionSeries (k := k) (A := A) (M := N)
  obtain ⟨n, e, bM, bN, hbM, hbN, hsameM, hsameN, hsameMN⟩ :=
    BrauerNesbitt.exists_block_idempotents_for_series (k := k) cM cN
  haveI hsimpleM : ∀ i : Fin cM.length, IsSimpleModule A (bnFactor cM i) :=
    BrauerNesbitt.isSimpleModule_bnFactor cM
  haveI hsimpleN : ∀ j : Fin cN.length, IsSimpleModule A (bnFactor cN j) :=
    BrauerNesbitt.isSimpleModule_bnFactor cN
  have hrm_id : ∀ r : ℕ, Polynomial.rootMultiplicity (1 : k) ((X - 1 : Polynomial k) ^ r) = r := by
    intro r
    rw [← Polynomial.C_1, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hrm_zero : ∀ r : ℕ, Polynomial.rootMultiplicity (1 : k) ((X : Polynomial k) ^ r) = 0 := by
    intro r
    apply Polynomial.rootMultiplicity_eq_zero
    simp [Polynomial.eval_pow]
  -- Compute `rootMultiplicity 1` of `charpoly (e b)` on any module with block assignment.
  have hrm_series : ∀ {P : Type*} [AddCommGroup P] [Module A P] [Module k P]
      [IsScalarTower k A P] [FiniteDimensional k P]
      (cP : CompositionSeries (Submodule A P)) (hcP0 : cP.head = ⊥) (hcP1 : cP.last = ⊤)
      (bP : Fin cP.length → Fin n)
      (hbP : ∀ i b, (b = bP i → ∀ s : bnFactor cP i, e b • s = s) ∧
                    (b ≠ bP i → ∀ s : bnFactor cP i, e b • s = 0))
      (b : Fin n),
      Polynomial.rootMultiplicity (1 : k) (Algebra.lsmul k k P (e b)).charpoly
        = ∑ i : Fin cP.length, if bP i = b then Module.finrank k (bnFactor cP i) else 0 := by
    intro P _ _ _ _ _ cP hcP0 hcP1 bP hbP b
    rw [BrauerNesbitt.charpoly_eq_prod (e b) cP hcP0 hcP1]
    have hprod_ne : (∏ i : Fin cP.length, (Algebra.lsmul k k (bnFactor cP i) (e b)).charpoly) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (LinearMap.charpoly_monic _).ne_zero
    rw [Polynomial.rootMultiplicity_prod (by exact hprod_ne)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : bP i = b
    · rw [if_pos h, BrauerNesbitt.charpoly_lsmul_eq_id ((hbP i b).1 h.symm), hrm_id]
    · rw [if_neg h, BrauerNesbitt.charpoly_lsmul_eq_zero ((hbP i b).2 (Ne.symm h)), hrm_zero]
  -- Every block `b` has equal multiplicity in `cM` and `cN`.
  have hcard : ∀ b : Fin n,
      Fintype.card {i : Fin cM.length // bM i = b} =
      Fintype.card {j : Fin cN.length // bN j = b} := by
    intro b
    have heq : (∑ i : Fin cM.length, if bM i = b then Module.finrank k (bnFactor cM i) else 0)
        = (∑ j : Fin cN.length, if bN j = b then Module.finrank k (bnFactor cN j) else 0) := by
      rw [← hrm_series cM hcM0 hcM1 bM hbM b, ← hrm_series cN hcN0 hcN1 bN hbN b, hChar (e b)]
    by_cases hM : ∃ i : Fin cM.length, bM i = b
    · obtain ⟨i₀, hi₀⟩ := hM
      let d₀ : ℕ := Module.finrank k (bnFactor cM i₀)
      have hd₀ : 0 < d₀ := by
        haveI : Nontrivial (bnFactor cM i₀) := IsSimpleModule.nontrivial A (bnFactor cM i₀)
        exact Module.finrank_pos
      have hsumM : (∑ i : Fin cM.length, if bM i = b then Module.finrank k (bnFactor cM i) else 0)
          = Fintype.card {i : Fin cM.length // bM i = b} * d₀ := by
        have : ∀ i : Fin cM.length,
            (if bM i = b then Module.finrank k (bnFactor cM i) else 0)
              = (if bM i = b then d₀ else 0) := by
          intro i
          by_cases h : bM i = b
          · rw [if_pos h, if_pos h]
            obtain ⟨eqv⟩ := hsameM i i₀ (h.trans hi₀.symm)
            exact (eqv.restrictScalars k).finrank_eq
          · rw [if_neg h, if_neg h]
        simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul]
        congr 1
        exact (Fintype.card_subtype _).symm
      have hsumN : (∑ j : Fin cN.length, if bN j = b then Module.finrank k (bnFactor cN j) else 0)
          = Fintype.card {j : Fin cN.length // bN j = b} * d₀ := by
        have : ∀ j : Fin cN.length,
            (if bN j = b then Module.finrank k (bnFactor cN j) else 0)
              = (if bN j = b then d₀ else 0) := by
          intro j
          by_cases h : bN j = b
          · rw [if_pos h, if_pos h]
            obtain ⟨eqv⟩ := hsameMN i₀ j (hi₀.trans h.symm)
            exact (eqv.restrictScalars k).finrank_eq.symm
          · rw [if_neg h, if_neg h]
        simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul]
        congr 1
        exact (Fintype.card_subtype _).symm
      rw [hsumM, hsumN] at heq
      exact Nat.eq_of_mul_eq_mul_right hd₀ heq
    · have hN : ¬ ∃ j : Fin cN.length, bN j = b := by
        rintro ⟨j₀, hj₀⟩
        have hM0 : (∑ i : Fin cM.length, if bM i = b then Module.finrank k (bnFactor cM i) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [if_neg (fun h => hM ⟨i, h⟩)]
        rw [hM0] at heq
        have hpos : 0 < Module.finrank k (bnFactor cN j₀) := by
          haveI : Nontrivial (bnFactor cN j₀) := IsSimpleModule.nontrivial A (bnFactor cN j₀)
          exact Module.finrank_pos
        have hle : Module.finrank k (bnFactor cN j₀)
            ≤ ∑ j : Fin cN.length, if bN j = b then Module.finrank k (bnFactor cN j) else 0 := by
          have := Finset.single_le_sum (s := Finset.univ)
            (f := fun j : Fin cN.length => if bN j = b then Module.finrank k (bnFactor cN j) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
          rwa [if_pos hj₀] at this
        omega
      have hc1 : Fintype.card {i : Fin cM.length // bM i = b} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun x => hM ⟨x.1, x.2⟩⟩
      have hc2 : Fintype.card {j : Fin cN.length // bN j = b} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun x => hN ⟨x.1, x.2⟩⟩
      rw [hc1, hc2]
  -- Glue the fiberwise bijections into a permutation of composition factors.
  let eIdx : Fin cM.length ≃ Fin cN.length :=
    (Equiv.sigmaFiberEquiv bM).symm.trans
      ((Equiv.sigmaCongrRight fun b => Fintype.equivOfCardEq (hcard b)).trans
        (Equiv.sigmaFiberEquiv bN))
  have hblock : ∀ i : Fin cM.length, bN (eIdx i) = bM i := by
    intro i
    exact (Fintype.equivOfCardEq (hcard (bM i)) ⟨i, rfl⟩).2
  have hLen : cM.length = cN.length := by
    simpa using Fintype.card_congr eIdx
  let σ : Equiv.Perm (Fin cM.length) := eIdx.trans (finCongr hLen.symm)
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : Fin b),
      (h ▸ (finCongr h.symm x) : Fin b) = x := by
    intro a b h x
    subst h
    rfl
  refine ⟨cM, cN, hLen, σ, fun i => ?_⟩
  have hidx : (hLen ▸ σ i : Fin cN.length) = eIdx i := hcast hLen (eIdx i)
  rw [hidx]
  exact hsameMN i (eIdx i) (hblock i).symm
