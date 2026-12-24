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
  -- Every block `b` has equal multiplicity in `cM` and `cN`.
  have hcard : ∀ b : Fin n,
      Fintype.card {i : Fin cM.length // bM i = b} =
      Fintype.card {j : Fin cN.length // bN j = b} := by
    intro b
    sorry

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
