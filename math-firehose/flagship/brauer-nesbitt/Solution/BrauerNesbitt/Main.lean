import Mathlib

/-- The `i`-th composition factor of a composition series of `A`-submodules of `M`,
as an `A`-module: the successive quotient `s(i+1) / s(i)`.
(Identical copy of the definition in `Challenge.lean`.) -/
@[reducible] def bnFactor {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (s : CompositionSeries (Submodule A M)) (i : Fin s.length) :=
  (s.toFun i.succ : Submodule A M) ⧸ (s.toFun i.castSucc).comap (s.toFun i.succ).subtype

/-- **Brauer–Nesbitt theorem** (charpoly form). See `Challenge.lean`.

Proof route (in progress, see `PROOF_PLAN.md`): charpoly multiplicativity along a
composition series → characteristic-free idempotent lifting modulo the nilpotent
Jacobson radical → Artin–Wedderburn blocks of `A ⧸ J(A)` → block multiplicities
read off from `rootMultiplicity 1` of `charpoly (e_b)` → permutation matching of
factors. -/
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
  sorry
