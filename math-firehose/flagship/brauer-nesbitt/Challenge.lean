import Mathlib

/-- The `i`-th composition factor of a composition series of `A`-submodules of `M`,
as an `A`-module: the successive quotient `s(i+1) / s(i)`. -/
@[reducible] def bnFactor {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (s : CompositionSeries (Submodule A M)) (i : Fin s.length) :=
  (s.toFun i.succ : Submodule A M) ⧸ (s.toFun i.castSucc).comap (s.toFun i.succ).subtype

/-- **Brauer–Nesbitt theorem** (charpoly form, universe-clean). Let `k` be any field,
`A` a finite-dimensional `k`-algebra, and `M, N` finite-dimensional `A`-modules
(compatible `k`-structures via `IsScalarTower`). If every `a ∈ A` has the same
characteristic polynomial acting on `M` and on `N`, then `M` and `N` have the same
composition factors with the same multiplicities: there are composition series of
`M` and `N` of equal length whose factors are pairwise `A`-isomorphic after a
permutation. Valid in every characteristic, with no algebraic-closedness assumption.
Edge cases: `M = N = 0` gives length `0`; the hypothesis is vacuous exactly when the
conclusion can fail (e.g. `char p`, `M = S^⊕p`, `N = 0` differs already at `a = 1`). -/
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
