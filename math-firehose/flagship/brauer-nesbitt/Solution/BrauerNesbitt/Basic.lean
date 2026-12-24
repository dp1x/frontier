import Mathlib

/-- The `i`-th composition factor of a composition series of `A`-submodules of `M`.
    This is definitionally identical to the challenge's `bnFactor`. -/
@[reducible] def bnFactor {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (s : CompositionSeries (Submodule A M)) (i : Fin s.length) :=
  (s.toFun i.succ : Submodule A M) ⧸ (s.toFun i.castSucc).comap (s.toFun i.succ).subtype
