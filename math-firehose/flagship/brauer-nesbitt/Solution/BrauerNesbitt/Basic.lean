import Mathlib

/-- The `i`-th composition factor of a composition series of `A`-submodules of `M`.
    This is definitionally identical to the challenge's `bnFactor`. -/
@[reducible] def bnFactor {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (s : CompositionSeries (Submodule A M)) (i : Fin s.length) :=
  (s.toFun i.succ : Submodule A M) ⧸ (s.toFun i.castSucc).comap (s.toFun i.succ).subtype


namespace BrauerNesbitt

section Instances

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

instance finite_submodule_over_k [FiniteDimensional k M] (U : Submodule A M) :
    Module.Finite k U :=
  Module.Finite.equiv
    { toFun := fun x : U.restrictScalars k => ⟨x.1, x.2⟩
      invFun := fun x : U => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

instance finite_quotient_over_k [FiniteDimensional k M] (U : Submodule A M) :
    Module.Finite k (M ⧸ U) :=
  Module.Finite.of_surjective (U.mkQ.restrictScalars k) (Submodule.mkQ_surjective U)

end Instances

end BrauerNesbitt
