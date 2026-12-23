import Mathlib

/- Temporary parser probe, deleted before the final run. -/

namespace ParseTest

open LinearMap

variable {K : Type*} [Field K] [NeZero (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

def IH (B : LinearMap.BilinForm K V) : Prop :=
  ∀ W : Submodule K V, Module.finrank K W < Module.finrank K V →
    (B.restrict W).Nondegenerate → True

theorem v1 (B : LinearMap.BilinForm K V)
    (ih : ∀ W : Submodule K V, Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem v2 (B : LinearMap.BilinForm K V)
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem v3 (B : LinearMap.BilinForm K V)
    (ih : (W : Submodule K V) → Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem v4 (B : LinearMap.BilinForm K V)
    (ih : ∀ X : Submodule K V, Module.finrank K X < Module.finrank K V → True) : True :=
  trivial

theorem v5 (B : LinearMap.BilinForm K V) (ih : IH B) : True :=
  trivial

theorem v6 (B : LinearMap.BilinForm K V) : IH B → True :=
  fun _ => trivial

end ParseTest
