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

universe u2

def WittStmt2 {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) : Prop :=
  ∀ (U : Submodule K V) (F : V →ₗ[K] V),
    (∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y') →
    (∀ y ∈ U, F y = 0 → y = 0) →
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y

theorem v7 {V : Type u2} [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V}
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V →
      (B.restrict W).Nondegenerate → WittStmt2 (B.restrict W)) : True :=
  trivial

theorem v8 {V : Type u2} [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V}
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V →
      (B.restrict W).Nondegenerate → True) : True :=
  trivial

theorem v9 {V : Type u2} [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V}
    (ih : ∀ (W : Submodule K V), WittStmt2 (B.restrict W)) : True :=
  trivial

namespace Witt

theorem v10 {V : Type u2} [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V}
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem v11 {V : Type u2} [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V}
    (ih : ∀ (X : Submodule K V), Module.finrank K X < Module.finrank K V → True) : True :=
  trivial

end Witt

end ParseTest

namespace Witt

theorem w1 {V : Type u2} [AddCommGroup V] [Module K V]
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem w2 {V : Type u2} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem w3 {V : Type u2} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem w4 {V : Type u2} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hS : B.IsSymm)
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

theorem w5 {V : Type u2} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (ih : ∀ (W : Submodule K V), Module.finrank K W < Module.finrank K V → True) : True :=
  trivial

end Witt
