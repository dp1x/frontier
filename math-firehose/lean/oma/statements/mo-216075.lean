import Mathlib

/-!
# Adjunctions of uniformly locally connected spaces

[MathOverflow question 216075](https://mathoverflow.net/questions/216075) asks for
the gluing result stated in Warner's book. The adjunction carries the quotient
topology, and the closed cofibration is expressed by the cylinder retraction
criterion for the homotopy extension property.
-/

namespace OMA.S_mo_216075

def PerfectlyNormal (X : Type*) [TopologicalSpace X] : Prop :=
  NormalSpace X ∧ ∀ s : Set X, IsClosed s → IsGδ s

def UniformlyLocallyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ U : Set (X × X), IsOpen U ∧ (∀ x : X, (x, x) ∈ U) ∧
    ∃ H : C(U × unitInterval, X),
      (∀ p : U, H (p, 0) = p.val.1 ∧ H (p, 1) = p.val.2) ∧
      ∀ p : U, p.val.1 = p.val.2 → ∀ t : unitInterval, H (p, t) = p.val.1

def IsClosedCofibration {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (i : A → X) : Prop :=
  Topology.IsClosedEmbedding i ∧
    let B : Set (X × unitInterval) := {p | p.2 = 0 ∨ p.1 ∈ Set.range i}
    ∃ r : C(X × unitInterval, B), ∀ p : B, (r p.val).val = p.val

abbrev AdjunctionSpace {A X Y : Type*} (i : A → X) (f : A → Y) :=
  Quot (fun p q : X ⊕ Y => ∃ a : A, p = Sum.inl (i a) ∧ q = Sum.inr (f a))

/-- Gluing along a closed cofibration preserves uniform local connectedness
under the perfect normality hypotheses on the spaces and their squares. -/
theorem main : ∀ (A X Y : Type*) [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (i : A → X) (f : A → Y),
    IsClosedCofibration i → Continuous f →
    PerfectlyNormal X → PerfectlyNormal Y →
    PerfectlyNormal (X × X) → PerfectlyNormal (Y × Y) →
    UniformlyLocallyConnected X → UniformlyLocallyConnected Y →
    PerfectlyNormal (AdjunctionSpace i f × AdjunctionSpace i f) →
    UniformlyLocallyConnected (AdjunctionSpace i f) := by
  sorry

end OMA.S_mo_216075
