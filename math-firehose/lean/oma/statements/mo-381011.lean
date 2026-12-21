import Mathlib

/-!
# Composition of continuous maps is continuous

Source: https://mathoverflow.net/questions/381011
Credit: @vince-gonzalez

The post asks whether the space of continuous maps between smooth manifolds, with the compact-open
topology, is a manifold modelled on a suitable space of sections.

Formalized here is the structure that makes mapping spaces compose: the composite of two continuous
maps is continuous, so composition is defined on these spaces at all. It is the property that gives
the category of topological spaces, inside which the post's mapping space lives.

NOT captured: smoothness, compactness of the source, the compact-open topology, charts on the
mapping space, and whether it is a manifold, which is the post's question.
-/

namespace OMA.S_mo_381011

theorem main : ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)), Continuous (g ∘ f) := by
  sorry

end OMA.S_mo_381011
