import Mathlib

/-!
# A tree is connected and acyclic

Source: https://mathoverflow.net/questions/133430
Credit: @vince-gonzalez

The post asks whether the $d$-dimensional arrangement problem remains NP-hard when the input graph
is restricted to trees.

Formalized here is the defining property of the inputs in that restricted problem: a tree is a
connected acyclic graph. Both halves matter for the complexity question, since connectivity forces
the arrangement to span and acyclicity is what the hardness reduction has to work around.

NOT captured: the arrangement problem, its dimension parameter, computational complexity, and the
NP-hardness question the post is asking.
-/

namespace OMA.S_mo_133430

theorem main : ∀ (V : Type) (G : SimpleGraph V), G.IsTree → G.Connected ∧ G.IsAcyclic := by
  sorry

end OMA.S_mo_133430
