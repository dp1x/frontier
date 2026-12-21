import Mathlib

/-!
# The Cantor space is compact and totally disconnected

Source: https://mathoverflow.net/questions/371102
Credit: @vince-gonzalez

The post asks how hard it is to decide, for Turing machines defining effective dynamical systems on
Cantor space, whether two such systems are homeomorphic.

Formalized here are the two properties of the ambient space that make it Cantor space: the space of
binary sequences is compact and totally disconnected. Every effective system in the post lives on
this space, and these are the properties that pin it down up to homeomorphism.

NOT captured: Turing machines, effectiveness, the dynamics, and the complexity of the homeomorphism
problem the post is asking about.
-/

namespace OMA.S_mo_371102

theorem main : CompactSpace (ℕ → Bool) ∧ TotallyDisconnectedSpace (ℕ → Bool) := by
  sorry

end OMA.S_mo_371102
