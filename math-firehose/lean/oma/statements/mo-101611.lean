import Mathlib

/-!
# A contractible space is path connected

Source: https://mathoverflow.net/questions/101611
Credit: @vince-gonzalez

The post asks whether complex algebraic varieties with normal crossings admit good covers, those
whose finite non-empty intersections are all contractible.

Formalized here is the property such intersections inherit: a contractible space is path connected.
This is what makes the nerve of a good cover compute the homotopy type, the reason the post wants
good covers in the first place.

NOT captured: algebraic varieties, normal crossings, the cover itself, and the existence question
the post is asking.
-/

namespace OMA.S_mo_101611

theorem main : ∀ (X : Type) [TopologicalSpace X] [ContractibleSpace X], PathConnectedSpace X := by
  sorry

end OMA.S_mo_101611
