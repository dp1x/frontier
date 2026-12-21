import Mathlib

/-!
# Lagrange's theorem: the order of a subgroup divides the order of the group

Source: https://mathoverflow.net/questions/102353
Credit: @vince-gonzalez

The post asks for information about the finite subgroups, described there as lattices, of the Lie
groups $SU(N)$, especially as $N$ grows large.

Formalized here is the constraint every such subgroup obeys, stated for an arbitrary finite group:
the order of a subgroup divides the order of the group. It is the first restriction any
classification of finite subgroups has to respect.

NOT captured: $SU(N)$ itself, its Lie group structure, the large $N$ limit, and the classification
of discrete subgroups the post is asking after. The statement here is about finite ambient groups,
whereas $SU(N)$ is infinite.
-/

namespace OMA.S_mo_102353

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Nat.card H ∣ Nat.card G := by
  sorry

end OMA.S_mo_102353
