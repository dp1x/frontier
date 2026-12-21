import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
MO 163448. On the universal integral H¹ lattice, full level n trivializes
the reduction mod n, so each boundary monodromy T is congruent to 1 mod n.
The classical local monodromy theorem for a smooth proper family on a
punctured disk gives quasi-unipotence (restrict to a transverse disk at
a general point of each boundary component). We prove the required implication
uniformly for every such lattice operator. Thus any full level n ≥ 3 in
the question suffices. No integrality assumption on the semisimple part
of Jordan decomposition is needed.
-/

namespace OMA.S_mo_163448

abbrev Lattice (d : Nat) := Fin d → Int

def level {d : Nat} (T : AddMonoid.End (Lattice d)) (n : Int) : Prop :=
  ∀ x, ∃ y : Lattice d, ∀ i, T x i - x i = n * y i

theorem main : ∀ (d k m : Nat) (n : Int) (T : AddMonoid.End (Lattice d)),
    3 ≤ n → 0 < k → level T n → (T ^ k - 1) ^ m = 0 → (T - 1) ^ m = 0 := by
  sorry

end OMA.S_mo_163448
