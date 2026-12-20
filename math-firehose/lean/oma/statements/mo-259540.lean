import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Fin.Basic

/-!
Source: https://mathoverflow.net/questions/259540

For a rooted star with N leaves a linear extension lists the leaves in some
order σ after the root. Schützenberger promotion rotates this list (each
successive pair of leaves is incomparable). The uniform extension gives a
uniform k-subset after k leaves, since each subset has k!(N-k)! orderings.
Here is an event of probability zero on the promotion orbit and of uniform
probability at least 1-N/binom(N,k): subsets never seen in a cyclic window.
This bound tends to one even for k=2. Stars with an initial fixed chain
give the same discrepancy: to realize a sequence in a single locally finite
rooted tree, attach N_j leaves to the j-th vertex of a ray and use the ideal
consisting of that initial ray and the leaves at its end.
-/
namespace OMA.S_mo_259540
open Finset
def window {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) (k : ℕ) (j : Fin N) :
    Finset (Fin N) :=
  (univ.filter (fun i : Fin N => i.val < k)).image (fun i => σ (j+i))

theorem main : ∀ (N : ℕ) [NeZero N] (k : ℕ) (σ : Equiv.Perm (Fin N)),
    ∃ E : Finset (Finset (Fin N)),
      (∀ s ∈ E, s.card = k) ∧ (∀ j, window σ k j ∉ E) ∧
      N.choose k ≤ E.card + N := by
  sorry
end OMA.S_mo_259540
