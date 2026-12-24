import Mathlib

/-- Cells of the order-`n` Aztec diamond. (Identical copy of `Challenge.lean`.) -/
def aztecCells (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n - 1) ×ˢ Finset.Icc (-(n : ℤ)) (n - 1)).filter
    (fun p => |2 * p.1 + 1| + |2 * p.2 + 1| ≤ 2 * n)

/-- Grid adjacency (Manhattan distance 1). -/
def isGridAdj (u v : ℤ × ℤ) : Prop :=
  |u.1 - v.1| + |u.2 - v.2| = 1

/-- A domino tiling as a fixed-point-free adjacent involution on `aztecCells n`.
(Identical copy of `Challenge.lean`.) -/
structure DominoTiling (n : ℕ) where
  partner : ℤ × ℤ → ℤ × ℤ
  involutive : ∀ u, partner (partner u) = u
  fix_outside : ∀ u, u ∉ aztecCells n → partner u = u
  mem_inside : ∀ u ∈ aztecCells n, partner u ∈ aztecCells n
  adj_inside : ∀ u ∈ aztecCells n, isGridAdj u (partner u)

/-- **Aztec diamond theorem**. See `Challenge.lean` and `PROOF_PLAN.md`
(domino shuffling; conventions verified by brute force for `n ≤ 3`). -/
theorem aztec_diamond_count (n : ℕ) :
    Nat.card (DominoTiling n) = 2 ^ (n * (n + 1) / 2) := by
  sorry
