import Mathlib

/-- Cells of the order-`n` Aztec diamond: `2n(n+1)` lattice squares in `ℤ × ℤ`. -/
def aztecCells (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n - 1) ×ˢ Finset.Icc (-(n : ℤ)) (n - 1)).filter
    (fun p => |2 * p.1 + 1| + |2 * p.2 + 1| ≤ 2 * n)

/-- Grid adjacency (Manhattan distance 1). -/
def isGridAdj (u v : ℤ × ℤ) : Prop :=
  |u.1 - v.1| + |u.2 - v.2| = 1

/-- A domino tiling encoded canonically as a fixed-point-free adjacent involution
supported on `aztecCells n`. The `partner` function is extensional, so two tilings
with the same dominoes are equal, and `DominoTiling n` is finite via injection into
functions on the (finite) cell set. -/
structure DominoTiling (n : ℕ) where
  partner : ℤ × ℤ → ℤ × ℤ
  involutive : ∀ u, partner (partner u) = u
  fix_outside : ∀ u, u ∉ aztecCells n → partner u = u
  mem_inside : ∀ u ∈ aztecCells n, partner u ∈ aztecCells n
  adj_inside : ∀ u ∈ aztecCells n, isGridAdj u (partner u)

/-- **Aztec diamond theorem** (Elkies–Kuperberg–Larsen–Propp 1992): the number of
domino tilings of the order-`n` Aztec diamond is `2^(n(n+1)/2)`. Checks:
`n = 0`: empty diamond, 1 tiling `= 2^0`; `n = 1`: 4 cells, 2 tilings `= 2^1`;
`n = 2`: 12 cells, 8 tilings `= 2^3`; `n = 3`: 24 cells, 64 tilings `= 2^6`. -/
theorem aztec_diamond_count (n : ℕ) :
    Nat.card (DominoTiling n) = 2 ^ (n * (n + 1) / 2) := by
  sorry
