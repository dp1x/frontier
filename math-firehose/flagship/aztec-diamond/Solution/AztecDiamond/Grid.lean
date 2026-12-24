import Mathlib

open scoped BigOperators
open Finset

/-- Cells of the order-`n` Aztec diamond: `2n(n+1)` lattice squares in `ℤ × ℤ`. -/
def aztecCells (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n - 1) ×ˢ Finset.Icc (-(n : ℤ)) (n - 1)).filter
    (fun p => |2 * p.1 + 1| + |2 * p.2 + 1| ≤ 2 * n)

/-- Grid adjacency (Manhattan distance 1). -/
def isGridAdj (u v : ℤ × ℤ) : Prop :=
  |u.1 - v.1| + |u.2 - v.2| = 1

/-- A domino tiling encoded canonically as a fixed-point-free adjacent involution
supported on `aztecCells n`. -/
structure DominoTiling (n : ℕ) where
  partner : ℤ × ℤ → ℤ × ℤ
  involutive : ∀ u, partner (partner u) = u
  fix_outside : ∀ u, u ∉ aztecCells n → partner u = u
  mem_inside : ∀ u ∈ aztecCells n, partner u ∈ aztecCells n
  adj_inside : ∀ u ∈ aztecCells n, isGridAdj u (partner u)

namespace AztecDiamond

abbrev Cell := ℤ × ℤ

lemma mem_aztecCells_iff (n : ℕ) (p : Cell) :
    p ∈ aztecCells n ↔ |2 * p.1 + 1| + |2 * p.2 + 1| ≤ 2 * (n : ℤ) := by
  classical
  rw [aztecCells]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro h
    exact h.2
  · intro h
    have hx : |2 * p.1 + 1| ≤ 2 * (n : ℤ) := by
      have h0 : 0 ≤ |2 * p.2 + 1| := abs_nonneg _
      omega
    have hy : |2 * p.2 + 1| ≤ 2 * (n : ℤ) := by
      have h0 : 0 ≤ |2 * p.1 + 1| := abs_nonneg _
      omega
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    refine ⟨⟨?_, ?_⟩, h⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma notMem_aztecCells_zero (p : Cell) : p ∉ aztecCells 0 := by
  intro hp
  rw [mem_aztecCells_iff] at hp
  have hx : (1 : ℤ) ≤ |2 * p.1 + 1| := by
    have hpos : 0 < |2 * p.1 + 1| := abs_pos.mpr (by omega)
    omega
  have hy : (1 : ℤ) ≤ |2 * p.2 + 1| := by
    have hpos : 0 < |2 * p.2 + 1| := abs_pos.mpr (by omega)
    omega
  omega

lemma aztecCells_zero : aztecCells 0 = ∅ := by
  ext p
  simp [notMem_aztecCells_zero]

lemma isGridAdj_iff (u v : Cell) :
    isGridAdj u v ↔
      (u.1 = v.1 ∧ |u.2 - v.2| = 1) ∨ (u.2 = v.2 ∧ |u.1 - v.1| = 1) := by
  unfold isGridAdj
  have h1 : 0 ≤ |u.1 - v.1| := abs_nonneg _
  have h2 : 0 ≤ |u.2 - v.2| := abs_nonneg _
  constructor
  · intro h
    have hc : |u.1 - v.1| = 0 ∨ |u.2 - v.2| = 0 := by omega
    rcases hc with hx | hy
    · left
      have hx0 : u.1 - v.1 = 0 := abs_eq_zero.mp hx
      refine ⟨by omega, ?_⟩
      omega
    · right
      have hy0 : u.2 - v.2 = 0 := abs_eq_zero.mp hy
      refine ⟨by omega, ?_⟩
      omega
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · rw [hx, sub_self, abs_zero, zero_add]
      exact hy
    · rw [hy, sub_self, abs_zero, add_zero]
      exact hx

lemma abs_eq_one_cases {a : ℤ} (h : |a| = 1) : a = 1 ∨ a = -1 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · right
    rw [abs_of_neg ha] at h
    omega
  · simp at h
  · left
    rw [abs_of_pos ha] at h
    omega

structure Domino where
  i : ℤ
  j : ℤ
  horiz : Bool
  deriving DecidableEq

namespace Domino

/-- The two cells of a domino. -/
def cells (d : Domino) : Finset Cell :=
  if d.horiz then {(d.i, d.j), (d.i + 1, d.j)}
  else {(d.i, d.j), (d.i, d.j + 1)}

lemma cells_card (d : Domino) : d.cells.card = 2 := by
  cases h : d.horiz
  · have hc : d.cells = {(d.i, d.j), (d.i, d.j + 1)} := by simp [cells, h]
    rw [hc, Finset.card_pair]
    intro he
    have := congrArg Prod.snd he
    omega
  · have hc : d.cells = {(d.i, d.j), (d.i + 1, d.j)} := by simp [cells, h]
    rw [hc, Finset.card_pair]
    intro he
    have := congrArg Prod.fst he
    omega

/-- The other cell under the reflection determined by `d` (agrees with the mate on
cells of `d`, and is an involution everywhere). -/
def mateCell (d : Domino) (c : Cell) : Cell :=
  if d.horiz then (2 * d.i + 1 - c.1, c.2)
  else (c.1, 2 * d.j + 1 - c.2)

lemma mem_cells_iff (d : Domino) (c : Cell) :
    c ∈ d.cells ↔
      (d.horiz = true ∧ (c = (d.i, d.j) ∨ c = (d.i + 1, d.j))) ∨
      (d.horiz = false ∧ (c = (d.i, d.j) ∨ c = (d.i, d.j + 1))) := by
  rcases c with ⟨x, y⟩
  cases h : d.horiz <;> simp [cells, h]

lemma mateCell_horiz_true (d : Domino) (h : d.horiz = true) (x y : ℤ) :
    d.mateCell (x, y) = (2 * d.i + 1 - x, y) := by
  simp [mateCell, h]

lemma mateCell_horiz_false (d : Domino) (h : d.horiz = false) (x y : ℤ) :
    d.mateCell (x, y) = (x, 2 * d.j + 1 - y) := by
  simp [mateCell, h]

lemma mateCell_involutive (d : Domino) (c : Cell) :
    d.mateCell (d.mateCell c) = c := by
  rcases c with ⟨x, y⟩
  cases h : d.horiz
  · rw [mateCell_horiz_false d h, mateCell_horiz_false d h]
    ext <;> simp <;> omega
  · rw [mateCell_horiz_true d h, mateCell_horiz_true d h]
    ext <;> simp <;> omega

lemma mateCell_mem {d : Domino} {c : Cell} (hc : c ∈ d.cells) :
    d.mateCell c ∈ d.cells := by
  cases h : d.horiz
  · simp only [cells, h, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hc with hc | hc
    · right
      rw [hc, mateCell_horiz_false d h]
      ext <;> simp
    · left
      rw [hc, mateCell_horiz_false d h]
      ext <;> simp
  · simp only [cells, h, ↓reduceIte] at hc ⊢
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hc with hc | hc
    · right
      rw [hc, mateCell_horiz_true d h]
      ext <;> simp
    · left
      rw [hc, mateCell_horiz_true d h]
      ext <;> simp

lemma mateCell_adj {d : Domino} {c : Cell} (hc : c ∈ d.cells) :
    isGridAdj c (d.mateCell c) := by
  cases h : d.horiz
  · simp only [cells, h, Bool.false_eq_true, ↓reduceIte] at hc
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hc | hc
    · subst hc
      rw [isGridAdj_iff]
      left
      refine ⟨?_, ?_⟩
      · rw [mateCell_horiz_false d h]
        simp
      · rw [mateCell_horiz_false d h]
        have : d.j - (2 * d.j + 1 - d.j) = -1 := by omega
        rw [this]
        norm_num
    · subst hc
      rw [isGridAdj_iff]
      left
      refine ⟨?_, ?_⟩
      · rw [mateCell_horiz_false d h]
        simp
      · rw [mateCell_horiz_false d h]
        have : d.j + 1 - (2 * d.j + 1 - (d.j + 1)) = 1 := by omega
        rw [this]
        norm_num
  · simp only [cells, h, ↓reduceIte] at hc
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hc | hc
    · subst hc
      rw [isGridAdj_iff]
      right
      refine ⟨?_, ?_⟩
      · rw [mateCell_horiz_true d h]
        simp
      · rw [mateCell_horiz_true d h]
        have : d.i - (2 * d.i + 1 - d.i) = -1 := by omega
        rw [this]
        norm_num
    · subst hc
      rw [isGridAdj_iff]
      right
      refine ⟨?_, ?_⟩
      · rw [mateCell_horiz_true d h]
        simp
      · rw [mateCell_horiz_true d h]
        have : d.i + 1 - (2 * d.i + 1 - (d.i + 1)) = 1 := by omega
        rw [this]
        norm_num

lemma mateCell_ne {d : Domino} {c : Cell} (hc : c ∈ d.cells) :
    d.mateCell c ≠ c := by
  intro he
  have h := mateCell_adj hc
  rw [← he] at h
  unfold isGridAdj at h
  rw [sub_self, sub_self] at h
  norm_num at h

end Domino

/-- White/black parity used by domino shuffling. -/
def isWhite (n : ℕ) (p : Cell) : Prop :=
  Odd (p.1 + p.2 + (n : ℤ))

instance (n : ℕ) (p : Cell) : Decidable (isWhite n p) := by
  unfold isWhite
  infer_instance

/-- Slide a domino one step according to its orientation and checkerboard parity. -/
def slideDomino (n : ℕ) (d : Domino) : Domino :=
  if d.horiz then
    if isWhite n (d.i, d.j) then ⟨d.i, d.j + 1, true⟩ else ⟨d.i, d.j - 1, true⟩
  else
    if isWhite n (d.i, d.j) then ⟨d.i + 1, d.j, false⟩ else ⟨d.i - 1, d.j, false⟩

lemma isWhite_x_add_one (n : ℕ) (x y : ℤ) :
    isWhite n (x + 1, y) ↔ ¬ isWhite n (x, y) := by
  unfold isWhite
  have hEq : x + 1 + y + (n : ℤ) = (x + y + (n : ℤ)) + 1 := by omega
  rw [hEq, Int.odd_add]
  have hEven1 : ¬ Even (1 : ℤ) := by rintro ⟨k, hk⟩; omega
  constructor
  · intro h hz; exact hEven1 (h.mp hz)
  · intro hz
    exact ⟨fun hz' => (hz hz').elim, fun hE => (hEven1 hE).elim⟩

lemma isWhite_x_sub_one (n : ℕ) (x y : ℤ) :
    isWhite n (x - 1, y) ↔ ¬ isWhite n (x, y) := by
  unfold isWhite
  have hEq : x - 1 + y + (n : ℤ) = (x + y + (n : ℤ)) - 1 := by omega
  rw [hEq, Int.odd_sub]
  have hEven1 : ¬ Even (1 : ℤ) := by rintro ⟨k, hk⟩; omega
  constructor
  · intro h hz; exact hEven1 (h.mp hz)
  · intro hz
    exact ⟨fun hz' => (hz hz').elim, fun hE => (hEven1 hE).elim⟩

lemma isWhite_y_add_one (n : ℕ) (x y : ℤ) :
    isWhite n (x, y + 1) ↔ ¬ isWhite n (x, y) := by
  unfold isWhite
  have hEq : x + (y + 1) + (n : ℤ) = (x + y + (n : ℤ)) + 1 := by omega
  rw [hEq, Int.odd_add]
  have hEven1 : ¬ Even (1 : ℤ) := by rintro ⟨k, hk⟩; omega
  constructor
  · intro h hz; exact hEven1 (h.mp hz)
  · intro hz
    exact ⟨fun hz' => (hz hz').elim, fun hE => (hEven1 hE).elim⟩

lemma isWhite_y_sub_one (n : ℕ) (x y : ℤ) :
    isWhite n (x, y - 1) ↔ ¬ isWhite n (x, y) := by
  unfold isWhite
  have hEq : x + (y - 1) + (n : ℤ) = (x + y + (n : ℤ)) - 1 := by omega
  rw [hEq, Int.odd_sub]
  have hEven1 : ¬ Even (1 : ℤ) := by rintro ⟨k, hk⟩; omega
  constructor
  · intro h hz; exact hEven1 (h.mp hz)
  · intro hz
    exact ⟨fun hz' => (hz hz').elim, fun hE => (hEven1 hE).elim⟩

lemma slideDomino_involutive (n : ℕ) (d : Domino) :
    slideDomino n (slideDomino n d) = d := by
  cases d with
  | mk i j h =>
    cases h
    · simp only [slideDomino, Bool.false_eq_true, ↓reduceIte]
      by_cases hw : isWhite n (i, j)
      · have hw1 : ¬ isWhite n (i + 1, j) := by
          intro h; exact (isWhite_x_add_one n i j).mp h hw
        simp [hw, hw1]
      · have hw1 : isWhite n (i - 1, j) := by
          exact (isWhite_x_sub_one n i j).mpr hw
        simp [hw, hw1]
    · simp only [slideDomino, ↓reduceIte]
      by_cases hw : isWhite n (i, j)
      · have hw1 : ¬ isWhite n (i, j + 1) := by
          intro h; exact (isWhite_y_add_one n i j).mp h hw
        simp [hw, hw1]
      · have hw1 : isWhite n (i, j - 1) := by
          exact (isWhite_y_sub_one n i j).mpr hw
        simp [hw, hw1]

end AztecDiamond
