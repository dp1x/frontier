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
  unfold aztecCells
  rw [Finset.mem_filter, Finset.mem_product]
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
    refine ⟨?_, h⟩
    constructor
    · rw [Finset.mem_Icc]
      omega
    · rw [Finset.mem_Icc]
      omega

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
      ext <;> omega
    · left
      rw [hc, mateCell_horiz_false d h]
      ext <;> omega
  · simp only [cells, h, ↓reduceIte] at hc ⊢
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hc with hc | hc
    · right
      rw [hc, mateCell_horiz_true d h]
      ext <;> omega
    · left
      rw [hc, mateCell_horiz_true d h]
      ext <;> omega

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
      · simp [mateCell_horiz_false d h]
      · rw [mateCell_horiz_false d h]
        have : d.j - (2 * d.j + 1 - d.j) = -1 := by omega
        rw [this]
        norm_num
    · subst hc
      rw [isGridAdj_iff]
      left
      refine ⟨?_, ?_⟩
      · simp [mateCell_horiz_false d h]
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
      · simp [mateCell_horiz_true d h]
      · rw [mateCell_horiz_true d h]
        have : d.i - (2 * d.i + 1 - d.i) = -1 := by omega
        rw [this]
        norm_num
    · subst hc
      rw [isGridAdj_iff]
      right
      refine ⟨?_, ?_⟩
      · simp [mateCell_horiz_true d h]
      · rw [mateCell_horiz_true d h]
        have : d.i + 1 - (2 * d.i + 1 - (d.i + 1)) = 1 := by omega
        rw [this]
        norm_num

lemma mateCell_ne {d : Domino} {c : Cell} (hc : c ∈ d.cells) :
    d.mateCell c ≠ c := by
  intro he
  have h := mateCell_adj hc
  rw [he] at h
  unfold isGridAdj at h
  rw [sub_self, sub_self] at h
  norm_num at h

end Domino

/-- Canonical domino determined by two adjacent cells. -/
def dominoOfAdj (u v : Cell) : Domino :=
  if u.1 = v.1 then ⟨u.1, min u.2 v.2, false⟩
  else ⟨min u.1 v.1, u.2, true⟩

@[simp] lemma cells_mk_true (i j : ℤ) :
    (⟨i, j, true⟩ : Domino).cells = {(i, j), (i + 1, j)} := rfl

@[simp] lemma cells_mk_false (i j : ℤ) :
    (⟨i, j, false⟩ : Domino).cells = {(i, j), (i, j + 1)} := rfl

lemma dominoOfAdj_symm {u v : Cell} (h : isGridAdj u v) :
    dominoOfAdj u v = dominoOfAdj v u := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  rcases (isGridAdj_iff (ux, uy) (vx, vy)).mp h with hx | hy
  · rcases hx with ⟨hx, _⟩
    subst hx
    simp [dominoOfAdj, min_comm]
  · rcases hy with ⟨hy, hdx⟩
    subst hy
    have hne : ux ≠ vx := by
      intro he
      subst he
      rw [sub_self, abs_zero] at hdx
      norm_num at hdx
    have hne' : vx ≠ ux := Ne.symm hne
    simp [dominoOfAdj, hne, hne', min_comm]

lemma cells_dominoOfAdj {u v : Cell} (h : isGridAdj u v) :
    (dominoOfAdj u v).cells = {u, v} := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  rcases (isGridAdj_iff (ux, uy) (vx, vy)).mp h with hx | hy
  · rcases hx with ⟨hx, hdy⟩
    subst hx
    rcases abs_eq_one_cases hdy with hd | hd
    · have hvy : vy = uy - 1 := by omega
      have hmin : min uy vy = vy := by omega
      have hdom : dominoOfAdj (ux, uy) (ux, vy) = ⟨ux, vy, false⟩ := by
        simp [dominoOfAdj, hmin]
      rw [hdom, cells_mk_false]
      have hvy' : vy + 1 = uy := by omega
      rw [hvy']
      exact Finset.pair_comm _ _
    · have hvy : vy = uy + 1 := by omega
      have hmin : min uy vy = uy := by omega
      have hdom : dominoOfAdj (ux, uy) (ux, vy) = ⟨ux, uy, false⟩ := by
        simp [dominoOfAdj, hmin]
      rw [hdom, cells_mk_false, hvy]
  · rcases hy with ⟨hy, hdx⟩
    subst hy
    rcases abs_eq_one_cases hdx with hd | hd
    · have hvx : vx = ux - 1 := by omega
      have hne : ux ≠ vx := by omega
      have hmin : min ux vx = vx := by omega
      have hdom : dominoOfAdj (ux, uy) (vx, uy) = ⟨vx, uy, true⟩ := by
        simp [dominoOfAdj, hne, hmin]
      rw [hdom, cells_mk_true]
      have hvx' : vx + 1 = ux := by omega
      rw [hvx']
      exact Finset.pair_comm _ _
    · have hvx : vx = ux + 1 := by omega
      have hne : ux ≠ vx := by omega
      have hmin : min ux vx = ux := by omega
      have hdom : dominoOfAdj (ux, uy) (vx, uy) = ⟨ux, uy, true⟩ := by
        simp [dominoOfAdj, hne, hmin]
      rw [hdom, cells_mk_true, hvx]

lemma mateCell_dominoOfAdj {u v : Cell} (h : isGridAdj u v) :
    (dominoOfAdj u v).mateCell u = v := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  rcases (isGridAdj_iff (ux, uy) (vx, vy)).mp h with hx | hy
  · rcases hx with ⟨hx, hdy⟩
    subst hx
    rcases abs_eq_one_cases hdy with hd | hd
    · have hvy : vy = uy - 1 := by omega
      have hmin : min uy vy = vy := by omega
      have hdom : dominoOfAdj (ux, uy) (ux, vy) = ⟨ux, vy, false⟩ := by
        simp [dominoOfAdj, hmin]
      rw [hdom]
      ext <;> simp [Domino.mateCell] <;> omega
    · have hvy : vy = uy + 1 := by omega
      have hmin : min uy vy = uy := by omega
      have hdom : dominoOfAdj (ux, uy) (ux, vy) = ⟨ux, uy, false⟩ := by
        simp [dominoOfAdj, hmin]
      rw [hdom]
      ext <;> simp [Domino.mateCell] <;> omega
  · rcases hy with ⟨hy, hdx⟩
    subst hy
    rcases abs_eq_one_cases hdx with hd | hd
    · have hvx : vx = ux - 1 := by omega
      have hne : ux ≠ vx := by omega
      have hmin : min ux vx = vx := by omega
      have hdom : dominoOfAdj (ux, uy) (vx, uy) = ⟨vx, uy, true⟩ := by
        simp [dominoOfAdj, hne, hmin]
      rw [hdom]
      ext <;> simp [Domino.mateCell] <;> omega
    · have hvx : vx = ux + 1 := by omega
      have hne : ux ≠ vx := by omega
      have hmin : min ux vx = ux := by omega
      have hdom : dominoOfAdj (ux, uy) (vx, uy) = ⟨ux, uy, true⟩ := by
        simp [dominoOfAdj, hne, hmin]
      rw [hdom]
      ext <;> simp [Domino.mateCell] <;> omega

lemma dominoOfAdj_eq_self {d : Domino} {c : Cell} (hc : c ∈ d.cells) :
    dominoOfAdj c (d.mateCell c) = d := by
  cases d with
  | mk di dj hh =>
    cases hh
    · simp only [Domino.cells, Bool.false_eq_true, ↓reduceIte] at hc
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · have hm : (⟨di, dj, false⟩ : Domino).mateCell (di, dj) = (di, dj + 1) := by
          rw [Domino.mateCell_horiz_false (⟨di, dj, false⟩ : Domino) rfl di dj]
          ext <;> simp <;> omega
        rw [hm]
        have hmin : min dj (dj + 1) = dj := by omega
        simp [dominoOfAdj, hmin]
      · have hm : (⟨di, dj, false⟩ : Domino).mateCell (di, dj + 1) = (di, dj) := by
          rw [Domino.mateCell_horiz_false (⟨di, dj, false⟩ : Domino) rfl di (dj + 1)]
          ext <;> simp <;> omega
        rw [hm]
        have hmin : min (dj + 1) dj = dj := by omega
        simp [dominoOfAdj, hmin]
    · simp only [Domino.cells, ↓reduceIte] at hc
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · have hm : (⟨di, dj, true⟩ : Domino).mateCell (di, dj) = (di + 1, dj) := by
          rw [Domino.mateCell_horiz_true (⟨di, dj, true⟩ : Domino) rfl di dj]
          ext <;> simp <;> omega
        rw [hm]
        have hmin : min di (di + 1) = di := by omega
        simp [dominoOfAdj, hmin]
      · have hm : (⟨di, dj, true⟩ : Domino).mateCell (di + 1, dj) = (di, dj) := by
          rw [Domino.mateCell_horiz_true (⟨di, dj, true⟩ : Domino) rfl (di + 1) dj]
          ext <;> simp <;> omega
        rw [hm]
        have hne : di + 1 ≠ di := by omega
        have hmin : min (di + 1) di = di := by omega
        simp [dominoOfAdj, hne, hmin]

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

theorem DominoTiling.ext {n : ℕ} {T U : DominoTiling n}
    (h : T.partner = U.partner) : T = U := by
  cases T
  cases U
  simp_all

/-- A tiling represented by its set of dominoes, with unique coverage. -/
structure TilingSet (n : ℕ) where
  dominoes : Finset Domino
  inside : ∀ d ∈ dominoes, ∀ c ∈ d.cells, c ∈ aztecCells n
  cover : ∀ c ∈ aztecCells n, ∃! d ∈ dominoes, c ∈ d.cells

theorem TilingSet.ext {n : ℕ} {S T : TilingSet n} (h : S.dominoes = T.dominoes) :
    S = T := by
  cases S
  cases T
  simp_all

namespace TilingSet

variable {n : ℕ}

noncomputable def coveringDomino (S : TilingSet n) (c : Cell)
    (hc : c ∈ aztecCells n) : Domino :=
  Classical.choose (S.cover c hc)

lemma coveringDomino_mem (S : TilingSet n) (c : Cell) (hc : c ∈ aztecCells n) :
    S.coveringDomino c hc ∈ S.dominoes :=
  (Classical.choose_spec (S.cover c hc)).1.1

lemma coveringDomino_cells (S : TilingSet n) (c : Cell) (hc : c ∈ aztecCells n) :
    c ∈ (S.coveringDomino c hc).cells :=
  (Classical.choose_spec (S.cover c hc)).1.2

lemma coveringDomino_unique (S : TilingSet n) (c : Cell) (hc : c ∈ aztecCells n)
    {d : Domino} (hd : d ∈ S.dominoes) (hcd : c ∈ d.cells) :
    d = S.coveringDomino c hc :=
  (Classical.choose_spec (S.cover c hc)).2 d ⟨hd, hcd⟩

noncomputable def partner (S : TilingSet n) (c : Cell) : Cell :=
  if hc : c ∈ aztecCells n then (S.coveringDomino c hc).mateCell c else c

lemma partner_of_mem (S : TilingSet n) {c : Cell} (hc : c ∈ aztecCells n) :
    S.partner c = (S.coveringDomino c hc).mateCell c := by
  simp only [partner, dif_pos hc]

lemma partner_of_not_mem (S : TilingSet n) {c : Cell} (hc : c ∉ aztecCells n) :
    S.partner c = c := by
  simp only [partner, dif_neg hc]

lemma partner_mem_inside (S : TilingSet n) {c : Cell} (hc : c ∈ aztecCells n) :
    S.partner c ∈ aztecCells n := by
  rw [S.partner_of_mem hc]
  exact S.inside _ (S.coveringDomino_mem c hc) _
    (Domino.mateCell_mem (S.coveringDomino_cells c hc))

lemma partner_adj_inside (S : TilingSet n) {c : Cell} (hc : c ∈ aztecCells n) :
    isGridAdj c (S.partner c) := by
  rw [S.partner_of_mem hc]
  exact Domino.mateCell_adj (S.coveringDomino_cells c hc)

lemma partner_involutive (S : TilingSet n) (c : Cell) :
    S.partner (S.partner c) = c := by
  by_cases hc : c ∈ aztecCells n
  · have hdmem := S.coveringDomino_mem c hc
    have hdcell := S.coveringDomino_cells c hc
    have hm := Domino.mateCell_mem hdcell
    have hv0 := S.partner_mem_inside hc
    rw [S.partner_of_mem hc] at hv0
    rw [S.partner_of_mem hc]
    rw [S.partner_of_mem hv0]
    have huniq : S.coveringDomino ((S.coveringDomino c hc).mateCell c) hv0 =
        S.coveringDomino c hc := by
      symm
      exact S.coveringDomino_unique _ hv0 hdmem hm
    rw [huniq]
    exact Domino.mateCell_involutive _ _
  · rw [S.partner_of_not_mem hc]
    exact S.partner_of_not_mem hc

noncomputable def toDominoTiling (S : TilingSet n) : DominoTiling n where
  partner := S.partner
  involutive := S.partner_involutive
  fix_outside := fun _ hc => S.partner_of_not_mem hc
  mem_inside := fun _ hc => S.partner_mem_inside hc
  adj_inside := fun _ hc => S.partner_adj_inside hc

noncomputable def ofTiling (T : DominoTiling n) : TilingSet n where
  dominoes := (aztecCells n).image (fun c => dominoOfAdj c (T.partner c))
  inside := by
    intro d hd c hc
    rw [Finset.mem_image] at hd
    obtain ⟨u, hu, rfl⟩ := hd
    have hadj := T.adj_inside u hu
    have hcells := cells_dominoOfAdj hadj
    rw [hcells, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hu
    · exact T.mem_inside u hu
  cover := by
    intro c hc
    refine ⟨dominoOfAdj c (T.partner c), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
      · rw [cells_dominoOfAdj (T.adj_inside c hc)]
        simp
    · intro d hd
      rcases hd with ⟨hdmem, hdcell⟩
      rw [Finset.mem_image] at hdmem
      obtain ⟨u, hu, rfl⟩ := hdmem
      have hdu := cells_dominoOfAdj (T.adj_inside u hu)
      rw [hdu, Finset.mem_insert, Finset.mem_singleton] at hdcell
      rcases hdcell with rfl | rfl
      · rfl
      · have hpu := T.involutive u
        rw [hpu]
        exact dominoOfAdj_symm (T.adj_inside u hu)

lemma toDominoTiling_ofTiling (T : DominoTiling n) :
    (ofTiling T).toDominoTiling = T := by
  apply DominoTiling.ext
  funext u
  change (ofTiling T).partner u = T.partner u
  by_cases hu : u ∈ aztecCells n
  · have hdmem : dominoOfAdj u (T.partner u) ∈ (ofTiling T).dominoes := by
      simp only [ofTiling]
      exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hdcell : u ∈ (dominoOfAdj u (T.partner u)).cells := by
      rw [cells_dominoOfAdj (T.adj_inside u hu)]
      simp
    have huniq := (ofTiling T).coveringDomino_unique u hu hdmem hdcell
    have hcover : (ofTiling T).coveringDomino u hu = dominoOfAdj u (T.partner u) := huniq.symm
    have hpart : (ofTiling T).partner u = (dominoOfAdj u (T.partner u)).mateCell u := by
      rw [(ofTiling T).partner_of_mem hu, hcover]
    rw [hpart, mateCell_dominoOfAdj (T.adj_inside u hu)]
  · rw [(ofTiling T).partner_of_not_mem hu, T.fix_outside u hu]

lemma ofTiling_toDominoTiling (S : TilingSet n) :
    ofTiling S.toDominoTiling = S := by
  apply TilingSet.ext
  ext d
  change d ∈ (aztecCells n).image (fun c => dominoOfAdj c (S.partner c)) ↔ d ∈ S.dominoes
  constructor
  · intro hd
    rw [Finset.mem_image] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    rw [S.partner_of_mem hc, dominoOfAdj_eq_self (S.coveringDomino_cells c hc)]
    exact S.coveringDomino_mem c hc
  · intro hd
    rw [Finset.mem_image]
    have hne : d.cells.Nonempty := by
      rw [← Finset.card_pos, Domino.cells_card]
      norm_num
    obtain ⟨c, hc⟩ := hne
    have hcAD : c ∈ aztecCells n := S.inside d hd c hc
    refine ⟨c, hcAD, ?_⟩
    rw [S.partner_of_mem hcAD]
    have hcover : S.coveringDomino c hcAD = d :=
      (S.coveringDomino_unique c hcAD hd hc).symm
    rw [hcover, dominoOfAdj_eq_self hc]

end TilingSet

noncomputable def DominoTilingEquivTilingSet (n : ℕ) :
    DominoTiling n ≃ TilingSet n where
  toFun := TilingSet.ofTiling
  invFun := TilingSet.toDominoTiling
  left_inv := TilingSet.toDominoTiling_ofTiling
  right_inv := TilingSet.ofTiling_toDominoTiling

noncomputable instance instFintypeDominoTiling (n : ℕ) : Fintype (DominoTiling n) := by
  classical
  refine Fintype.ofInjective
    (fun T : DominoTiling n => fun c : {x // x ∈ aztecCells n} =>
      (⟨T.partner c.1, T.mem_inside c.1 c.2⟩ : {x // x ∈ aztecCells n})) ?_
  intro T1 T2 h
  apply DominoTiling.ext
  funext u
  by_cases hu : u ∈ aztecCells n
  · have hc := congrFun h ⟨u, hu⟩
    exact congrArg Subtype.val hc
  · rw [T1.fix_outside u hu, T2.fix_outside u hu]

noncomputable def zeroTiling : DominoTiling 0 where
  partner := id
  involutive := fun _ => rfl
  fix_outside := fun _ _ => rfl
  mem_inside := by
    intro u hu
    exact (notMem_aztecCells_zero u hu).elim
  adj_inside := by
    intro u hu
    exact (notMem_aztecCells_zero u hu).elim

noncomputable def DominoTilingZeroEquiv : DominoTiling 0 ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => zeroTiling
  left_inv := by
    intro T
    apply DominoTiling.ext
    funext u
    by_cases hu : u ∈ aztecCells 0
    · exact (notMem_aztecCells_zero u hu).elim
    · rw [T.fix_outside u hu]
      rfl
  right_inv := by
    intro p
    rfl

lemma card_dominoTiling_zero : Nat.card (DominoTiling 0) = 1 := by
  rw [Nat.card_congr DominoTilingZeroEquiv]
  simp

end AztecDiamond
