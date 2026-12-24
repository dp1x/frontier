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

theorem DominoTiling.ext {n : ℕ} {T U : DominoTiling n}
    (h : T.partner = U.partner) : T = U := by
  cases T
  cases U
  simp_all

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
