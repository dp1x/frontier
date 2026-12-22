import Mathlib

open scoped BigOperators
open Finset

namespace MacMahon

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Indicator of a finite set as a finitely supported function -/

/-- The indicator function of `S` as a finitely supported natural-valued function. -/
def one (S : Finset V) : V →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

@[simp] lemma one_apply (S : Finset V) (i : V) : one S i = if i ∈ S then 1 else 0 := by
  classical
  simp [one, Finsupp.single_apply]

lemma one_le_iff (S : Finset V) (m : V →₀ ℕ) : one S ≤ m ↔ S ⊆ m.support := by
  rw [Finsupp.le_def]
  constructor
  · intro h i hi
    have := h i
    rw [one_apply, if_pos hi] at this
    exact Finsupp.mem_support_iff.mpr (by omega)
  · intro h i
    rw [one_apply]
    split_ifs with hi
    · exact h hi
    · exact zero_le _

/-- The content of a family of words: how many darts point at each vertex. -/
def content (k : V → ℕ) (W : (i : V) → Fin (k i) → V) : V →₀ ℕ :=
  ∑ i, ∑ d : Fin (k i), Finsupp.single (W i d) 1

lemma content_congr {k k' : V → ℕ} {W : (i : V) → Fin (k i) → V} {W' : (i : V) → Fin (k' i) → V}
    (h : ∀ i d, ∃ hd : d.val < k' i, W i d = W' i ⟨d, hd⟩) : content k W = content k' W' := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_congr rfl]
  intro d _
  obtain ⟨hd, hd'⟩ := h i d
  rw [hd']

/-! ## Cycles of a self-map

For a self-map `τ` of a finite type we build a single cycle `C` (a nonempty `Finset`
invariant under `τ` and cyclically permuted by it), together with a list enumerating it. -/

section Cycle

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Some positive iterate of `τ` fixes some point (pigeonhole on the orbit). -/
lemma exists_periodic (τ : T → T) (hT : Nonempty T) :
    ∃ b : T, ∃ p : ℕ, 0 < p ∧ τ^[p] b = b := by
  obtain ⟨a⟩ := hT
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (Fintype.card T + 1)) (t := Finset.univ)
      (f := fun k => τ^[k] a) (by simp) (by intro k _; exact Finset.mem_univ _)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨τ^[i] a, j - i, by omega, ?_⟩
    rw [show j = (j - i) + i by omega, Function.iterate_add_apply] at heq
    exact heq.symm
  · refine ⟨τ^[j] a, i - j, by omega, ?_⟩
    rw [show i = (i - j) + j by omega, Function.iterate_add_apply] at heq
    exact heq

/-- The minimal period of `b` under `τ`. -/
def period (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) : ℕ := Nat.find h

lemma period_pos (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) : 0 < period τ b h :=
  (Nat.find_spec h).1

lemma iterate_period (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    τ^[period τ b h] b = b :=
  (Nat.find_spec h).2

lemma period_min (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) {q : ℕ}
    (hq : 0 < q) (hq' : τ^[q] b = b) : period τ b h ≤ q :=
  Nat.find_min' h ⟨hq, hq'⟩

lemma iterate_period_mul (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) (k : ℕ) :
    τ^[period τ b h * k] b = b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, ih, iterate_period]

lemma period_dvd (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) {q : ℕ}
    (hq : τ^[q] b = b) : period τ b h ∣ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · exact dvd_zero _
  · by_contra hdvd
    have hmodpos : 0 < q % period τ b h := by
      rcases Nat.eq_zero_or_pos (q % period τ b h) with h0 | h0
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hdvd
      · exact h0
    have hmod : τ^[q % period τ b h] b = b := by
      conv_lhs => rw [← Nat.div_add_mod q (period τ b h)]
      rw [Function.iterate_add_apply, iterate_period_mul, hq]
    have := period_min τ b h hmodpos hmod
    have := Nat.mod_lt q (period_pos τ b h)
    omega

lemma iterate_injOn (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) {r s : ℕ}
    (hr : r < period τ b h) (hs : s < period τ b h) (h' : τ^[r] b = τ^[s] b) : r = s := by
  wlog hrs : r < s generalizing r s
  · rcases lt_or_gt_of_ne (by rintro rfl; exact lt_irrefl s hrs) with h1 | h1
    · exact this hr hs h' h1
    · exact (this hs hr h'.symm h1).symm
  by_contra hne
  have hpos : 0 < period τ b h - s + r := by omega
  have hlt : period τ b h - s + r < period τ b h := by omega
  have hfix : τ^[period τ b h - s + r] b = b := by
    rw [Function.iterate_add_apply, h', ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hs),
      iterate_period]
  have := period_min τ b h hpos hfix
  omega

/-- The orbit of `b` as a list, in `τ`-order. -/
def orbitList (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) : List T :=
  (List.range (period τ b h)).map fun r => τ^[r] b

lemma orbitList_length (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    (orbitList τ b h).length = period τ b h := by
  simp [orbitList]

lemma orbitList_nodup (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    (orbitList τ b h).Nodup := by
  rw [orbitList, List.nodup_map_iff]
  · exact List.nodup_range
  · intro r hr s hs hrs
    exact iterate_injOn τ b h (List.mem_range.mp hr) (List.mem_range.mp hs) hrs

lemma mem_orbitList (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) (r : ℕ)
    (hr : r < period τ b h) : τ^[r] b ∈ orbitList τ b h := by
  rw [orbitList]
  exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩

lemma orbitList_getElem (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) (r : ℕ)
    (hr : r < period τ b h) : (orbitList τ b h)[r] = τ^[r] b := by
  simp [orbitList, List.getElem_map, List.getElem_range]

end Cycle

end

end MacMahon
