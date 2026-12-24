import Solution.AztecDiamond.Grid

open scoped BigOperators
open Finset

namespace AztecDiamond

/-! ## Cell coordinates and the two square families -/

/-- The `SW--NE` square with indices `u : Fin (n+1)`, `v : Fin (n+2)`. -/
def swneSq (n : ℕ) (u : Fin (n + 1)) (v : Fin (n + 2)) : Cell :=
  ((u : ℤ) + (v : ℤ) - (n : ℤ) - 1, (v : ℤ) - (u : ℤ) - 1)

/-- The `NW--SE` square with indices `v : Fin (n+1)`, `u : Fin (n+2)`. -/
def nwseSq (n : ℕ) (v : Fin (n + 1)) (u : Fin (n + 2)) : Cell :=
  ((v : ℤ) + (u : ℤ) - (n : ℤ) - 1, (v : ℤ) - (u : ℤ))

/-- The lattice node with indices `u, v : Fin (n+1)`. -/
def interiorNode (n : ℕ) (u : Fin (n + 1)) (v : Fin (n + 1)) : Cell :=
  ((u : ℤ) + (v : ℤ) - (n : ℤ), (v : ℤ) - (u : ℤ))

private lemma fin_nonneg {m : ℕ} (i : Fin m) : (0 : ℤ) ≤ (i : ℤ) := by
  exact_mod_cast Nat.zero_le i.val

private lemma fin_lt_int {m : ℕ} (i : Fin m) : (i : ℤ) < (m : ℤ) := by
  exact_mod_cast i.isLt

private lemma abs_le_of_abs_add_sub {a b C : ℤ}
    (h1 : |a + b| ≤ C) (h2 : |a - b| ≤ C) : |a| + |b| ≤ C := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · have hab : 0 ≤ a + b := add_nonneg ha hb
    simpa [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hab] using h1
  · have hab : 0 ≤ a - b := by omega
    have h := h2
    rw [abs_of_nonneg hab] at h
    rw [abs_of_nonneg ha, abs_of_nonpos hb]
    omega
  · have hab : a - b ≤ 0 := by omega
    have h := h2
    rw [abs_of_nonpos hab] at h
    rw [abs_of_nonpos ha, abs_of_nonneg hb]
    omega
  · have hab : a + b ≤ 0 := by omega
    have h := h1
    rw [abs_of_nonpos hab] at h
    rw [abs_of_nonpos ha, abs_of_nonpos hb]
    omega

private lemma abs_add_le_iff_int {a b C : ℤ} :
    |a| + |b| ≤ C ↔ |a + b| ≤ C ∧ |a - b| ≤ C := by
  constructor
  · intro h
    constructor
    · exact le_trans (abs_add_le a b) h
    · have hsub : |a - b| ≤ |a| + |b| := by
        have h' := abs_add_le a (-b)
        simpa [sub_eq_add_neg, abs_neg] using h'
      exact le_trans hsub h
  · rintro ⟨h1, h2⟩
    exact abs_le_of_abs_add_sub h1 h2

lemma swneSq_mem (n : ℕ) (u : Fin (n + 1)) (v : Fin (n + 2)) :
    swneSq n u v ∈ aztecCells (n + 1) := by
  rw [mem_aztecCells_iff]
  push_cast
  have hu0 : (0 : ℤ) ≤ (u : ℤ) := fin_nonneg u
  have hu1 : (u : ℤ) < (n : ℤ) + 1 := fin_lt_int u
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := fin_nonneg v
  have hv1 : (v : ℤ) < (n : ℤ) + 2 := fin_lt_int v
  have hx : 2 * (swneSq n u v).1 + 1 =
      2 * (u : ℤ) + 2 * (v : ℤ) - 2 * (n : ℤ) - 1 := by
    simp [swneSq]
    ring
  have hy : 2 * (swneSq n u v).2 + 1 =
      2 * (v : ℤ) - 2 * (u : ℤ) - 1 := by
    simp [swneSq]
    ring
  rw [hx, hy]
  apply abs_le_of_abs_add_sub
  · rw [abs_le]
    constructor <;> omega
  · rw [abs_le]
    constructor <;> omega

lemma nwseSq_mem (n : ℕ) (v : Fin (n + 1)) (u : Fin (n + 2)) :
    nwseSq n v u ∈ aztecCells (n + 1) := by
  rw [mem_aztecCells_iff]
  push_cast
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := fin_nonneg v
  have hv1 : (v : ℤ) < (n : ℤ) + 1 := fin_lt_int v
  have hu0 : (0 : ℤ) ≤ (u : ℤ) := fin_nonneg u
  have hu1 : (u : ℤ) < (n : ℤ) + 2 := fin_lt_int u
  have hx : 2 * (nwseSq n v u).1 + 1 =
      2 * (v : ℤ) + 2 * (u : ℤ) - 2 * (n : ℤ) - 1 := by
    simp [nwseSq]
    ring
  have hy : 2 * (nwseSq n v u).2 + 1 =
      2 * (v : ℤ) - 2 * (u : ℤ) + 1 := by
    simp [nwseSq]
    ring
  rw [hx, hy]
  apply abs_le_of_abs_add_sub
  · rw [abs_le]
    constructor <;> omega
  · rw [abs_le]
    constructor <;> omega

lemma swneSq_mem_inner_iff (n : ℕ) (u : Fin (n + 1)) (v : Fin (n + 2)) :
    swneSq n u v ∈ aztecCells n ↔ 1 ≤ v.val ∧ v.val ≤ n := by
  rw [mem_aztecCells_iff]
  push_cast
  have hx : 2 * (swneSq n u v).1 + 1 =
      2 * (u : ℤ) + 2 * (v : ℤ) - 2 * (n : ℤ) - 1 := by
    simp [swneSq]
    ring
  have hy : 2 * (swneSq n u v).2 + 1 =
      2 * (v : ℤ) - 2 * (u : ℤ) - 1 := by
    simp [swneSq]
    ring
  rw [hx, hy, abs_add_le_iff_int]
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := fin_nonneg v
  have hv1 : (v : ℤ) < (n : ℤ) + 2 := fin_lt_int v
  have hu0 : (0 : ℤ) ≤ (u : ℤ) := fin_nonneg u
  have hu1 : (u : ℤ) < (n : ℤ) + 1 := fin_lt_int u
  constructor
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h1
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor
    · rw [abs_le]
      constructor <;> omega
    · rw [abs_le]
      constructor <;> omega

lemma nwseSq_mem_inner_iff (n : ℕ) (v : Fin (n + 1)) (u : Fin (n + 2)) :
    nwseSq n v u ∈ aztecCells n ↔ 1 ≤ u.val ∧ u.val ≤ n := by
  rw [mem_aztecCells_iff]
  push_cast
  have hx : 2 * (nwseSq n v u).1 + 1 =
      2 * (v : ℤ) + 2 * (u : ℤ) - 2 * (n : ℤ) - 1 := by
    simp [nwseSq]
    ring
  have hy : 2 * (nwseSq n v u).2 + 1 =
      2 * (v : ℤ) - 2 * (u : ℤ) + 1 := by
    simp [nwseSq]
    ring
  rw [hx, hy, abs_add_le_iff_int]
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := fin_nonneg v
  have hv1 : (v : ℤ) < (n : ℤ) + 1 := fin_lt_int v
  have hu0 : (0 : ℤ) ≤ (u : ℤ) := fin_nonneg u
  have hu1 : (u : ℤ) < (n : ℤ) + 2 := fin_lt_int u
  constructor
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor
    · rw [abs_le]
      constructor <;> omega
    · rw [abs_le]
      constructor <;> omega

lemma aztecCells_subset_succ (n : ℕ) : aztecCells n ⊆ aztecCells (n + 1) := by
  intro p hp
  rw [mem_aztecCells_iff] at hp ⊢
  push_cast
  omega

lemma swneSq_inj {n : ℕ} {u u' : Fin (n + 1)} {v v' : Fin (n + 2)}
    (h : swneSq n u v = swneSq n u' v') : u = u' ∧ v = v' := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [swneSq] at hx hy
  have hu : (u : ℤ) = (u' : ℤ) := by omega
  have hv : (v : ℤ) = (v' : ℤ) := by omega
  constructor
  · apply Fin.ext
    change (u.val : ℤ) = (u'.val : ℤ) at hu
    exact_mod_cast hu
  · apply Fin.ext
    change (v.val : ℤ) = (v'.val : ℤ) at hv
    exact_mod_cast hv

lemma nwseSq_inj {n : ℕ} {v v' : Fin (n + 1)} {u u' : Fin (n + 2)}
    (h : nwseSq n v u = nwseSq n v' u') : v = v' ∧ u = u' := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [nwseSq] at hx hy
  have hv : (v : ℤ) = (v' : ℤ) := by omega
  have hu : (u : ℤ) = (u' : ℤ) := by omega
  constructor
  · apply Fin.ext
    change (v.val : ℤ) = (v'.val : ℤ) at hv
    exact_mod_cast hv
  · apply Fin.ext
    change (u.val : ℤ) = (u'.val : ℤ) at hu
    exact_mod_cast hu

lemma swneSq_ne_nwse {n : ℕ} (u : Fin (n + 1)) (v : Fin (n + 2))
    (v' : Fin (n + 1)) (u' : Fin (n + 2)) :
    swneSq n u v ≠ nwseSq n v' u' := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [swneSq, nwseSq] at hx hy
  omega

private def finOfInt (n : ℕ) (z : ℤ) (h0 : 0 ≤ z) (h1 : z ≤ n) : Fin (n + 1) :=
  ⟨z.toNat, by
    have hz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg h0
    omega⟩

private lemma finOfInt_val (n : ℕ) (z : ℤ) (h0 : 0 ≤ z) (h1 : z ≤ n) :
    ((finOfInt n z h0 h1 : Fin (n + 1)) : ℤ) = z := by
  simp [finOfInt, Int.toNat_of_nonneg h0]

lemma mem_aztecCells_succ_rep (n : ℕ) (p : Cell)
    (hp : p ∈ aztecCells (n + 1)) :
    (∃ u : Fin (n + 1), ∃ v : Fin (n + 2), swneSq n u v = p) ∨
    (∃ v : Fin (n + 1), ∃ u : Fin (n + 2), nwseSq n v u = p) := by
  rcases p with ⟨x, y⟩
  rw [mem_aztecCells_iff] at hp
  push_cast at hp
  have hsplit := (abs_add_le_iff_int (a := 2 * x + 1) (b := 2 * y + 1)
    (C := 2 * ((n : ℤ) + 1))).mp hp
  obtain ⟨hsum, hdiff⟩ := hsplit
  have hsum' : |x + y + 1| ≤ (n : ℤ) + 1 := by
    have h := hsum
    rw [show (2 * x + 1) + (2 * y + 1) = 2 * (x + y + 1) by ring, abs_mul] at h
    norm_num at h
    omega
  have hdiff' : |x - y| ≤ (n : ℤ) + 1 := by
    have h := hdiff
    rw [show (2 * x + 1) - (2 * y + 1) = 2 * (x - y) by ring, abs_mul] at h
    norm_num at h
    omega
  let k : ℤ := (x + y + (n : ℤ)) / 2
  have hem : 2 * k + (x + y + (n : ℤ)) % 2 = x + y + (n : ℤ) := by
    have h := Int.mul_ediv_add_emod (x + y + (n : ℤ)) 2
    simpa [k] using h
  have hmod_nonneg : 0 ≤ (x + y + (n : ℤ)) % 2 :=
    Int.emod_nonneg _ (by norm_num)
  have hmod_lt : (x + y + (n : ℤ)) % 2 < 2 :=
    Int.emod_lt_of_pos _ (by norm_num)
  by_cases hmod0 : (x + y + (n : ℤ)) % 2 = 0
  · have hk2 : x + y + (n : ℤ) = 2 * k := by omega
    have hA := hsum'
    have hxp : x + y + 1 = 2 * (k + 1) - (n : ℤ) - 1 := by omega
    rw [hxp] at hA
    rw [abs_le] at hA
    have hB := hdiff'
    have hxym : x - y = 2 * (k - y) - (n : ℤ) := by omega
    rw [hxym] at hB
    rw [abs_le] at hB
    let uZ : ℤ := k - y
    let vZ : ℤ := k + 1
    have hu0 : 0 ≤ uZ := by dsimp [uZ]; omega
    have hu1 : uZ ≤ (n : ℤ) := by dsimp [uZ]; omega
    have hv0 : 0 ≤ vZ := by dsimp [vZ]; omega
    have hv1 : vZ ≤ (n : ℤ) + 1 := by dsimp [vZ]; omega
    let u : Fin (n + 1) := finOfInt n uZ hu0 hu1
    let v : Fin (n + 2) := finOfInt (n + 1) vZ hv0 hv1
    refine Or.inl ⟨u, v, ?_⟩
    apply Prod.ext
    · simp only [swneSq]
      rw [finOfInt_val n uZ hu0 hu1, finOfInt_val (n + 1) vZ hv0 hv1]
      dsimp [uZ, vZ]
      omega
    · simp only [swneSq]
      rw [finOfInt_val n uZ hu0 hu1, finOfInt_val (n + 1) vZ hv0 hv1]
      dsimp [uZ, vZ]
      omega
  · have hmod1 : (x + y + (n : ℤ)) % 2 = 1 := by omega
    have hk2 : x + y + (n : ℤ) = 2 * k + 1 := by omega
    have hA := hsum'
    have hxp : x + y + 1 = 2 * (k + 1) - (n : ℤ) := by omega
    rw [hxp] at hA
    rw [abs_le] at hA
    have hB := hdiff'
    have hxym : x - y = 2 * (k + 1 - y) - (n : ℤ) - 1 := by omega
    rw [hxym] at hB
    rw [abs_le] at hB
    let vZ : ℤ := k + 1
    let uZ : ℤ := k + 1 - y
    have hv0 : 0 ≤ vZ := by dsimp [vZ]; omega
    have hv1 : vZ ≤ (n : ℤ) := by dsimp [vZ]; omega
    have hu0 : 0 ≤ uZ := by dsimp [uZ]; omega
    have hu1 : uZ ≤ (n : ℤ) + 1 := by dsimp [uZ]; omega
    let v : Fin (n + 1) := finOfInt n vZ hv0 hv1
    let u : Fin (n + 2) := finOfInt (n + 1) uZ hu0 hu1
    refine Or.inr ⟨v, u, ?_⟩
    apply Prod.ext
    · simp only [nwseSq]
      rw [finOfInt_val n vZ hv0 hv1, finOfInt_val (n + 1) uZ hu0 hu1]
      dsimp [vZ, uZ]
      omega
    · simp only [nwseSq]
      rw [finOfInt_val n vZ hv0 hv1, finOfInt_val (n + 1) uZ hu0 hu1]
      dsimp [vZ, uZ]
      omega

/-! ## Arrow fields -/

/-- Convert a Boolean to its integer value `0` or `1`. -/
def bInt (b : Bool) : ℤ := if b then 1 else 0

/-- The six allowed local arrow patterns around an interior node. -/
def attractB (aSW aNE aNW aSE : Bool) : Bool :=
  aSW && !aNE && aNW && !aSE

def repelB (aSW aNE aNW aSE : Bool) : Bool :=
  !aSW && aNE && !aNW && aSE

def transientB (aSW aNE aNW aSE : Bool) : Bool :=
  (aSW == aNE) && (aNW == aSE)

def validB (aSW aNE aNW aSE : Bool) : Bool :=
  attractB aSW aNE aNW aSE || repelB aSW aNE aNW aSE ||
    transientB aSW aNE aNW aSE

def isAttracting {n : ℕ} (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool) (u v : Fin (n + 1)) : Bool :=
  attractB (s u v.castSucc) (s u v.succ) (t v u.castSucc) (t v u.succ)

def isRepelling {n : ℕ} (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool) (u v : Fin (n + 1)) : Bool :=
  repelB (s u v.castSucc) (s u v.succ) (t v u.castSucc) (t v u.succ)

def isTransient {n : ℕ} (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool) (u v : Fin (n + 1)) : Bool :=
  transientB (s u v.castSucc) (s u v.succ) (t v u.castSucc) (t v u.succ)

def arrowCond {n : ℕ} (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool) (u v : Fin (n + 1)) : Prop :=
  isAttracting s t u v = true ∨ isRepelling s t u v = true ∨
    isTransient s t u v = true

structure ArrowField (n : ℕ) where
  s : Fin (n + 1) → Fin (n + 2) → Bool
  t : Fin (n + 1) → Fin (n + 2) → Bool
  cond : ∀ u v, arrowCond s t u v

structure OutwardField (n : ℕ) where
  s : Fin (n + 1) → Fin (n + 2) → Bool
  t : Fin (n + 1) → Fin (n + 2) → Bool
  cond : ∀ u v, arrowCond s t u v
  bdry_s0 : ∀ u, s u 0 = false
  bdry_s1 : ∀ u, s u (Fin.last (n + 1)) = true
  bdry_t0 : ∀ v, t v 0 = false
  bdry_t1 : ∀ v, t v (Fin.last (n + 1)) = true

structure InwardField (n : ℕ) where
  s : Fin (n + 1) → Fin (n + 2) → Bool
  t : Fin (n + 1) → Fin (n + 2) → Bool
  cond : ∀ u v, arrowCond s t u v
  bdry_s0 : ∀ u, s u 0 = true
  bdry_s1 : ∀ u, s u (Fin.last (n + 1)) = false
  bdry_t0 : ∀ v, t v 0 = true
  bdry_t1 : ∀ v, t v (Fin.last (n + 1)) = false

noncomputable instance instFintypeOutwardField (n : ℕ) : Fintype (OutwardField n) := by
  classical
  refine Fintype.ofInjective (fun F : OutwardField n => (F.s, F.t)) ?_
  intro F G h
  cases F with | mk s t cond bs0 bs1 bt0 bt1 =>
  cases G with | mk s' t' cond' bs0' bs1' bt0' bt1' =>
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

noncomputable instance instFintypeInwardField (n : ℕ) : Fintype (InwardField n) := by
  classical
  refine Fintype.ofInjective (fun F : InwardField n => (F.s, F.t)) ?_
  intro F G h
  cases F with | mk s t cond bs0 bs1 bt0 bt1 =>
  cases G with | mk s' t' cond' bs0' bs1' bt0' bt1' =>
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

lemma OutwardField.ext {n : ℕ} {F G : OutwardField n}
    (hs : F.s = G.s) (ht : F.t = G.t) : F = G := by
  cases F with | mk s t cond bs0 bs1 bt0 bt1 =>
  cases G with | mk s' t' cond' bs0' bs1' bt0' bt1' =>
  simp only at hs ht
  cases hs
  cases ht
  rfl

lemma InwardField.ext {n : ℕ} {F G : InwardField n}
    (hs : F.s = G.s) (ht : F.t = G.t) : F = G := by
  cases F with | mk s t cond bs0 bs1 bt0 bt1 =>
  cases G with | mk s' t' cond' bs0' bs1' bt0' bt1' =>
  simp only at hs ht
  cases hs
  cases ht
  rfl

private def flipS {n : ℕ} (s : Fin (n + 1) → Fin (n + 2) → Bool) :
    Fin (n + 1) → Fin (n + 2) → Bool :=
  fun u v => !(s u v)

private def flipT {n : ℕ} (t : Fin (n + 1) → Fin (n + 2) → Bool) :
    Fin (n + 1) → Fin (n + 2) → Bool :=
  fun v u => !(t v u)

private lemma flipS_involutive {n : ℕ} (s : Fin (n + 1) → Fin (n + 2) → Bool) :
    flipS (flipS s) = s := by
  funext u v
  simp [flipS]

private lemma flipT_involutive {n : ℕ} (t : Fin (n + 1) → Fin (n + 2) → Bool) :
    flipT (flipT t) = t := by
  funext v u
  simp [flipT]

private lemma arrowCond_flip_pure :
    ∀ (a b c d : Bool),
      (attractB a b c d = true ∨ repelB a b c d = true ∨
        transientB a b c d = true) →
      (attractB (!a) (!b) (!c) (!d) = true ∨ repelB (!a) (!b) (!c) (!d) = true ∨
        transientB (!a) (!b) (!c) (!d) = true) := by
  decide

private lemma arrowCond_flip {n : ℕ} {s t} {u v : Fin (n + 1)}
    (h : arrowCond s t u v) : arrowCond (flipS s) (flipT t) u v := by
  have h' : attractB (s u v.castSucc) (s u v.succ) (t v u.castSucc) (t v u.succ) = true ∨
      repelB (s u v.castSucc) (s u v.succ) (t v u.castSucc) (t v u.succ) = true ∨
      transientB (s u v.castSucc) (s u v.succ) (t v u.castSucc) (t v u.succ) = true := by
    simpa [arrowCond, isAttracting, isRepelling, isTransient] using h
  have hp := arrowCond_flip_pure (s u v.castSucc) (s u v.succ)
    (t v u.castSucc) (t v u.succ) h'
  simpa [arrowCond, isAttracting, isRepelling, isTransient, flipS, flipT] using hp

private lemma repel_flip_pure :
    ∀ (a b c d : Bool),
      repelB (!a) (!b) (!c) (!d) = attractB a b c d := by
  decide

private lemma isRepelling_flip {n : ℕ} (s t) (u v : Fin (n + 1)) :
    isRepelling (flipS s) (flipT t) u v = isAttracting s t u v := by
  unfold isRepelling isAttracting
  have h := repel_flip_pure (s u v.castSucc) (s u v.succ) (t v u.castSucc) (t v u.succ)
  simpa [flipS, flipT] using h

private def flipOutwardToInward {n : ℕ} (F : OutwardField n) : InwardField n where
  s := flipS F.s
  t := flipT F.t
  cond := fun u v => arrowCond_flip (F.cond u v)
  bdry_s0 := by intro u; simp [flipS, F.bdry_s0 u]
  bdry_s1 := by intro u; simp [flipS, F.bdry_s1 u]
  bdry_t0 := by intro v; simp [flipT, F.bdry_t0 v]
  bdry_t1 := by intro v; simp [flipT, F.bdry_t1 v]

private def flipInwardToOutward {n : ℕ} (G : InwardField n) : OutwardField n where
  s := flipS G.s
  t := flipT G.t
  cond := fun u v => arrowCond_flip (G.cond u v)
  bdry_s0 := by intro u; simp [flipS, G.bdry_s0 u]
  bdry_s1 := by intro u; simp [flipS, G.bdry_s1 u]
  bdry_t0 := by intro v; simp [flipT, G.bdry_t0 v]
  bdry_t1 := by intro v; simp [flipT, G.bdry_t1 v]

noncomputable def flipEquiv (n : ℕ) : OutwardField n ≃ InwardField n where
  toFun := flipOutwardToInward
  invFun := flipInwardToOutward
  left_inv := by
    intro F
    apply OutwardField.ext
    · exact flipS_involutive F.s
    · exact flipT_involutive F.t
  right_inv := by
    intro G
    apply InwardField.ext
    · exact flipS_involutive G.s
    · exact flipT_involutive G.t

/-! ## Counting repelling and attracting nodes -/

noncomputable def countNodes (n : ℕ)
    (p : Fin (n + 1) → Fin (n + 1) → Bool) : ℕ :=
  (Finset.univ.filter (fun q : Fin (n + 1) × Fin (n + 1) =>
    p q.1 q.2 = true)).card

noncomputable def repellingCount {n : ℕ}
    (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool) : ℕ :=
  countNodes n (fun u v => isRepelling s t u v)

noncomputable def attractingCount {n : ℕ}
    (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool) : ℕ :=
  countNodes n (fun u v => isAttracting s t u v)

private lemma countNodes_congr {n : ℕ}
    {p q : Fin (n + 1) → Fin (n + 1) → Bool}
    (h : ∀ u v, p u v = q u v) : countNodes n p = countNodes n q := by
  unfold countNodes
  congr 1
  ext x
  simp [h x.1 x.2]

private lemma repellingCount_flip (n : ℕ) (F : OutwardField n) :
    repellingCount (flipOutwardToInward F).s (flipOutwardToInward F).t =
      attractingCount F.s F.t := by
  have hfun : (fun u v : Fin (n + 1) =>
      isRepelling (flipOutwardToInward F).s (flipOutwardToInward F).t u v) =
      (fun u v : Fin (n + 1) => isAttracting F.s F.t u v) := by
    funext u v
    exact isRepelling_flip F.s F.t u v
  unfold repellingCount attractingCount
  exact countNodes_congr (fun u v => congrFun (congrFun hfun u) v)

private lemma bInt_identity_of_valid :
    ∀ (a b c d : Bool),
      (attractB a b c d = true ∨ repelB a b c d = true ∨
        transientB a b c d = true) →
      (bInt b - bInt a) + (bInt d - bInt c) =
        2 * (bInt (repelB a b c d) - bInt (attractB a b c d)) := by
  decide

/-! Telescoping over `Fin` -/

private lemma sum_fin_succ_sub (m : ℕ) (g : Fin (m + 1) → ℤ) :
    (∑ i : Fin m, (g i.succ - g i.castSucc)) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m, (i.succ).castSucc = (i.castSucc).succ := by
        intro i
        ext
        simp
      have hsum : (∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc))
          = (∑ i : Fin m, ((fun j : Fin (m + 1) => g j.castSucc) i.succ
              - (fun j : Fin (m + 1) => g j.castSucc) i.castSucc)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only
        rw [← hcast i]
      rw [hsum, ih (fun j : Fin (m + 1) => g j.castSucc)]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
        ext
        simp [Fin.last]
      have hzero : ((0 : Fin (m + 1)).castSucc) = (0 : Fin (m + 2)) := by
        ext
        simp
      rw [hlast, hzero]
      ring

private lemma sum_bInt_filter_card {α : Type*} (s : Finset α) (p : α → Bool) :
    (∑ a ∈ s, bInt (p a)) = ((s.filter (fun a => p a = true)).card : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      by_cases h : p a = true
      · have hmem : a ∉ s.filter (fun a => p a = true) := by simp [ha]
        rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem hmem]
        simp [bInt, h]
        ring
      · have hfalse : p a = false := by
          cases hp : p a <;> simp_all
        rw [Finset.filter_insert, if_neg h]
        simp [bInt, hfalse]

private lemma sum_bInt_eq_count {n : ℕ}
    (p : Fin (n + 1) → Fin (n + 1) → Bool) :
    (∑ u : Fin (n + 1), ∑ v : Fin (n + 1), bInt (p u v)) =
      (countNodes n p : ℤ) := by
  classical
  have hprod : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1), bInt (p u v)) =
      ∑ q : Fin (n + 1) × Fin (n + 1), bInt (p q.1 q.2) := by
    rw [← Fintype.sum_prod_type']
  rw [hprod]
  have hsum := sum_bInt_filter_card (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
    (fun q => p q.1 q.2)
  simpa [countNodes] using hsum

lemma repelling_eq_attracting_add (n : ℕ) (F : OutwardField n) :
    repellingCount F.s F.t = attractingCount F.s F.t + (n + 1) := by
  classical
  have hpoint : ∀ u v : Fin (n + 1),
      (bInt (F.s u v.succ) - bInt (F.s u v.castSucc)) +
        (bInt (F.t v u.succ) - bInt (F.t v u.castSucc)) =
      2 * (bInt (isRepelling F.s F.t u v) - bInt (isAttracting F.s F.t u v)) := by
    intro u v
    have hc := F.cond u v
    have hc' : attractB (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) = true ∨
        repelB (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) = true ∨
        transientB (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) = true := by
      simpa [arrowCond, isAttracting, isRepelling, isTransient] using hc
    have hid := bInt_identity_of_valid (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) hc'
    simpa [isRepelling, isAttracting] using hid
  have hS : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      (bInt (F.s u v.succ) - bInt (F.s u v.castSucc))) =
      ((n + 1 : ℕ) : ℤ) := by
    have hrow : ∀ u : Fin (n + 1),
        (∑ v : Fin (n + 1),
          (bInt (F.s u v.succ) - bInt (F.s u v.castSucc))) = 1 := by
      intro u
      have h := sum_fin_succ_sub (n + 1)
        (fun w : Fin (n + 2) => bInt (F.s u w))
      simpa [bInt, F.bdry_s1 u, F.bdry_s0 u] using h
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hT : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      (bInt (F.t v u.succ) - bInt (F.t v u.castSucc))) =
      ((n + 1 : ℕ) : ℤ) := by
    rw [Finset.sum_comm]
    have hrow : ∀ v : Fin (n + 1),
        (∑ u : Fin (n + 1),
          (bInt (F.t v u.succ) - bInt (F.t v u.castSucc))) = 1 := by
      intro v
      have h := sum_fin_succ_sub (n + 1)
        (fun w : Fin (n + 2) => bInt (F.t v w))
      simpa [bInt, F.bdry_t1 v, F.bdry_t0 v] using h
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hL : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      ((bInt (F.s u v.succ) - bInt (F.s u v.castSucc)) +
        (bInt (F.t v u.succ) - bInt (F.t v u.castSucc)))) =
      2 * ((n : ℤ) + 1) := by
    simp only [Finset.sum_add_distrib]
    rw [hS, hT]
    push_cast
    ring
  have hR : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      ((bInt (F.s u v.succ) - bInt (F.s u v.castSucc)) +
        (bInt (F.t v u.succ) - bInt (F.t v u.castSucc)))) =
      (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
        2 * (bInt (isRepelling F.s F.t u v) -
          bInt (isAttracting F.s F.t u v))) := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact hpoint u v
  have hlin : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      2 * (bInt (isRepelling F.s F.t u v) - bInt (isAttracting F.s F.t u v))) =
      2 * ((∑ u : Fin (n + 1), ∑ v : Fin (n + 1), bInt (isRepelling F.s F.t u v)) -
        (∑ u : Fin (n + 1), ∑ v : Fin (n + 1), bInt (isAttracting F.s F.t u v))) := by
    calc (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
        2 * (bInt (isRepelling F.s F.t u v) - bInt (isAttracting F.s F.t u v)))
        = ∑ u : Fin (n + 1),
            (2 * (∑ v : Fin (n + 1), bInt (isRepelling F.s F.t u v)) -
              2 * (∑ v : Fin (n + 1), bInt (isAttracting F.s F.t u v))) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          ring
      _ = (∑ u : Fin (n + 1), 2 * (∑ v : Fin (n + 1), bInt (isRepelling F.s F.t u v))) -
            (∑ u : Fin (n + 1), 2 * (∑ v : Fin (n + 1), bInt (isAttracting F.s F.t u v))) := by
          rw [Finset.sum_sub_distrib]
      _ = 2 * ((∑ u : Fin (n + 1), ∑ v : Fin (n + 1), bInt (isRepelling F.s F.t u v)) -
            (∑ u : Fin (n + 1), ∑ v : Fin (n + 1), bInt (isAttracting F.s F.t u v))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have hcountR : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      bInt (isRepelling F.s F.t u v)) = ((repellingCount F.s F.t : ℕ) : ℤ) :=
    sum_bInt_eq_count (fun u v => isRepelling F.s F.t u v)
  have hcountA : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      bInt (isAttracting F.s F.t u v)) = ((attractingCount F.s F.t : ℕ) : ℤ) :=
    sum_bInt_eq_count (fun u v => isAttracting F.s F.t u v)
  have hEq : 2 * (((repellingCount F.s F.t : ℕ) : ℤ) -
      ((attractingCount F.s F.t : ℕ) : ℤ)) = 2 * ((n : ℤ) + 1) := by
    rw [← hcountR, ← hcountA, ← hlin, ← hR, hL]
  have hZ : ((repellingCount F.s F.t : ℕ) : ℤ) =
      ((attractingCount F.s F.t + (n + 1) : ℕ) : ℤ) := by
    push_cast
    omega
  exact_mod_cast hZ


/-! ## Squares around a node and local domino pairings -/

def slotCell (n : ℕ) (u v : Fin (n + 1)) (slot : Fin 4) : Cell :=
  if slot = 0 then swneSq n u v.castSucc
  else if slot = 1 then swneSq n u v.succ
  else if slot = 2 then nwseSq n v u.castSucc
  else nwseSq n v u.succ

@[simp] lemma slotCell_zero (n : ℕ) (u v : Fin (n + 1)) :
    slotCell n u v 0 = swneSq n u v.castSucc := by
  simp [slotCell]

@[simp] lemma slotCell_one (n : ℕ) (u v : Fin (n + 1)) :
    slotCell n u v 1 = swneSq n u v.succ := by
  simp [slotCell]

@[simp] lemma slotCell_two (n : ℕ) (u v : Fin (n + 1)) :
    slotCell n u v 2 = nwseSq n v u.castSucc := by
  simp [slotCell]

@[simp] lemma slotCell_three (n : ℕ) (u v : Fin (n + 1)) :
    slotCell n u v 3 = nwseSq n v u.succ := by
  simp [slotCell]

lemma slotCell_coord0 (n : ℕ) (u v : Fin (n + 1)) :
    slotCell n u v 0 = ((u : ℤ) + (v : ℤ) - (n : ℤ) - 1, (v : ℤ) - (u : ℤ) - 1) := by
  rw [slotCell_zero]
  apply Prod.ext <;> simp [swneSq]

lemma slotCell_coord1 (n : ℕ) (u v : Fin (n + 1)) :
    slotCell n u v 1 = ((u : ℤ) + (v : ℤ) - (n : ℤ), (v : ℤ) - (u : ℤ)) := by
  rw [slotCell_one]
  apply Prod.ext <;> simp [swneSq] <;> ring

lemma slotCell_coord2 (n : ℕ) (u v : Fin (n + 1)) :
    slotCell n u v 2 = ((u : ℤ) + (v : ℤ) - (n : ℤ) - 1, (v : ℤ) - (u : ℤ)) := by
  rw [slotCell_two]
  apply Prod.ext <;> simp [nwseSq] <;> ring

lemma slotCell_coord3 (n : ℕ) (u v : Fin (n + 1)) :
    slotCell n u v 3 = ((u : ℤ) + (v : ℤ) - (n : ℤ), (v : ℤ) - (u : ℤ) - 1) := by
  rw [slotCell_three]
  apply Prod.ext <;> simp [nwseSq] <;> ring

lemma slotCell_mem_out (n : ℕ) (u v : Fin (n + 1)) (slot : Fin 4) :
    slotCell n u v slot ∈ aztecCells (n + 1) := by
  fin_cases slot
  · simpa [slotCell] using swneSq_mem n u v.castSucc
  · simpa [slotCell] using swneSq_mem n u v.succ
  · simpa [slotCell] using nwseSq_mem n v u.castSucc
  · simpa [slotCell] using nwseSq_mem n v u.succ

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

lemma slotCell_ne (n : ℕ) (u v : Fin (n + 1)) {i j : Fin 4} (hij : i ≠ j) :
    slotCell n u v i ≠ slotCell n u v j := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    try contradiction
  all_goals
    intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [slotCell_zero, slotCell_one, slotCell_two, slotCell_three,
      swneSq, nwseSq] at hx hy
    omega

private lemma gridAdj_symm {u v : Cell} (h : isGridAdj u v) : isGridAdj v u := by
  unfold isGridAdj at h ⊢
  have h1 : |v.1 - u.1| = |u.1 - v.1| := by
    rw [show v.1 - u.1 = -(u.1 - v.1) by ring, abs_neg]
  have h2 : |v.2 - u.2| = |u.2 - v.2| := by
    rw [show v.2 - u.2 = -(u.2 - v.2) by ring, abs_neg]
  rw [h1, h2]
  exact h

private lemma slotCell_adj_02 (n : ℕ) (u v : Fin (n + 1)) :
    isGridAdj (slotCell n u v 0) (slotCell n u v 2) := by
  rw [isGridAdj_iff]
  left
  constructor
  · rw [slotCell_coord0, slotCell_coord2]
  · rw [slotCell_coord0, slotCell_coord2]
    have h : ((v : ℤ) - (u : ℤ) - 1) - ((v : ℤ) - (u : ℤ)) = -1 := by ring
    rw [h]
    norm_num

private lemma slotCell_adj_03 (n : ℕ) (u v : Fin (n + 1)) :
    isGridAdj (slotCell n u v 0) (slotCell n u v 3) := by
  rw [isGridAdj_iff]
  right
  constructor
  · rw [slotCell_coord0, slotCell_coord3]
  · rw [slotCell_coord0, slotCell_coord3]
    have h : ((u : ℤ) + (v : ℤ) - (n : ℤ) - 1) -
        ((u : ℤ) + (v : ℤ) - (n : ℤ)) = -1 := by ring
    rw [h]
    norm_num

private lemma slotCell_adj_12 (n : ℕ) (u v : Fin (n + 1)) :
    isGridAdj (slotCell n u v 1) (slotCell n u v 2) := by
  rw [isGridAdj_iff]
  right
  constructor
  · rw [slotCell_coord1, slotCell_coord2]
  · rw [slotCell_coord1, slotCell_coord2]
    have h : ((u : ℤ) + (v : ℤ) - (n : ℤ)) -
        ((u : ℤ) + (v : ℤ) - (n : ℤ) - 1) = 1 := by ring
    rw [h]
    norm_num

private lemma slotCell_adj_13 (n : ℕ) (u v : Fin (n + 1)) :
    isGridAdj (slotCell n u v 1) (slotCell n u v 3) := by
  rw [isGridAdj_iff]
  left
  constructor
  · rw [slotCell_coord1, slotCell_coord3]
  · rw [slotCell_coord1, slotCell_coord3]
    have h : ((v : ℤ) - (u : ℤ)) - ((v : ℤ) - (u : ℤ) - 1) = 1 := by ring
    rw [h]
    norm_num

def isAdjSlot (i j : Fin 4) : Bool :=
  (decide (i.val < 2) && decide (2 ≤ j.val)) ||
    (decide (j.val < 2) && decide (2 ≤ i.val))

lemma slotCell_adj_of_isAdjSlot (n : ℕ) (u v : Fin (n + 1)) {i j : Fin 4}
    (h : isAdjSlot i j = true) :
    isGridAdj (slotCell n u v i) (slotCell n u v j) := by
  fin_cases i <;> fin_cases j <;> simp [isAdjSlot] at h
  all_goals try contradiction
  all_goals first
    | exact slotCell_adj_02 n u v
    | exact slotCell_adj_03 n u v
    | exact slotCell_adj_12 n u v
    | exact slotCell_adj_13 n u v
    | exact gridAdj_symm (slotCell_adj_02 n u v)
    | exact gridAdj_symm (slotCell_adj_03 n u v)
    | exact gridAdj_symm (slotCell_adj_12 n u v)
    | exact gridAdj_symm (slotCell_adj_13 n u v)

/-! ## Local arrow pairing functions -/

def awayBit (aSW aNE aNW aSE : Bool) (slot : Fin 4) : Bool :=
  if slot = 0 then !aSW
  else if slot = 1 then aNE
  else if slot = 2 then !aNW
  else aSE

def mateSlot (aSW aNE aNW aSE ch : Bool) (slot : Fin 4) : Fin 4 :=
  match aSW, aNE, aNW, aSE with
  | false, true, false, true =>
      if slot = 0 then (if ch then (3 : Fin 4) else 2)
      else if slot = 1 then (if ch then (2 : Fin 4) else 3)
      else if slot = 2 then (if ch then (1 : Fin 4) else 0)
      else (if ch then (0 : Fin 4) else 1)
  | true, true, true, true =>
      if slot = 0 then (0 : Fin 4)
      else if slot = 1 then (3 : Fin 4)
      else if slot = 2 then (2 : Fin 4) else 1
  | true, true, false, false =>
      if slot = 0 then (0 : Fin 4)
      else if slot = 1 then (2 : Fin 4)
      else if slot = 2 then (1 : Fin 4) else 3
  | false, false, true, true =>
      if slot = 0 then (3 : Fin 4)
      else if slot = 1 then (1 : Fin 4)
      else if slot = 2 then (2 : Fin 4) else 0
  | false, false, false, false =>
      if slot = 0 then (2 : Fin 4)
      else if slot = 1 then (1 : Fin 4)
      else if slot = 2 then (0 : Fin 4) else 3
  | _, _, _, _ => slot

private lemma mateSlot_spec :
    ∀ (aSW aNE aNW aSE ch : Bool),
      (attractB aSW aNE aNW aSE = true ∨ repelB aSW aNE aNW aSE = true ∨
        transientB aSW aNE aNW aSE = true) →
      ∀ (slot : Fin 4), awayBit aSW aNE aNW aSE slot = true →
        awayBit aSW aNE aNW aSE (mateSlot aSW aNE aNW aSE ch slot) = true ∧
          mateSlot aSW aNE aNW aSE ch (mateSlot aSW aNE aNW aSE ch slot) = slot ∧
          mateSlot aSW aNE aNW aSE ch slot ≠ slot ∧
          isAdjSlot slot (mateSlot aSW aNE aNW aSE ch slot) = true := by
  decide

abbrev RepellingNode {n : ℕ}
    (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool) :=
  {q : Fin (n + 1) × Fin (n + 1) // isRepelling s t q.1 q.2 = true}

def choiceAt {n : ℕ} (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool)
    (choice : RepellingNode s t → Bool) (u v : Fin (n + 1)) : Bool :=
  if h : isRepelling s t u v = true then choice ⟨(u, v), h⟩ else false

def mateCell {n : ℕ} (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool)
    (choice : RepellingNode s t → Bool)
    (u v : Fin (n + 1)) (slot : Fin 4) : Cell :=
  slotCell n u v (mateSlot (s u v.castSucc) (s u v.succ)
    (t v u.castSucc) (t v u.succ) (choiceAt s t choice u v) slot)

lemma slotCell_mem_in_of_away (n : ℕ)
    {s : Fin (n + 1) → Fin (n + 2) → Bool}
    {t : Fin (n + 1) → Fin (n + 2) → Bool}
    (bs0 : ∀ u, s u 0 = true) (bs1 : ∀ u, s u (Fin.last (n + 1)) = false)
    (bt0 : ∀ v, t v 0 = true) (bt1 : ∀ v, t v (Fin.last (n + 1)) = false)
    (u v : Fin (n + 1)) (slot : Fin 4)
    (haway : awayBit (s u v.castSucc) (s u v.succ)
      (t v u.castSucc) (t v u.succ) slot = true) :
    slotCell n u v slot ∈ aztecCells n := by
  fin_cases slot
  · change slotCell n u v 0 ∈ aztecCells n
    rw [slotCell_zero, swneSq_mem_inner_iff]
    change 1 ≤ v.val ∧ v.val ≤ n
    have hs : s u v.castSucc = false := by
      cases hb : s u v.castSucc <;> simp_all [awayBit]
    constructor
    · by_contra h
      have hv0 : v.val = 0 := by omega
      have hvc : (v.castSucc : Fin (n + 2)) = 0 := by
        apply Fin.ext
        simp [hv0]
      rw [hvc, bs0 u] at hs
      simp at hs
    · have := v.isLt
      omega
  · change slotCell n u v 1 ∈ aztecCells n
    rw [slotCell_one, swneSq_mem_inner_iff]
    change 1 ≤ v.val + 1 ∧ v.val + 1 ≤ n
    have hs : s u v.succ = true := by
      cases hb : s u v.succ <;> simp_all [awayBit]
    have hsv : (v.succ : Fin (n + 2)).val = v.val + 1 := by
      simp [Fin.val_succ]
    constructor
    · omega
    · by_contra h
      have hveq : (v.succ : Fin (n + 2)).val = n + 1 := by
        have := v.isLt
        omega
      have hvc : (v.succ : Fin (n + 2)) = Fin.last (n + 1) := by
        apply Fin.ext
        simpa using hveq
      rw [hvc, bs1 u] at hs
      simp at hs
  · change slotCell n u v 2 ∈ aztecCells n
    rw [slotCell_two, nwseSq_mem_inner_iff]
    change 1 ≤ u.val ∧ u.val ≤ n
    have ht : t v u.castSucc = false := by
      cases hb : t v u.castSucc <;> simp_all [awayBit]
    constructor
    · by_contra h
      have hu0 : u.val = 0 := by omega
      have huc : (u.castSucc : Fin (n + 2)) = 0 := by
        apply Fin.ext
        simp [hu0]
      rw [huc, bt0 v] at ht
      simp at ht
    · have := u.isLt
      omega
  · change slotCell n u v 3 ∈ aztecCells n
    rw [slotCell_three, nwseSq_mem_inner_iff]
    change 1 ≤ u.val + 1 ∧ u.val + 1 ≤ n
    have ht : t v u.succ = true := by
      cases hb : t v u.succ <;> simp_all [awayBit]
    have hsu : (u.succ : Fin (n + 2)).val = u.val + 1 := by
      simp [Fin.val_succ]
    constructor
    · omega
    · by_contra h
      have hueq : (u.succ : Fin (n + 2)).val = n + 1 := by
        have := u.isLt
        omega
      have huc : (u.succ : Fin (n + 2)) = Fin.last (n + 1) := by
        apply Fin.ext
        simpa using hueq
      rw [huc, bt1 v] at ht
      simp at ht

/-! ## Recovering a tiling from a decorated field -/

private def finPred {n : ℕ} (v : Fin (n + 2)) (hv : 0 < v.val) : Fin (n + 1) :=
  ⟨v.val - 1, by omega⟩

private def finCastLE {n : ℕ} (v : Fin (n + 2)) (hv : v.val ≤ n) : Fin (n + 1) :=
  ⟨v.val, by omega⟩

private lemma finPred_succ {n : ℕ} (v : Fin (n + 1)) :
    finPred v.succ (by simp) = v := by
  apply Fin.ext
  simp [finPred]

private lemma finPred_castSucc {n : ℕ} (v : Fin (n + 1)) :
    finPred v.succ (by simp) = v := finPred_succ v

private lemma finCastLE_castSucc {n : ℕ} (v : Fin (n + 1)) :
    finCastLE v.castSucc (by
      have hval : ((v.castSucc : Fin (n + 2))).val = v.val := rfl
      have := v.isLt
      omega) = v := by
  apply Fin.ext
  simp [finCastLE]

noncomputable def swneRepOf (n : ℕ) (c : Cell) :
    Option (Fin (n + 1) × Fin (n + 2)) :=
  if h : ∃ q : Fin (n + 1) × Fin (n + 2), swneSq n q.1 q.2 = c then
    some (Classical.choose h)
  else none

noncomputable def nwseRepOf (n : ℕ) (c : Cell) :
    Option (Fin (n + 1) × Fin (n + 2)) :=
  if h : ∃ q : Fin (n + 1) × Fin (n + 2), nwseSq n q.1 q.2 = c then
    some (Classical.choose h)
  else none

private lemma swneRepOf_eq_some_of {n : ℕ} {u : Fin (n + 1)} {v : Fin (n + 2)}
    {c : Cell} (h : swneSq n u v = c) :
    swneRepOf n c = some (u, v) := by
  unfold swneRepOf
  have hex : ∃ q : Fin (n + 1) × Fin (n + 2), swneSq n q.1 q.2 = c :=
    ⟨(u, v), h⟩
  rw [dif_pos hex]
  congr 1
  have hspec := Classical.choose_spec hex
  have hinj := swneSq_inj (hspec.trans h.symm)
  exact Prod.ext hinj.1 hinj.2

private lemma nwseRepOf_eq_some_of {n : ℕ} {v : Fin (n + 1)} {u : Fin (n + 2)}
    {c : Cell} (h : nwseSq n v u = c) :
    nwseRepOf n c = some (v, u) := by
  unfold nwseRepOf
  have hex : ∃ q : Fin (n + 1) × Fin (n + 2), nwseSq n q.1 q.2 = c :=
    ⟨(v, u), h⟩
  rw [dif_pos hex]
  congr 1
  have hspec := Classical.choose_spec hex
  have hinj := nwseSq_inj (hspec.trans h.symm)
  exact Prod.ext hinj.1 hinj.2

private lemma swneRepOf_eq_none_of_nwse {n : ℕ} {v : Fin (n + 1)}
    {u : Fin (n + 2)} {c : Cell} (h : nwseSq n v u = c) :
    swneRepOf n c = none := by
  unfold swneRepOf
  have hnot : ¬ ∃ q : Fin (n + 1) × Fin (n + 2), swneSq n q.1 q.2 = c := by
    rintro ⟨q, hq⟩
    exact swneSq_ne_nwse q.1 q.2 v u (hq.trans h.symm)
  rw [dif_neg hnot]

noncomputable def rawPartner (n : ℕ)
    (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool)
    (choice : RepellingNode s t → Bool) (c : Cell) : Cell :=
  match swneRepOf n c with
  | some q =>
      if s q.1 q.2 then
        if hv : 0 < q.2.val then
          mateCell s t choice q.1 (finPred q.2 hv) 1
        else c
      else
        if hv : q.2.val ≤ n then
          mateCell s t choice q.1 (finCastLE q.2 hv) 0
        else c
  | none =>
      match nwseRepOf n c with
      | some q =>
          if t q.1 q.2 then
            if hu : 0 < q.2.val then
              mateCell s t choice (finPred q.2 hu) q.1 3
            else c
          else
            if hu : q.2.val ≤ n then
              mateCell s t choice (finCastLE q.2 hu) q.1 2
            else c
      | none => c

private lemma rawPartner_slot0 {n : ℕ} {s : Fin (n + 1) → Fin (n + 2) → Bool}
    {t : Fin (n + 1) → Fin (n + 2) → Bool}
    {choice : RepellingNode s t → Bool}
    (u v : Fin (n + 1)) (hs : s u v.castSucc = false) :
    rawPartner n s t choice (slotCell n u v 0) =
      mateCell s t choice u v 0 := by
  have hrep : swneRepOf n (swneSq n u v.castSucc) = some (u, v.castSucc) :=
    swneRepOf_eq_some_of (u := u) (v := v.castSucc) rfl
  have hlt : v.val ≤ n := by
    have := v.isLt
    omega
  have hcast : finCastLE (v.castSucc : Fin (n + 2)) hlt = v := by
    apply Fin.ext
    simp [finCastLE]
  have hraw : rawPartner n s t choice (slotCell n u v 0) =
      mateCell s t choice u (finCastLE (v.castSucc : Fin (n + 2)) hlt) 0 := by
    simp [rawPartner, hrep, hs, dif_pos hlt]
  rw [hraw, hcast]

private lemma rawPartner_slot1 {n : ℕ} {s : Fin (n + 1) → Fin (n + 2) → Bool}
    {t : Fin (n + 1) → Fin (n + 2) → Bool}
    {choice : RepellingNode s t → Bool}
    (u v : Fin (n + 1)) (hs : s u v.succ = true) :
    rawPartner n s t choice (slotCell n u v 1) =
      mateCell s t choice u v 1 := by
  have hrep : swneRepOf n (swneSq n u v.succ) = some (u, v.succ) :=
    swneRepOf_eq_some_of (u := u) (v := v.succ) rfl
  have hpos : 0 < ((v.succ : Fin (n + 2))).val := by simp
  have hpred : finPred (v.succ : Fin (n + 2)) hpos = v := finPred_succ v
  have hraw : rawPartner n s t choice (slotCell n u v 1) =
      mateCell s t choice u (finPred (v.succ : Fin (n + 2)) hpos) 1 := by
    simp [rawPartner, hrep, hs, dif_pos hpos]
  rw [hraw, hpred]

private lemma rawPartner_slot2 {n : ℕ} {s : Fin (n + 1) → Fin (n + 2) → Bool}
    {t : Fin (n + 1) → Fin (n + 2) → Bool}
    {choice : RepellingNode s t → Bool}
    (u v : Fin (n + 1)) (ht : t v u.castSucc = false) :
    rawPartner n s t choice (slotCell n u v 2) =
      mateCell s t choice u v 2 := by
  have hnone : swneRepOf n (nwseSq n v u.castSucc) = none :=
    swneRepOf_eq_none_of_nwse (v := v) (u := u.castSucc) rfl
  have hrep : nwseRepOf n (nwseSq n v u.castSucc) = some (v, u.castSucc) :=
    nwseRepOf_eq_some_of (v := v) (u := u.castSucc) rfl
  have hlt : u.val ≤ n := by
    have := u.isLt
    omega
  have hcast : finCastLE (u.castSucc : Fin (n + 2)) hlt = u := by
    apply Fin.ext
    simp [finCastLE]
  have hraw : rawPartner n s t choice (slotCell n u v 2) =
      mateCell s t choice (finCastLE (u.castSucc : Fin (n + 2)) hlt) v 2 := by
    simp [rawPartner, hnone, hrep, ht, dif_pos hlt]
  rw [hraw, hcast]

private lemma rawPartner_slot3 {n : ℕ} {s : Fin (n + 1) → Fin (n + 2) → Bool}
    {t : Fin (n + 1) → Fin (n + 2) → Bool}
    {choice : RepellingNode s t → Bool}
    (u v : Fin (n + 1)) (ht : t v u.succ = true) :
    rawPartner n s t choice (slotCell n u v 3) =
      mateCell s t choice u v 3 := by
  have hnone : swneRepOf n (nwseSq n v u.succ) = none :=
    swneRepOf_eq_none_of_nwse (v := v) (u := u.succ) rfl
  have hrep : nwseRepOf n (nwseSq n v u.succ) = some (v, u.succ) :=
    nwseRepOf_eq_some_of (v := v) (u := u.succ) rfl
  have hpos : 0 < ((u.succ : Fin (n + 2))).val := by simp
  have hpred : finPred (u.succ : Fin (n + 2)) hpos = u := finPred_succ u
  have hraw : rawPartner n s t choice (slotCell n u v 3) =
      mateCell s t choice (finPred (u.succ : Fin (n + 2)) hpos) v 3 := by
    simp [rawPartner, hnone, hrep, ht, dif_pos hpos]
  rw [hraw, hpred]

private lemma rawPartner_slotCell_of_away {n : ℕ} {s : Fin (n + 1) → Fin (n + 2) → Bool}
    {t : Fin (n + 1) → Fin (n + 2) → Bool}
    {choice : RepellingNode s t → Bool}
    (u v : Fin (n + 1)) (slot : Fin 4)
    (haway : awayBit (s u v.castSucc) (s u v.succ)
      (t v u.castSucc) (t v u.succ) slot = true) :
    rawPartner n s t choice (slotCell n u v slot) =
      mateCell s t choice u v slot := by
  fin_cases slot
  · have hs : s u v.castSucc = false := by
      cases hb : s u v.castSucc <;> simp_all [awayBit]
    exact rawPartner_slot0 u v hs
  · have hs : s u v.succ = true := by
      cases hb : s u v.succ <;> simp_all [awayBit]
    exact rawPartner_slot1 u v hs
  · have ht : t v u.castSucc = false := by
      cases hb : t v u.castSucc <;> simp_all [awayBit]
    exact rawPartner_slot2 u v ht
  · have ht : t v u.succ = true := by
      cases hb : t v u.succ <;> simp_all [awayBit]
    exact rawPartner_slot3 u v ht

private lemma rawPartner_slotCell_involutive {n : ℕ} {s : Fin (n + 1) → Fin (n + 2) → Bool}
    {t : Fin (n + 1) → Fin (n + 2) → Bool}
    {choice : RepellingNode s t → Bool}
    (hcond : ∀ u v, arrowCond s t u v)
    (u v : Fin (n + 1)) (slot : Fin 4)
    (haway : awayBit (s u v.castSucc) (s u v.succ)
      (t v u.castSucc) (t v u.succ) slot = true) :
    rawPartner n s t choice (mateCell s t choice u v slot) = slotCell n u v slot := by
  have hcond' : attractB (s u v.castSucc) (s u v.succ)
      (t v u.castSucc) (t v u.succ) = true ∨
      repelB (s u v.castSucc) (s u v.succ) (t v u.castSucc) (t v u.succ) = true ∨
      transientB (s u v.castSucc) (s u v.succ)
        (t v u.castSucc) (t v u.succ) = true := by
    simpa [arrowCond, isAttracting, isRepelling, isTransient] using hcond u v
  have hspec := mateSlot_spec (s u v.castSucc) (s u v.succ)
    (t v u.castSucc) (t v u.succ) (choiceAt s t choice u v) hcond' slot haway
  obtain ⟨haway', hinv, -, -⟩ := hspec
  have hmate : mateCell s t choice u v slot =
      slotCell n u v (mateSlot (s u v.castSucc) (s u v.succ)
        (t v u.castSucc) (t v u.succ) (choiceAt s t choice u v) slot) := rfl
  rw [hmate]
  rw [rawPartner_slotCell_of_away u v
    (mateSlot (s u v.castSucc) (s u v.succ)
      (t v u.castSucc) (t v u.succ) (choiceAt s t choice u v) slot) haway']
  simp only [mateCell]
  rw [hinv]


/-! ## Geometry of adjacent cells and local edge decisions -/

private lemma adjacent_cases {c p : Cell} (h : isGridAdj c p) :
    (p.1 = c.1 ∧ p.2 = c.2 + 1) ∨ (p.1 = c.1 ∧ p.2 = c.2 - 1) ∨
    (p.1 = c.1 + 1 ∧ p.2 = c.2) ∨ (p.1 = c.1 - 1 ∧ p.2 = c.2) := by
  rw [isGridAdj_iff] at h
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rcases abs_eq_one_cases hy with hd | hd
    · right; left; constructor <;> omega
    · left; constructor <;> omega
  · rcases abs_eq_one_cases hx with hd | hd
    · right; right; right; constructor <;> omega
    · right; right; left; constructor <;> omega

private lemma bool_not_decide (p : Prop) [Decidable p] :
    (!decide p) = decide (¬p) := by
  by_cases h : p <;> simp [h]

private lemma decide_or_decide (p q : Prop) [Decidable p] [Decidable q] :
    (decide p || decide q) = decide (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma bool_eq_of_decide_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · have hq : q := h.mp hp
    rw [decide_eq_true hp, decide_eq_true hq]
  · have hq : ¬q := fun hq => hp (h.mpr hq)
    rw [decide_eq_false hp, decide_eq_false hq]

private lemma away0_eq_east_north {c p : Cell} (h : isGridAdj c p) :
    (!decide (p.1 < c.1 ∨ p.2 < c.2)) =
      (decide (p = (c.1, c.2 + 1)) || decide (p = (c.1 + 1, c.2))) := by
  rw [bool_not_decide, decide_or_decide]
  apply bool_eq_of_decide_iff
  rcases adjacent_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro _; left; apply Prod.ext <;> omega
    · intro _ hh; exfalso; rcases hh with hh | hh <;> omega
  · constructor
    · intro hh; exfalso; apply hh; right; omega
    · intro hq; exfalso; rcases hq with hq | hq <;>
        (have := congrArg Prod.snd hq; omega)
  · constructor
    · intro _; right; apply Prod.ext <;> omega
    · intro _ hh; exfalso; rcases hh with hh | hh <;> omega
  · constructor
    · intro hh; exfalso; apply hh; left; omega
    · intro hq; exfalso; rcases hq with hq | hq <;>
        (have := congrArg Prod.fst hq; omega)

private lemma lt_eq_west_south {c p : Cell} (h : isGridAdj c p) :
    decide (p.1 < c.1 ∨ p.2 < c.2) =
      (decide (p = (c.1 - 1, c.2)) || decide (p = (c.1, c.2 - 1))) := by
  rw [decide_or_decide]
  apply bool_eq_of_decide_iff
  rcases adjacent_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro hh; exfalso; rcases hh with hh | hh <;> omega
    · intro hq; exfalso; rcases hq with hq | hq <;>
        (have := congrArg Prod.snd hq; omega)
  · constructor
    · intro _; right; apply Prod.ext <;> omega
    · intro hq; rcases hq with hq | hq
      · exfalso; have := congrArg Prod.snd hq; omega
      · right; omega
  · constructor
    · intro hh; exfalso; rcases hh with hh | hh <;> omega
    · intro hq; exfalso; rcases hq with hq | hq
      · have := congrArg Prod.fst hq; omega
      · have := congrArg Prod.snd hq; omega
  · constructor
    · intro _; left; apply Prod.ext <;> omega
    · intro hq; rcases hq with hq | hq
      · left; omega
      · exfalso; have := congrArg Prod.fst hq; omega

private lemma not_west_north_eq_east_south {c p : Cell} (h : isGridAdj c p) :
    (!decide (p.1 < c.1 ∨ c.2 < p.2)) =
      (decide (p = (c.1 + 1, c.2)) || decide (p = (c.1, c.2 - 1))) := by
  rw [bool_not_decide, decide_or_decide]
  apply bool_eq_of_decide_iff
  rcases adjacent_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro hh; exfalso; apply hh; right; omega
    · intro hq; exfalso; rcases hq with hq | hq <;>
        (have := congrArg Prod.snd hq; omega)
  · constructor
    · intro _; right; apply Prod.ext <;> omega
    · intro hq hh; exfalso; rcases hh with hh | hh <;> omega
  · constructor
    · intro _; left; apply Prod.ext <;> omega
    · intro hq hh; exfalso; rcases hh with hh | hh
      · omega
      · omega
  · constructor
    · intro hh; exfalso; apply hh; left; omega
    · intro hq; exfalso; rcases hq with hq | hq
      · have := congrArg Prod.fst hq; omega
      · have := congrArg Prod.fst hq; omega

private lemma west_north_eq_west_north {c p : Cell} (h : isGridAdj c p) :
    decide (p.1 < c.1 ∨ c.2 < p.2) =
      (decide (p = (c.1 - 1, c.2)) || decide (p = (c.1, c.2 + 1))) := by
  rw [decide_or_decide]
  apply bool_eq_of_decide_iff
  rcases adjacent_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro _; right; apply Prod.ext <;> omega
    · intro hq; rcases hq with hq | hq
      · exfalso; have := congrArg Prod.snd hq; omega
      · right; omega
  · constructor
    · intro hh; exfalso; rcases hh with hh | hh <;> omega
    · intro hq; exfalso; rcases hq with hq | hq <;>
        (have := congrArg Prod.snd hq; omega)
  · constructor
    · intro hh; exfalso; rcases hh with hh | hh <;> omega
    · intro hq; exfalso; rcases hq with hq | hq <;>
        (have := congrArg Prod.fst hq; omega)
  · constructor
    · intro _; left; apply Prod.ext <;> omega
    · intro hq; rcases hq with hq | hq
      · left; omega
      · exfalso; have := congrArg Prod.fst hq; omega

/-! ## Boundary direction constraints -/

private lemma swneSq_zero_adj_bound (n : ℕ) (u : Fin (n + 1)) {p : Cell}
    (hp : p ∈ aztecCells (n + 1)) (hadj : isGridAdj (swneSq n u 0) p) :
    ¬(p.1 < (swneSq n u 0).1 ∨ p.2 < (swneSq n u 0).2) := by
  intro hlt
  rw [mem_aztecCells_iff] at hp
  push_cast at hp
  have hu0 : (0 : ℤ) ≤ (u : ℤ) := fin_nonneg u
  have hu1 : (u : ℤ) < (n : ℤ) + 1 := fin_lt_int u
  have hc1 : (swneSq n u 0).1 = (u : ℤ) - (n : ℤ) - 1 := by
    simp [swneSq]
  have hc2 : (swneSq n u 0).2 = -(u : ℤ) - 1 := by
    simp [swneSq]
  rcases adjacent_cases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · have hn1 : 2 * p.1 + 1 < 0 := by omega
    have hn2 : 2 * p.2 + 1 < 0 := by omega
    rw [abs_of_neg hn1, abs_of_neg hn2] at hp
    omega
  · omega
  · have hn1 : 2 * p.1 + 1 < 0 := by omega
    have hn2 : 2 * p.2 + 1 < 0 := by omega
    rw [abs_of_neg hn1, abs_of_neg hn2] at hp
    omega

private lemma swneSq_last_adj_bound (n : ℕ) (u : Fin (n + 1)) {p : Cell}
    (hp : p ∈ aztecCells (n + 1))
    (hadj : isGridAdj (swneSq n u (Fin.last (n + 1))) p) :
    p.1 < (swneSq n u (Fin.last (n + 1))).1 ∨
      p.2 < (swneSq n u (Fin.last (n + 1))).2 := by
  rw [mem_aztecCells_iff] at hp
  push_cast at hp
  have hu0 : (0 : ℤ) ≤ (u : ℤ) := fin_nonneg u
  have hu1 : (u : ℤ) < (n : ℤ) + 1 := fin_lt_int u
  have hlastval : ((Fin.last (n + 1) : Fin (n + 2)) : ℤ) = (n : ℤ) + 1 := by
    simp [Fin.last]
  have hc1 : (swneSq n u (Fin.last (n + 1))).1 = (u : ℤ) := by
    simp [swneSq, hlastval]
    ring
  have hc2 : (swneSq n u (Fin.last (n + 1))).2 = (n : ℤ) - (u : ℤ) := by
    simp [swneSq, hlastval]
    ring
  rcases adjacent_cases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    have hp1 : 0 < 2 * p.1 + 1 := by omega
    have hp2 : 0 < 2 * p.2 + 1 := by omega
    rw [abs_of_pos hp1, abs_of_pos hp2] at hp
    omega
  · right; omega
  · exfalso
    have hp1 : 0 < 2 * p.1 + 1 := by omega
    have hp2 : 0 < 2 * p.2 + 1 := by omega
    rw [abs_of_pos hp1, abs_of_pos hp2] at hp
    omega
  · left; omega

private lemma nwseSq_zero_adj_bound (n : ℕ) (v : Fin (n + 1)) {p : Cell}
    (hp : p ∈ aztecCells (n + 1)) (hadj : isGridAdj (nwseSq n v 0) p) :
    ¬(p.1 < (nwseSq n v 0).1 ∨ (nwseSq n v 0).2 < p.2) := by
  intro hlt
  rw [mem_aztecCells_iff] at hp
  push_cast at hp
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := fin_nonneg v
  have hv1 : (v : ℤ) < (n : ℤ) + 1 := fin_lt_int v
  have hc1 : (nwseSq n v 0).1 = (v : ℤ) - (n : ℤ) - 1 := by
    simp [nwseSq]
  have hc2 : (nwseSq n v 0).2 = (v : ℤ) := by
    simp [nwseSq]
  rcases adjacent_cases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hn1 : 2 * p.1 + 1 < 0 := by omega
    have hp2 : 0 < 2 * p.2 + 1 := by omega
    rw [abs_of_neg hn1, abs_of_pos hp2] at hp
    omega
  · omega
  · omega
  · have hn1 : 2 * p.1 + 1 < 0 := by omega
    have hp2 : 0 < 2 * p.2 + 1 := by omega
    rw [abs_of_neg hn1, abs_of_pos hp2] at hp
    omega

private lemma nwseSq_last_adj_bound (n : ℕ) (v : Fin (n + 1)) {p : Cell}
    (hp : p ∈ aztecCells (n + 1))
    (hadj : isGridAdj (nwseSq n v (Fin.last (n + 1))) p) :
    p.1 < (nwseSq n v (Fin.last (n + 1))).1 ∨
      (nwseSq n v (Fin.last (n + 1))).2 < p.2 := by
  rw [mem_aztecCells_iff] at hp
  push_cast at hp
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := fin_nonneg v
  have hv1 : (v : ℤ) < (n : ℤ) + 1 := fin_lt_int v
  have hlastval : ((Fin.last (n + 1) : Fin (n + 2)) : ℤ) = (n : ℤ) + 1 := by
    simp [Fin.last]
  have hc1 : (nwseSq n v (Fin.last (n + 1))).1 = (v : ℤ) := by
    simp [nwseSq, hlastval]
    ring
  have hc2 : (nwseSq n v (Fin.last (n + 1))).2 = (v : ℤ) - (n : ℤ) - 1 := by
    simp [nwseSq, hlastval]
    ring
  rcases adjacent_cases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; omega
  · exfalso
    have hp1 : 0 < 2 * p.1 + 1 := by omega
    have hn2 : 2 * p.2 + 1 < 0 := by omega
    rw [abs_of_pos hp1, abs_of_neg hn2] at hp
    omega
  · exfalso
    have hp1 : 0 < 2 * p.1 + 1 := by omega
    have hn2 : 2 * p.2 + 1 < 0 := by omega
    rw [abs_of_pos hp1, abs_of_neg hn2] at hp
    omega
  · left; omega


/-! ## Forward map: tiling to arrow field -/

private lemma arrowCond_of_edges :
    ∀ (aSW aNE aNW aSE e02 e03 e12 e13 : Bool),
      (!aSW) = (e02 || e03) →
      aNE = (e12 || e13) →
      (!aNW) = (e02 || e12) →
      aSE = (e03 || e13) →
      (e02 && e03) = false →
      (e12 && e13) = false →
      (e02 && e12) = false →
      (e03 && e13) = false →
      attractB aSW aNE aNW aSE = true ∨ repelB aSW aNE aNW aSE = true ∨
        transientB aSW aNE aNW aSE = true := by
  decide

noncomputable def outS (n : ℕ) (T : DominoTiling (n + 1))
    (u : Fin (n + 1)) (v : Fin (n + 2)) : Bool :=
  let c := swneSq n u v
  decide ((T.partner c).1 < c.1 ∨ (T.partner c).2 < c.2)

noncomputable def outT (n : ℕ) (T : DominoTiling (n + 1))
    (v : Fin (n + 1)) (u : Fin (n + 2)) : Bool :=
  let c := nwseSq n v u
  decide ((T.partner c).1 < c.1 ∨ c.2 < (T.partner c).2)

noncomputable def inS (n : ℕ) (T : DominoTiling n)
    (u : Fin (n + 1)) (v : Fin (n + 2)) : Bool :=
  let c := swneSq n u v
  if h : c ∈ aztecCells n then
    decide ((T.partner c).1 < c.1 ∨ (T.partner c).2 < c.2)
  else if v.val = 0 then true else false

noncomputable def inT (n : ℕ) (T : DominoTiling n)
    (v : Fin (n + 1)) (u : Fin (n + 2)) : Bool :=
  let c := nwseSq n v u
  if h : c ∈ aztecCells n then
    decide ((T.partner c).1 < c.1 ∨ c.2 < (T.partner c).2)
  else if u.val = 0 then true else false

private lemma outS_bdry0 (n : ℕ) (T : DominoTiling (n + 1)) (u : Fin (n + 1)) :
    outS n T u 0 = false := by
  have hc : swneSq n u 0 ∈ aztecCells (n + 1) := swneSq_mem n u 0
  have hmem : T.partner (swneSq n u 0) ∈ aztecCells (n + 1) :=
    T.mem_inside _ hc
  have hadj : isGridAdj (swneSq n u 0) (T.partner (swneSq n u 0)) :=
    T.adj_inside _ hc
  have hnot := swneSq_zero_adj_bound n u hmem hadj
  simp only [outS]
  exact decide_eq_false hnot

private lemma outS_bdry1 (n : ℕ) (T : DominoTiling (n + 1)) (u : Fin (n + 1)) :
    outS n T u (Fin.last (n + 1)) = true := by
  have hc : swneSq n u (Fin.last (n + 1)) ∈ aztecCells (n + 1) :=
    swneSq_mem n u (Fin.last (n + 1))
  have hmem : T.partner (swneSq n u (Fin.last (n + 1))) ∈ aztecCells (n + 1) :=
    T.mem_inside _ hc
  have hadj : isGridAdj (swneSq n u (Fin.last (n + 1)))
      (T.partner (swneSq n u (Fin.last (n + 1)))) := T.adj_inside _ hc
  have hdir := swneSq_last_adj_bound n u hmem hadj
  simp only [outS]
  exact decide_eq_true hdir

private lemma outT_bdry0 (n : ℕ) (T : DominoTiling (n + 1)) (v : Fin (n + 1)) :
    outT n T v 0 = false := by
  have hc : nwseSq n v 0 ∈ aztecCells (n + 1) := nwseSq_mem n v 0
  have hmem : T.partner (nwseSq n v 0) ∈ aztecCells (n + 1) :=
    T.mem_inside _ hc
  have hadj : isGridAdj (nwseSq n v 0) (T.partner (nwseSq n v 0)) :=
    T.adj_inside _ hc
  have hnot := nwseSq_zero_adj_bound n v hmem hadj
  simp only [outT]
  exact decide_eq_false hnot

private lemma outT_bdry1 (n : ℕ) (T : DominoTiling (n + 1)) (v : Fin (n + 1)) :
    outT n T v (Fin.last (n + 1)) = true := by
  have hc : nwseSq n v (Fin.last (n + 1)) ∈ aztecCells (n + 1) :=
    nwseSq_mem n v (Fin.last (n + 1))
  have hmem : T.partner (nwseSq n v (Fin.last (n + 1))) ∈ aztecCells (n + 1) :=
    T.mem_inside _ hc
  have hadj : isGridAdj (nwseSq n v (Fin.last (n + 1)))
      (T.partner (nwseSq n v (Fin.last (n + 1)))) := T.adj_inside _ hc
  have hdir := nwseSq_last_adj_bound n v hmem hadj
  simp only [outT]
  exact decide_eq_true hdir

private lemma inS_bdry0 (n : ℕ) (T : DominoTiling n) (u : Fin (n + 1)) :
    inS n T u 0 = true := by
  have hnot : swneSq n u 0 ∉ aztecCells n := by
    intro h
    rw [swneSq_mem_inner_iff] at h
    simp at h
  simp [inS, hnot]

private lemma inS_bdry1 (n : ℕ) (T : DominoTiling n) (u : Fin (n + 1)) :
    inS n T u (Fin.last (n + 1)) = false := by
  have hnot : swneSq n u (Fin.last (n + 1)) ∉ aztecCells n := by
    intro h
    rw [swneSq_mem_inner_iff] at h
    have hv : ((Fin.last (n + 1) : Fin (n + 2))).val = n + 1 := by simp [Fin.last]
    rw [hv] at h
    omega
  have hvne : ((Fin.last (n + 1) : Fin (n + 2))).val ≠ 0 := by
    have hv : ((Fin.last (n + 1) : Fin (n + 2))).val = n + 1 := by simp [Fin.last]
    omega
  simp [inS, hnot, hvne]

private lemma inT_bdry0 (n : ℕ) (T : DominoTiling n) (v : Fin (n + 1)) :
    inT n T v 0 = true := by
  have hnot : nwseSq n v 0 ∉ aztecCells n := by
    intro h
    rw [nwseSq_mem_inner_iff] at h
    simp at h
  simp [inT, hnot]

private lemma inT_bdry1 (n : ℕ) (T : DominoTiling n) (v : Fin (n + 1)) :
    inT n T v (Fin.last (n + 1)) = false := by
  have hnot : nwseSq n v (Fin.last (n + 1)) ∉ aztecCells n := by
    intro h
    rw [nwseSq_mem_inner_iff] at h
    have hu : ((Fin.last (n + 1) : Fin (n + 2))).val = n + 1 := by simp [Fin.last]
    rw [hu] at h
    omega
  have hune : ((Fin.last (n + 1) : Fin (n + 2))).val ≠ 0 := by
    have hu : ((Fin.last (n + 1) : Fin (n + 2))).val = n + 1 := by simp [Fin.last]
    omega
  simp [inT, hnot, hune]

/-! ## Edge indicators and their symmetry -/

noncomputable def edge02 {k : ℕ} (n : ℕ) (T : DominoTiling k)
    (u v : Fin (n + 1)) : Bool :=
  decide (T.partner (slotCell n u v 0) = slotCell n u v 2)

noncomputable def edge03 {k : ℕ} (n : ℕ) (T : DominoTiling k)
    (u v : Fin (n + 1)) : Bool :=
  decide (T.partner (slotCell n u v 0) = slotCell n u v 3)

noncomputable def edge12 {k : ℕ} (n : ℕ) (T : DominoTiling k)
    (u v : Fin (n + 1)) : Bool :=
  decide (T.partner (slotCell n u v 1) = slotCell n u v 2)

noncomputable def edge13 {k : ℕ} (n : ℕ) (T : DominoTiling k)
    (u v : Fin (n + 1)) : Bool :=
  decide (T.partner (slotCell n u v 1) = slotCell n u v 3)

private lemma partner_decide_comm {k : ℕ} (T : DominoTiling k) (a b : Cell) :
    decide (T.partner a = b) = decide (T.partner b = a) := by
  by_cases h : T.partner a = b
  · have h2 : T.partner b = a := by
      rw [← h]
      exact T.involutive a
    rw [decide_eq_true h, decide_eq_true h2]
  · have h2 : ¬(T.partner b = a) := by
      intro hba
      apply h
      have hinv := T.involutive b
      rw [hba] at hinv
      exact hinv
    rw [decide_eq_false h, decide_eq_false h2]

private lemma edge_constraints {k : ℕ} (n : ℕ) (T : DominoTiling k)
    (u v : Fin (n + 1)) :
    (edge02 n T u v && edge03 n T u v) = false ∧
    (edge12 n T u v && edge13 n T u v) = false ∧
    (edge02 n T u v && edge12 n T u v) = false ∧
    (edge03 n T u v && edge13 n T u v) = false := by
  have h01 : slotCell n u v 0 ≠ slotCell n u v 1 := slotCell_ne n u v (by decide)
  have h23 : slotCell n u v 2 ≠ slotCell n u v 3 := slotCell_ne n u v (by decide)
  constructor
  · unfold edge02 edge03
    by_cases h : T.partner (slotCell n u v 0) = slotCell n u v 2
    · have hnot : T.partner (slotCell n u v 0) ≠ slotCell n u v 3 := by
        rw [h]; exact h23
      rw [decide_eq_true h, decide_eq_false hnot]
      rfl
    · rw [decide_eq_false h]
      rfl
  constructor
  · unfold edge12 edge13
    by_cases h : T.partner (slotCell n u v 1) = slotCell n u v 2
    · have hnot : T.partner (slotCell n u v 1) ≠ slotCell n u v 3 := by
        rw [h]; exact h23
      rw [decide_eq_true h, decide_eq_false hnot]
      rfl
    · rw [decide_eq_false h]
      rfl
  constructor
  · unfold edge02 edge12
    by_cases h0 : T.partner (slotCell n u v 0) = slotCell n u v 2
    · by_cases h1 : T.partner (slotCell n u v 1) = slotCell n u v 2
      · exfalso
        have h1' : T.partner (slotCell n u v 2) = slotCell n u v 1 := by
          rw [← h1]
          exact T.involutive (slotCell n u v 1)
        have heq : slotCell n u v 0 = slotCell n u v 1 := by
          calc slotCell n u v 0
              = T.partner (T.partner (slotCell n u v 0)) :=
                (T.involutive (slotCell n u v 0)).symm
            _ = T.partner (slotCell n u v 2) := by rw [h0]
            _ = slotCell n u v 1 := h1'
        exact h01 heq
      · rw [decide_eq_true h0, decide_eq_false h1]
        rfl
    · rw [decide_eq_false h0]
      rfl
  · unfold edge03 edge13
    by_cases h0 : T.partner (slotCell n u v 0) = slotCell n u v 3
    · by_cases h1 : T.partner (slotCell n u v 1) = slotCell n u v 3
      · exfalso
        have h1' : T.partner (slotCell n u v 3) = slotCell n u v 1 := by
          rw [← h1]
          exact T.involutive (slotCell n u v 1)
        have heq : slotCell n u v 0 = slotCell n u v 1 := by
          calc slotCell n u v 0
              = T.partner (T.partner (slotCell n u v 0)) :=
                (T.involutive (slotCell n u v 0)).symm
            _ = T.partner (slotCell n u v 3) := by rw [h0]
            _ = slotCell n u v 1 := h1'
        exact h01 heq
      · rw [decide_eq_true h0, decide_eq_false h1]
        rfl
    · rw [decide_eq_false h0]
      rfl

private lemma out_away0_eq_edges (n : ℕ) (T : DominoTiling (n + 1))
    (u v : Fin (n + 1)) :
    (!(outS n T u v.castSucc)) = (edge02 n T u v || edge03 n T u v) := by
  have hc : slotCell n u v 0 ∈ aztecCells (n + 1) := slotCell_mem_out n u v 0
  have hadj : isGridAdj (slotCell n u v 0) (T.partner (slotCell n u v 0)) :=
    T.adj_inside _ hc
  have hb := away0_eq_east_north hadj
  have hn : ((slotCell n u v 0).1, (slotCell n u v 0).2 + 1) = slotCell n u v 2 := by
    apply Prod.ext
    · simp only [slotCell_coord0, slotCell_coord2] <;> dsimp only <;> omega
    · simp only [slotCell_coord0, slotCell_coord2] <;> dsimp only <;> omega
  have he : ((slotCell n u v 0).1 + 1, (slotCell n u v 0).2) = slotCell n u v 3 := by
    apply Prod.ext
    · simp only [slotCell_coord0, slotCell_coord3] <;> dsimp only <;> omega
    · simp only [slotCell_coord0, slotCell_coord3] <;> dsimp only <;> omega
  rw [hn, he] at hb
  have hout : outS n T u v.castSucc =
      decide ((T.partner (slotCell n u v 0)).1 < (slotCell n u v 0).1 ∨
        (T.partner (slotCell n u v 0)).2 < (slotCell n u v 0).2) := by
    simp only [outS]
    rw [← slotCell_zero]
  rw [hout]
  simpa [edge02, edge03] using hb

private lemma out_away1_eq_edges (n : ℕ) (T : DominoTiling (n + 1))
    (u v : Fin (n + 1)) :
    outS n T u v.succ = (edge12 n T u v || edge13 n T u v) := by
  have hc : slotCell n u v 1 ∈ aztecCells (n + 1) := slotCell_mem_out n u v 1
  have hadj : isGridAdj (slotCell n u v 1) (T.partner (slotCell n u v 1)) :=
    T.adj_inside _ hc
  have hb := lt_eq_west_south hadj
  have hw : ((slotCell n u v 1).1 - 1, (slotCell n u v 1).2) = slotCell n u v 2 := by
    apply Prod.ext
    · simp only [slotCell_coord1, slotCell_coord2] <;> dsimp only <;> omega
    · simp only [slotCell_coord1, slotCell_coord2] <;> dsimp only <;> omega
  have hs : ((slotCell n u v 1).1, (slotCell n u v 1).2 - 1) = slotCell n u v 3 := by
    apply Prod.ext
    · simp only [slotCell_coord1, slotCell_coord3] <;> dsimp only <;> omega
    · simp only [slotCell_coord1, slotCell_coord3] <;> dsimp only <;> omega
  rw [hw, hs] at hb
  have hout : outS n T u v.succ =
      decide ((T.partner (slotCell n u v 1)).1 < (slotCell n u v 1).1 ∨
        (T.partner (slotCell n u v 1)).2 < (slotCell n u v 1).2) := by
    simp only [outS]
    rw [← slotCell_one]
  rw [hout]
  simpa [edge12, edge13] using hb

private lemma out_away2_eq_edges (n : ℕ) (T : DominoTiling (n + 1))
    (u v : Fin (n + 1)) :
    (!(outT n T v u.castSucc)) = (edge02 n T u v || edge12 n T u v) := by
  have hc : slotCell n u v 2 ∈ aztecCells (n + 1) := slotCell_mem_out n u v 2
  have hadj : isGridAdj (slotCell n u v 2) (T.partner (slotCell n u v 2)) :=
    T.adj_inside _ hc
  have hb := not_west_north_eq_east_south hadj
  have he : ((slotCell n u v 2).1 + 1, (slotCell n u v 2).2) = slotCell n u v 1 := by
    apply Prod.ext
    · simp only [slotCell_coord2, slotCell_coord1] <;> dsimp only <;> omega
    · simp only [slotCell_coord2, slotCell_coord1] <;> dsimp only <;> omega
  have hs : ((slotCell n u v 2).1, (slotCell n u v 2).2 - 1) = slotCell n u v 0 := by
    apply Prod.ext
    · simp only [slotCell_coord2, slotCell_coord0] <;> dsimp only <;> omega
    · simp only [slotCell_coord2, slotCell_coord0] <;> dsimp only <;> omega
  rw [he, hs] at hb
  have hc1 := partner_decide_comm T (slotCell n u v 2) (slotCell n u v 1)
  have hc0 := partner_decide_comm T (slotCell n u v 2) (slotCell n u v 0)
  rw [hc1, hc0] at hb
  have hout : outT n T v u.castSucc =
      decide ((T.partner (slotCell n u v 2)).1 < (slotCell n u v 2).1 ∨
        (slotCell n u v 2).2 < (T.partner (slotCell n u v 2)).2) := by
    simp only [outT]
    rw [← slotCell_two]
  rw [hout]
  simpa [edge02, edge12, Bool.or_comm] using hb

private lemma out_away3_eq_edges (n : ℕ) (T : DominoTiling (n + 1))
    (u v : Fin (n + 1)) :
    outT n T v u.succ = (edge03 n T u v || edge13 n T u v) := by
  have hc : slotCell n u v 3 ∈ aztecCells (n + 1) := slotCell_mem_out n u v 3
  have hadj : isGridAdj (slotCell n u v 3) (T.partner (slotCell n u v 3)) :=
    T.adj_inside _ hc
  have hb := west_north_eq_west_north hadj
  have hw : ((slotCell n u v 3).1 - 1, (slotCell n u v 3).2) = slotCell n u v 0 := by
    apply Prod.ext
    · simp only [slotCell_coord3, slotCell_coord0] <;> dsimp only <;> omega
    · simp only [slotCell_coord3, slotCell_coord0] <;> dsimp only <;> omega
  have hn : ((slotCell n u v 3).1, (slotCell n u v 3).2 + 1) = slotCell n u v 1 := by
    apply Prod.ext
    · simp only [slotCell_coord3, slotCell_coord1] <;> dsimp only <;> omega
    · simp only [slotCell_coord3, slotCell_coord1] <;> dsimp only <;> omega
  rw [hw, hn] at hb
  have hc0 := partner_decide_comm T (slotCell n u v 3) (slotCell n u v 0)
  have hc1 := partner_decide_comm T (slotCell n u v 3) (slotCell n u v 1)
  rw [hc0, hc1] at hb
  have hout : outT n T v u.succ =
      decide ((T.partner (slotCell n u v 3)).1 < (slotCell n u v 3).1 ∨
        (slotCell n u v 3).2 < (T.partner (slotCell n u v 3)).2) := by
    simp only [outT]
    rw [← slotCell_three]
  rw [hout]
  simpa [edge03, edge13, Bool.or_comm] using hb

private lemma inS_of_mem (n : ℕ) (T : DominoTiling n)
    (u : Fin (n + 1)) (v : Fin (n + 2))
    (hc : swneSq n u v ∈ aztecCells n) :
    inS n T u v =
      decide ((T.partner (swneSq n u v)).1 < (swneSq n u v).1 ∨
        (T.partner (swneSq n u v)).2 < (swneSq n u v).2) := by
  simp only [inS]
  rw [dif_pos hc]

private lemma inT_of_mem (n : ℕ) (T : DominoTiling n)
    (v : Fin (n + 1)) (u : Fin (n + 2))
    (hc : nwseSq n v u ∈ aztecCells n) :
    inT n T v u =
      decide ((T.partner (nwseSq n v u)).1 < (nwseSq n v u).1 ∨
        (nwseSq n v u).2 < (T.partner (nwseSq n v u)).2) := by
  simp only [inT]
  rw [dif_pos hc]

private lemma in_away0_eq_edges (n : ℕ) (T : DominoTiling n)
    (u v : Fin (n + 1)) :
    (!(inS n T u v.castSucc)) = (edge02 n T u v || edge03 n T u v) := by
  by_cases hc : slotCell n u v 0 ∈ aztecCells n
  · have hc' : swneSq n u v.castSucc ∈ aztecCells n := by
      simpa [slotCell_zero] using hc
    have hadj : isGridAdj (slotCell n u v 0) (T.partner (slotCell n u v 0)) :=
      T.adj_inside _ hc
    have hb := away0_eq_east_north hadj
    have hn : ((slotCell n u v 0).1, (slotCell n u v 0).2 + 1) = slotCell n u v 2 := by
      apply Prod.ext
      · simp only [slotCell_coord0, slotCell_coord2] <;> dsimp only <;> omega
      · simp only [slotCell_coord0, slotCell_coord2] <;> dsimp only <;> omega
    have he : ((slotCell n u v 0).1 + 1, (slotCell n u v 0).2) = slotCell n u v 3 := by
      apply Prod.ext
      · simp only [slotCell_coord0, slotCell_coord3] <;> dsimp only <;> omega
      · simp only [slotCell_coord0, slotCell_coord3] <;> dsimp only <;> omega
    rw [hn, he] at hb
    have hout : inS n T u v.castSucc =
        decide ((T.partner (slotCell n u v 0)).1 < (slotCell n u v 0).1 ∨
          (T.partner (slotCell n u v 0)).2 < (slotCell n u v 0).2) := by
      rw [inS_of_mem n T u v.castSucc hc']
      rw [← slotCell_zero]
    rw [hout]
    simpa [edge02, edge03] using hb
  · have hb := (swneSq_mem_inner_iff n u v.castSucc).not.mp (by
      simpa [slotCell_zero] using hc)
    simp only [Fin.val_castSucc] at hb
    have hvle : v.val ≤ n := by
      have := v.isLt
      omega
    have hv0 : v.val = 0 := by
      by_contra h
      exact hb ⟨by omega, hvle⟩
    have hns : swneSq n u v.castSucc ∉ aztecCells n := by
      simpa [slotCell_zero] using hc
    have hin : inS n T u v.castSucc = true := by
      simp [inS, hns, hv0]
    have hpart : T.partner (slotCell n u v 0) = slotCell n u v 0 :=
      T.fix_outside _ hc
    have h02 : edge02 n T u v = false := by
      unfold edge02
      rw [hpart]
      exact decide_eq_false (slotCell_ne n u v (by decide : (0 : Fin 4) ≠ 2))
    have h03 : edge03 n T u v = false := by
      unfold edge03
      rw [hpart]
      exact decide_eq_false (slotCell_ne n u v (by decide : (0 : Fin 4) ≠ 3))
    simp [hin, h02, h03]

private lemma in_away1_eq_edges (n : ℕ) (T : DominoTiling n)
    (u v : Fin (n + 1)) :
    inS n T u v.succ = (edge12 n T u v || edge13 n T u v) := by
  by_cases hc : slotCell n u v 1 ∈ aztecCells n
  · have hc' : swneSq n u v.succ ∈ aztecCells n := by
      simpa [slotCell_one] using hc
    have hadj : isGridAdj (slotCell n u v 1) (T.partner (slotCell n u v 1)) :=
      T.adj_inside _ hc
    have hb := lt_eq_west_south hadj
    have hw : ((slotCell n u v 1).1 - 1, (slotCell n u v 1).2) = slotCell n u v 2 := by
      apply Prod.ext
      · simp only [slotCell_coord1, slotCell_coord2] <;> dsimp only <;> omega
      · simp only [slotCell_coord1, slotCell_coord2] <;> dsimp only <;> omega
    have hs : ((slotCell n u v 1).1, (slotCell n u v 1).2 - 1) = slotCell n u v 3 := by
      apply Prod.ext
      · simp only [slotCell_coord1, slotCell_coord3] <;> dsimp only <;> omega
      · simp only [slotCell_coord1, slotCell_coord3] <;> dsimp only <;> omega
    rw [hw, hs] at hb
    have hout : inS n T u v.succ =
        decide ((T.partner (slotCell n u v 1)).1 < (slotCell n u v 1).1 ∨
          (T.partner (slotCell n u v 1)).2 < (slotCell n u v 1).2) := by
      rw [inS_of_mem n T u v.succ hc']
      rw [← slotCell_one]
    rw [hout]
    simpa [edge12, edge13] using hb
  · have hns : swneSq n u v.succ ∉ aztecCells n := by
      simpa [slotCell_one] using hc
    have hin : inS n T u v.succ = false := by
      simp [inS, hns]
    have hpart : T.partner (slotCell n u v 1) = slotCell n u v 1 :=
      T.fix_outside _ hc
    have h12 : edge12 n T u v = false := by
      unfold edge12
      rw [hpart]
      exact decide_eq_false (slotCell_ne n u v (by decide : (1 : Fin 4) ≠ 2))
    have h13 : edge13 n T u v = false := by
      unfold edge13
      rw [hpart]
      exact decide_eq_false (slotCell_ne n u v (by decide : (1 : Fin 4) ≠ 3))
    simp [hin, h12, h13]

private lemma in_away2_eq_edges (n : ℕ) (T : DominoTiling n)
    (u v : Fin (n + 1)) :
    (!(inT n T v u.castSucc)) = (edge02 n T u v || edge12 n T u v) := by
  by_cases hc : slotCell n u v 2 ∈ aztecCells n
  · have hc' : nwseSq n v u.castSucc ∈ aztecCells n := by
      simpa [slotCell_two] using hc
    have hadj : isGridAdj (slotCell n u v 2) (T.partner (slotCell n u v 2)) :=
      T.adj_inside _ hc
    have hb := not_west_north_eq_east_south hadj
    have he : ((slotCell n u v 2).1 + 1, (slotCell n u v 2).2) = slotCell n u v 1 := by
      apply Prod.ext
      · simp only [slotCell_coord2, slotCell_coord1] <;> dsimp only <;> omega
      · simp only [slotCell_coord2, slotCell_coord1] <;> dsimp only <;> omega
    have hs : ((slotCell n u v 2).1, (slotCell n u v 2).2 - 1) = slotCell n u v 0 := by
      apply Prod.ext
      · simp only [slotCell_coord2, slotCell_coord0] <;> dsimp only <;> omega
      · simp only [slotCell_coord2, slotCell_coord0] <;> dsimp only <;> omega
    rw [he, hs] at hb
    have hc1 := partner_decide_comm T (slotCell n u v 2) (slotCell n u v 1)
    have hc0 := partner_decide_comm T (slotCell n u v 2) (slotCell n u v 0)
    rw [hc1, hc0] at hb
    have hout : inT n T v u.castSucc =
        decide ((T.partner (slotCell n u v 2)).1 < (slotCell n u v 2).1 ∨
          (slotCell n u v 2).2 < (T.partner (slotCell n u v 2)).2) := by
      rw [inT_of_mem n T v u.castSucc hc']
      rw [← slotCell_two]
    rw [hout]
    simpa [edge02, edge12, Bool.or_comm] using hb
  · have hb := (nwseSq_mem_inner_iff n v u.castSucc).not.mp (by
      simpa [slotCell_two] using hc)
    simp only [Fin.val_castSucc] at hb
    have hule : u.val ≤ n := by
      have := u.isLt
      omega
    have hu0 : u.val = 0 := by
      by_contra h
      exact hb ⟨by omega, hule⟩
    have hns : nwseSq n v u.castSucc ∉ aztecCells n := by
      simpa [slotCell_two] using hc
    have hin : inT n T v u.castSucc = true := by
      simp [inT, hns, hu0]
    have hpart : T.partner (slotCell n u v 2) = slotCell n u v 2 :=
      T.fix_outside _ hc
    have h02 : edge02 n T u v = false := by
      unfold edge02
      rw [partner_decide_comm T (slotCell n u v 0) (slotCell n u v 2)]
      rw [hpart]
      exact decide_eq_false (slotCell_ne n u v (by decide : (2 : Fin 4) ≠ 0))
    have h12 : edge12 n T u v = false := by
      unfold edge12
      rw [partner_decide_comm T (slotCell n u v 1) (slotCell n u v 2)]
      rw [hpart]
      exact decide_eq_false (slotCell_ne n u v (by decide : (2 : Fin 4) ≠ 1))
    simp [hin, h02, h12]

private lemma in_away3_eq_edges (n : ℕ) (T : DominoTiling n)
    (u v : Fin (n + 1)) :
    inT n T v u.succ = (edge03 n T u v || edge13 n T u v) := by
  by_cases hc : slotCell n u v 3 ∈ aztecCells n
  · have hc' : nwseSq n v u.succ ∈ aztecCells n := by
      simpa [slotCell_three] using hc
    have hadj : isGridAdj (slotCell n u v 3) (T.partner (slotCell n u v 3)) :=
      T.adj_inside _ hc
    have hb := west_north_eq_west_north hadj
    have hw : ((slotCell n u v 3).1 - 1, (slotCell n u v 3).2) = slotCell n u v 0 := by
      apply Prod.ext
      · simp only [slotCell_coord3, slotCell_coord0] <;> dsimp only <;> omega
      · simp only [slotCell_coord3, slotCell_coord0] <;> dsimp only <;> omega
    have hn : ((slotCell n u v 3).1, (slotCell n u v 3).2 + 1) = slotCell n u v 1 := by
      apply Prod.ext
      · simp only [slotCell_coord3, slotCell_coord1] <;> dsimp only <;> omega
      · simp only [slotCell_coord3, slotCell_coord1] <;> dsimp only <;> omega
    rw [hw, hn] at hb
    have hc0 := partner_decide_comm T (slotCell n u v 3) (slotCell n u v 0)
    have hc1 := partner_decide_comm T (slotCell n u v 3) (slotCell n u v 1)
    rw [hc0, hc1] at hb
    have hout : inT n T v u.succ =
        decide ((T.partner (slotCell n u v 3)).1 < (slotCell n u v 3).1 ∨
          (slotCell n u v 3).2 < (T.partner (slotCell n u v 3)).2) := by
      rw [inT_of_mem n T v u.succ hc']
      rw [← slotCell_three]
    rw [hout]
    simpa [edge03, edge13, Bool.or_comm] using hb
  · have hns : nwseSq n v u.succ ∉ aztecCells n := by
      simpa [slotCell_three] using hc
    have hin : inT n T v u.succ = false := by
      simp [inT, hns]
    have hpart : T.partner (slotCell n u v 3) = slotCell n u v 3 :=
      T.fix_outside _ hc
    have h03 : edge03 n T u v = false := by
      unfold edge03
      rw [partner_decide_comm T (slotCell n u v 0) (slotCell n u v 3)]
      rw [hpart]
      exact decide_eq_false (slotCell_ne n u v (by decide : (3 : Fin 4) ≠ 0))
    have h13 : edge13 n T u v = false := by
      unfold edge13
      rw [partner_decide_comm T (slotCell n u v 1) (slotCell n u v 3)]
      rw [hpart]
      exact decide_eq_false (slotCell_ne n u v (by decide : (3 : Fin 4) ≠ 1))
    simp [hin, h03, h13]

lemma out_arrowCond (n : ℕ) (T : DominoTiling (n + 1))
    (u v : Fin (n + 1)) : arrowCond (outS n T) (outT n T) u v := by
  have h0 := out_away0_eq_edges n T u v
  have h1 := out_away1_eq_edges n T u v
  have h2 := out_away2_eq_edges n T u v
  have h3 := out_away3_eq_edges n T u v
  rcases edge_constraints n T u v with ⟨hc1, hc2, hc3, hc4⟩
  have hp := arrowCond_of_edges (outS n T u v.castSucc) (outS n T u v.succ)
    (outT n T v u.castSucc) (outT n T v u.succ)
    (edge02 n T u v) (edge03 n T u v) (edge12 n T u v) (edge13 n T u v)
    h0 h1 h2 h3 hc1 hc2 hc3 hc4
  simpa [arrowCond, isAttracting, isRepelling, isTransient] using hp

lemma in_arrowCond (n : ℕ) (T : DominoTiling n)
    (u v : Fin (n + 1)) : arrowCond (inS n T) (inT n T) u v := by
  have h0 := in_away0_eq_edges n T u v
  have h1 := in_away1_eq_edges n T u v
  have h2 := in_away2_eq_edges n T u v
  have h3 := in_away3_eq_edges n T u v
  rcases edge_constraints n T u v with ⟨hc1, hc2, hc3, hc4⟩
  have hp := arrowCond_of_edges (inS n T u v.castSucc) (inS n T u v.succ)
    (inT n T v u.castSucc) (inT n T v u.succ)
    (edge02 n T u v) (edge03 n T u v) (edge12 n T u v) (edge13 n T u v)
    h0 h1 h2 h3 hc1 hc2 hc3 hc4
  simpa [arrowCond, isAttracting, isRepelling, isTransient] using hp

noncomputable def toOutwardField (n : ℕ) (T : DominoTiling (n + 1)) :
    OutwardField n where
  s := outS n T
  t := outT n T
  cond := out_arrowCond n T
  bdry_s0 := outS_bdry0 n T
  bdry_s1 := outS_bdry1 n T
  bdry_t0 := outT_bdry0 n T
  bdry_t1 := outT_bdry1 n T

noncomputable def toInwardField (n : ℕ) (T : DominoTiling n) :
    InwardField n where
  s := inS n T
  t := inT n T
  cond := in_arrowCond n T
  bdry_s0 := inS_bdry0 n T
  bdry_s1 := inS_bdry1 n T
  bdry_t0 := inT_bdry0 n T
  bdry_t1 := inT_bdry1 n T


/-! ## Direction of paired slots -/

private lemma adj0_ge (n : ℕ) (u v : Fin (n + 1)) {j : Fin 4}
    (h : isAdjSlot 0 j = true) :
    (slotCell n u v 0).1 ≤ (slotCell n u v j).1 ∧
      (slotCell n u v 0).2 ≤ (slotCell n u v j).2 := by
  fin_cases j <;> simp [isAdjSlot, slotCell, swneSq, nwseSq] at h ⊢
  all_goals omega

private lemma adj1_lt (n : ℕ) (u v : Fin (n + 1)) {j : Fin 4}
    (h : isAdjSlot 1 j = true) :
    (slotCell n u v j).1 < (slotCell n u v 1).1 ∨
      (slotCell n u v j).2 < (slotCell n u v 1).2 := by
  fin_cases j <;> simp [isAdjSlot, slotCell, swneSq, nwseSq] at h ⊢
  all_goals first | (left; omega) | (right; omega)

private lemma adj2_ge (n : ℕ) (u v : Fin (n + 1)) {j : Fin 4}
    (h : isAdjSlot 2 j = true) :
    (slotCell n u v 2).1 ≤ (slotCell n u v j).1 ∧
      (slotCell n u v j).2 ≤ (slotCell n u v 2).2 := by
  fin_cases j <;> simp [isAdjSlot, slotCell, swneSq, nwseSq] at h ⊢
  all_goals omega

private lemma adj3_lt (n : ℕ) (u v : Fin (n + 1)) {j : Fin 4}
    (h : isAdjSlot 3 j = true) :
    (slotCell n u v j).1 < (slotCell n u v 3).1 ∨
      (slotCell n u v 3).2 < (slotCell n u v j).2 := by
  fin_cases j <;> simp [isAdjSlot, slotCell, swneSq, nwseSq] at h ⊢
  all_goals first | (left; omega) | (right; omega)

/-! ## Specifying the partner via a field arrow -/

private lemma rawPartner_out_spec (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool) (c : Cell)
    (hc : c ∈ aztecCells (n + 1)) :
    ∃ (u v : Fin (n + 1)) (slot : Fin 4),
      c = slotCell n u v slot ∧
      awayBit (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) slot = true ∧
      rawPartner n F.s F.t choice c = mateCell F.s F.t choice u v slot := by
  rcases mem_aztecCells_succ_rep n c hc with ⟨u, v, huv⟩ | ⟨v, u, hvu⟩
  · by_cases hs : F.s u v = true
    · have hvne : v.val ≠ 0 := by
        intro hv0
        have hvc : (v : Fin (n + 2)) = 0 := by
          apply Fin.ext
          simp [hv0]
        have hfalse : F.s u v = false := by
          rw [hvc]
          exact F.bdry_s0 u
        rw [hs] at hfalse
        simp at hfalse
      have hpos : 0 < v.val := by
        have := v.isLt
        omega
      let qv : Fin (n + 1) := finPred v hpos
      have hqsucc : qv.succ = v := by
        apply Fin.ext
        simp [qv, finPred]
        omega
      have hcell : c = slotCell n u qv 1 := by
        rw [← huv, slotCell_one, hqsucc]
      have haway : awayBit (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) 1 = true := by
        simp [awayBit, hqsucc, hs]
      refine ⟨u, qv, 1, hcell, haway, ?_⟩
      rw [hcell]
      exact rawPartner_slotCell_of_away u qv 1 haway
    · have hsfalse : F.s u v = false := by
        cases h : F.s u v <;> simp_all
      have hvlt : v.val ≤ n := by
        by_contra h
        have hveq : v.val = n + 1 := by
          have := v.isLt
          omega
        have hvc : (v : Fin (n + 2)) = Fin.last (n + 1) := by
          apply Fin.ext
          simpa using hveq
        have htrue : F.s u v = true := by
          rw [hvc]
          exact F.bdry_s1 u
        rw [hsfalse] at htrue
        simp at htrue
      let qv : Fin (n + 1) := finCastLE v hvlt
      have hqcast : qv.castSucc = v := by
        apply Fin.ext
        simp [qv, finCastLE]
      have hcell : c = slotCell n u qv 0 := by
        rw [← huv, slotCell_zero, hqcast]
      have haway : awayBit (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) 0 = true := by
        simp [awayBit, hqcast, hsfalse]
      refine ⟨u, qv, 0, hcell, haway, ?_⟩
      rw [hcell]
      exact rawPartner_slotCell_of_away u qv 0 haway
  · by_cases ht : F.t v u = true
    · have hune : u.val ≠ 0 := by
        intro hu0
        have huc : (u : Fin (n + 2)) = 0 := by
          apply Fin.ext
          simp [hu0]
        have hfalse : F.t v u = false := by
          rw [huc]
          exact F.bdry_t0 v
        rw [ht] at hfalse
        simp at hfalse
      have hpos : 0 < u.val := by
        have := u.isLt
        omega
      let qu : Fin (n + 1) := finPred u hpos
      have hqsucc : qu.succ = u := by
        apply Fin.ext
        simp [qu, finPred]
        omega
      have hcell : c = slotCell n qu v 3 := by
        rw [← hvu, slotCell_three, hqsucc]
      have haway : awayBit (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) 3 = true := by
        simp [awayBit, hqsucc, ht]
      refine ⟨qu, v, 3, hcell, haway, ?_⟩
      rw [hcell]
      exact rawPartner_slotCell_of_away qu v 3 haway
    · have htfalse : F.t v u = false := by
        cases h : F.t v u <;> simp_all
      have hult : u.val ≤ n := by
        by_contra h
        have hueq : u.val = n + 1 := by
          have := u.isLt
          omega
        have huc : (u : Fin (n + 2)) = Fin.last (n + 1) := by
          apply Fin.ext
          simpa using hueq
        have htrue : F.t v u = true := by
          rw [huc]
          exact F.bdry_t1 v
        rw [htfalse] at htrue
        simp at htrue
      let qu : Fin (n + 1) := finCastLE u hult
      have hqcast : qu.castSucc = u := by
        apply Fin.ext
        simp [qu, finCastLE]
      have hcell : c = slotCell n qu v 2 := by
        rw [← hvu, slotCell_two, hqcast]
      have haway : awayBit (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) 2 = true := by
        simp [awayBit, hqcast, htfalse]
      refine ⟨qu, v, 2, hcell, haway, ?_⟩
      rw [hcell]
      exact rawPartner_slotCell_of_away qu v 2 haway

private lemma rawPartner_in_spec (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool) (c : Cell)
    (hc : c ∈ aztecCells n) :
    ∃ (u v : Fin (n + 1)) (slot : Fin 4),
      c = slotCell n u v slot ∧
      awayBit (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) slot = true ∧
      rawPartner n F.s F.t choice c = mateCell F.s F.t choice u v slot := by
  have hc' : c ∈ aztecCells (n + 1) := aztecCells_subset_succ n hc
  rcases mem_aztecCells_succ_rep n c hc' with ⟨u, v, huv⟩ | ⟨v, u, hvu⟩
  · have hmem : swneSq n u v ∈ aztecCells n := by
      rw [huv]
      exact hc
    have hv := (swneSq_mem_inner_iff n u v).mp hmem
    obtain ⟨hv1, hv2⟩ := hv
    by_cases hs : F.s u v = true
    · have hpos : 0 < v.val := by omega
      let qv : Fin (n + 1) := finPred v hpos
      have hqsucc : qv.succ = v := by
        apply Fin.ext
        simp [qv, finPred]
        omega
      have hcell : c = slotCell n u qv 1 := by
        rw [← huv, slotCell_one, hqsucc]
      have haway : awayBit (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) 1 = true := by
        simp [awayBit, hqsucc, hs]
      refine ⟨u, qv, 1, hcell, haway, ?_⟩
      rw [hcell]
      exact rawPartner_slotCell_of_away u qv 1 haway
    · have hsfalse : F.s u v = false := by
        cases h : F.s u v <;> simp_all
      have hvlt : v.val ≤ n := by omega
      let qv : Fin (n + 1) := finCastLE v hvlt
      have hqcast : qv.castSucc = v := by
        apply Fin.ext
        simp [qv, finCastLE]
      have hcell : c = slotCell n u qv 0 := by
        rw [← huv, slotCell_zero, hqcast]
      have haway : awayBit (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) 0 = true := by
        simp [awayBit, hqcast, hsfalse]
      refine ⟨u, qv, 0, hcell, haway, ?_⟩
      rw [hcell]
      exact rawPartner_slotCell_of_away u qv 0 haway
  · have hmem : nwseSq n v u ∈ aztecCells n := by
      rw [hvu]
      exact hc
    have hu := (nwseSq_mem_inner_iff n v u).mp hmem
    obtain ⟨hu1, hu2⟩ := hu
    by_cases ht : F.t v u = true
    · have hpos : 0 < u.val := by omega
      let qu : Fin (n + 1) := finPred u hpos
      have hqsucc : qu.succ = u := by
        apply Fin.ext
        simp [qu, finPred]
        omega
      have hcell : c = slotCell n qu v 3 := by
        rw [← hvu, slotCell_three, hqsucc]
      have haway : awayBit (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) 3 = true := by
        simp [awayBit, hqsucc, ht]
      refine ⟨qu, v, 3, hcell, haway, ?_⟩
      rw [hcell]
      exact rawPartner_slotCell_of_away qu v 3 haway
    · have htfalse : F.t v u = false := by
        cases h : F.t v u <;> simp_all
      have hult : u.val ≤ n := by omega
      let qu : Fin (n + 1) := finCastLE u hult
      have hqcast : qu.castSucc = u := by
        apply Fin.ext
        simp [qu, finCastLE]
      have hcell : c = slotCell n qu v 2 := by
        rw [← hvu, slotCell_two, hqcast]
      have haway : awayBit (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) 2 = true := by
        simp [awayBit, hqcast, htfalse]
      refine ⟨qu, v, 2, hcell, haway, ?_⟩
      rw [hcell]
      exact rawPartner_slotCell_of_away qu v 2 haway

/-! ## The inverse tiling maps -/

noncomputable def tilingPartnerOut (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool) (c : Cell) : Cell :=
  if hc : c ∈ aztecCells (n + 1) then rawPartner n F.s F.t choice c else c

noncomputable def tilingPartnerIn (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool) (c : Cell) : Cell :=
  if hc : c ∈ aztecCells n then rawPartner n F.s F.t choice c else c

private lemma tilingPartnerOut_eq_of_mem (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool) {c : Cell}
    (hc : c ∈ aztecCells (n + 1)) :
    tilingPartnerOut n F choice c = rawPartner n F.s F.t choice c := by
  simp only [tilingPartnerOut, dif_pos hc]

private lemma tilingPartnerOut_eq_of_not_mem (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool) {c : Cell}
    (hc : c ∉ aztecCells (n + 1)) :
    tilingPartnerOut n F choice c = c := by
  simp only [tilingPartnerOut, dif_neg hc]

private lemma tilingPartnerIn_eq_of_mem (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool) {c : Cell}
    (hc : c ∈ aztecCells n) :
    tilingPartnerIn n F choice c = rawPartner n F.s F.t choice c := by
  simp only [tilingPartnerIn, dif_pos hc]

private lemma tilingPartnerIn_eq_of_not_mem (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool) {c : Cell}
    (hc : c ∉ aztecCells n) :
    tilingPartnerIn n F choice c = c := by
  simp only [tilingPartnerIn, dif_neg hc]

private lemma mateCell_mem_out (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool)
    (u v : Fin (n + 1)) (slot : Fin 4) :
    mateCell F.s F.t choice u v slot ∈ aztecCells (n + 1) := by
  exact slotCell_mem_out n u v
    (mateSlot (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) (choiceAt F.s F.t choice u v) slot)

private lemma mateCell_mem_in (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool)
    (u v : Fin (n + 1)) (slot : Fin 4)
    (haway : awayBit (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) slot = true) :
    mateCell F.s F.t choice u v slot ∈ aztecCells n := by
  have hcond' : attractB (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) = true ∨
      repelB (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) = true ∨
      transientB (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) = true := by
    simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond u v
  have hspec := mateSlot_spec (F.s u v.castSucc) (F.s u v.succ)
    (F.t v u.castSucc) (F.t v u.succ) (choiceAt F.s F.t choice u v)
    hcond' slot haway
  exact slotCell_mem_in_of_away n F.bdry_s0 F.bdry_s1 F.bdry_t0 F.bdry_t1
    u v _ hspec.1

noncomputable def tilingOfOut (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool) : DominoTiling (n + 1) where
  partner := tilingPartnerOut n F choice
  involutive := by
    intro c
    by_cases hc : c ∈ aztecCells (n + 1)
    · obtain ⟨u, v, slot, hcell, haway, hraw⟩ :=
        rawPartner_out_spec n F choice c hc
      have hpart : tilingPartnerOut n F choice c =
          mateCell F.s F.t choice u v slot := by
        rw [tilingPartnerOut_eq_of_mem n F choice hc, hraw]
      have hmem : mateCell F.s F.t choice u v slot ∈ aztecCells (n + 1) :=
        mateCell_mem_out n F choice u v slot
      rw [hpart, tilingPartnerOut_eq_of_mem n F choice hmem]
      have hinv := rawPartner_slotCell_involutive (n := n) (s := F.s) (t := F.t)
        (choice := choice) F.cond u v slot haway
      -- rawPartner (mateCell ...) = slotCell ... slot
      have hmat : rawPartner n F.s F.t choice (mateCell F.s F.t choice u v slot) =
          slotCell n u v slot := hinv
      rw [hmat]
      exact hcell.symm
    · rw [tilingPartnerOut_eq_of_not_mem n F choice hc,
        tilingPartnerOut_eq_of_not_mem n F choice hc]
  fix_outside := by
    intro c hc
    exact tilingPartnerOut_eq_of_not_mem n F choice hc
  mem_inside := by
    intro c hc
    obtain ⟨u, v, slot, hcell, haway, hraw⟩ :=
      rawPartner_out_spec n F choice c hc
    rw [tilingPartnerOut_eq_of_mem n F choice hc, hraw]
    exact mateCell_mem_out n F choice u v slot
  adj_inside := by
    intro c hc
    obtain ⟨u, v, slot, hcell, haway, hraw⟩ :=
      rawPartner_out_spec n F choice c hc
    rw [tilingPartnerOut_eq_of_mem n F choice hc, hraw]
    have hcond' : attractB (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) = true ∨
        repelB (F.s u v.castSucc) (F.s u v.succ)
          (F.t v u.castSucc) (F.t v u.succ) = true ∨
        transientB (F.s u v.castSucc) (F.s u v.succ)
          (F.t v u.castSucc) (F.t v u.succ) = true := by
      simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond u v
    have hspec := mateSlot_spec (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) (choiceAt F.s F.t choice u v)
      hcond' slot haway
    rw [hcell]
    exact slotCell_adj_of_isAdjSlot n u v hspec.2.2.2

noncomputable def tilingOfIn (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool) : DominoTiling n where
  partner := tilingPartnerIn n F choice
  involutive := by
    intro c
    by_cases hc : c ∈ aztecCells n
    · obtain ⟨u, v, slot, hcell, haway, hraw⟩ :=
        rawPartner_in_spec n F choice c hc
      have hpart : tilingPartnerIn n F choice c =
          mateCell F.s F.t choice u v slot := by
        rw [tilingPartnerIn_eq_of_mem n F choice hc, hraw]
      have hmem : mateCell F.s F.t choice u v slot ∈ aztecCells n :=
        mateCell_mem_in n F choice u v slot haway
      rw [hpart, tilingPartnerIn_eq_of_mem n F choice hmem]
      have hinv := rawPartner_slotCell_involutive (n := n) (s := F.s) (t := F.t)
        (choice := choice) F.cond u v slot haway
      rw [hinv]
      exact hcell.symm
    · rw [tilingPartnerIn_eq_of_not_mem n F choice hc,
        tilingPartnerIn_eq_of_not_mem n F choice hc]
  fix_outside := by
    intro c hc
    exact tilingPartnerIn_eq_of_not_mem n F choice hc
  mem_inside := by
    intro c hc
    obtain ⟨u, v, slot, hcell, haway, hraw⟩ :=
      rawPartner_in_spec n F choice c hc
    rw [tilingPartnerIn_eq_of_mem n F choice hc, hraw]
    exact mateCell_mem_in n F choice u v slot haway
  adj_inside := by
    intro c hc
    obtain ⟨u, v, slot, hcell, haway, hraw⟩ :=
      rawPartner_in_spec n F choice c hc
    rw [tilingPartnerIn_eq_of_mem n F choice hc, hraw]
    have hcond' : attractB (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ) = true ∨
        repelB (F.s u v.castSucc) (F.s u v.succ)
          (F.t v u.castSucc) (F.t v u.succ) = true ∨
        transientB (F.s u v.castSucc) (F.s u v.succ)
          (F.t v u.castSucc) (F.t v u.succ) = true := by
      simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond u v
    have hspec := mateSlot_spec (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) (choiceAt F.s F.t choice u v)
      hcond' slot haway
    rw [hcell]
    exact slotCell_adj_of_isAdjSlot n u v hspec.2.2.2


/-! ## Partner formulas via edge indicators -/

def partnerSlotFromEdges (e02 e03 e12 e13 : Bool) (slot : Fin 4) : Fin 4 :=
  if slot = 0 then (if e02 then (2 : Fin 4) else 3)
  else if slot = 1 then (if e12 then (2 : Fin 4) else 3)
  else if slot = 2 then (if e02 then (0 : Fin 4) else 1)
  else (if e03 then (0 : Fin 4) else 1)

private lemma mateSlot_eq_partnerSlot :
    ∀ (aSW aNE aNW aSE ch e02 e03 e12 e13 : Bool),
      (!aSW) = (e02 || e03) →
      aNE = (e12 || e13) →
      (!aNW) = (e02 || e12) →
      aSE = (e03 || e13) →
      (e02 && e03) = false →
      (e12 && e13) = false →
      (e02 && e12) = false →
      (e03 && e13) = false →
      (repelB aSW aNE aNW aSE = true → ch = e12) →
      ∀ (slot : Fin 4), awayBit aSW aNE aNW aSE slot = true →
        mateSlot aSW aNE aNW aSE ch slot = partnerSlotFromEdges e02 e03 e12 e13 slot := by
  decide

private lemma or_eq_true_right {a b : Bool} (h : (a || b) = true) (ha : a = false) :
    b = true := by
  cases a <;> simp_all

private lemma or_eq_true_left {a b : Bool} (h : (a || b) = true) (hb : b = false) :
    a = true := by
  cases b <;> simp_all

private lemma partner_away_eq_mate {k : ℕ} (n : ℕ) (T : DominoTiling k)
    (u v : Fin (n + 1)) (aSW aNE aNW aSE ch : Bool)
    (h0 : (!aSW) = (edge02 n T u v || edge03 n T u v))
    (h1 : aNE = (edge12 n T u v || edge13 n T u v))
    (h2 : (!aNW) = (edge02 n T u v || edge12 n T u v))
    (h3 : aSE = (edge03 n T u v || edge13 n T u v))
    (hch : repelB aSW aNE aNW aSE = true → ch = edge12 n T u v)
    (slot : Fin 4)
    (haway : awayBit aSW aNE aNW aSE slot = true) :
    T.partner (slotCell n u v slot) =
      slotCell n u v (mateSlot aSW aNE aNW aSE ch slot) := by
  rcases edge_constraints n T u v with ⟨hc1, hc2, hc3, hc4⟩
  have hms := mateSlot_eq_partnerSlot aSW aNE aNW aSE ch
    (edge02 n T u v) (edge03 n T u v) (edge12 n T u v) (edge13 n T u v)
    h0 h1 h2 h3 hc1 hc2 hc3 hc4 hch slot haway
  rw [hms]
  fin_cases slot
  · have haway0 : (!aSW) = true := by simpa [awayBit] using haway
    have hor : (edge02 n T u v || edge03 n T u v) = true := by
      rw [← h0]; exact haway0
    by_cases h02 : edge02 n T u v = true
    · have hp : T.partner (slotCell n u v 0) = slotCell n u v 2 := by
        have h := h02
        unfold edge02 at h
        exact of_decide_eq_true h
      simpa [partnerSlotFromEdges, h02] using hp
    · have h02f : edge02 n T u v = false := by
        cases h : edge02 n T u v <;> simp_all
      have h03 : edge03 n T u v = true := or_eq_true_right hor h02f
      have hp : T.partner (slotCell n u v 0) = slotCell n u v 3 := by
        have h := h03
        unfold edge03 at h
        exact of_decide_eq_true h
      simpa [partnerSlotFromEdges, h02f] using hp
  · have haway1 : aNE = true := by simpa [awayBit] using haway
    have hor : (edge12 n T u v || edge13 n T u v) = true := by
      rw [← h1]; exact haway1
    by_cases h12 : edge12 n T u v = true
    · have hp : T.partner (slotCell n u v 1) = slotCell n u v 2 := by
        have h := h12
        unfold edge12 at h
        exact of_decide_eq_true h
      simpa [partnerSlotFromEdges, h12] using hp
    · have h12f : edge12 n T u v = false := by
        cases h : edge12 n T u v <;> simp_all
      have h13 : edge13 n T u v = true := or_eq_true_right hor h12f
      have hp : T.partner (slotCell n u v 1) = slotCell n u v 3 := by
        have h := h13
        unfold edge13 at h
        exact of_decide_eq_true h
      simpa [partnerSlotFromEdges, h12f] using hp
  · have haway2 : (!aNW) = true := by simpa [awayBit] using haway
    have hor : (edge02 n T u v || edge12 n T u v) = true := by
      rw [← h2]; exact haway2
    by_cases h02 : edge02 n T u v = true
    · have hp0 : T.partner (slotCell n u v 0) = slotCell n u v 2 := by
        have h := h02
        unfold edge02 at h
        exact of_decide_eq_true h
      have hp2 : T.partner (slotCell n u v 2) = slotCell n u v 0 := by
        rw [← hp0]
        exact T.involutive (slotCell n u v 0)
      simpa [partnerSlotFromEdges, h02] using hp2
    · have h02f : edge02 n T u v = false := by
        cases h : edge02 n T u v <;> simp_all
      have h12 : edge12 n T u v = true := or_eq_true_right hor h02f
      have hp1 : T.partner (slotCell n u v 1) = slotCell n u v 2 := by
        have h := h12
        unfold edge12 at h
        exact of_decide_eq_true h
      have hp2 : T.partner (slotCell n u v 2) = slotCell n u v 1 := by
        rw [← hp1]
        exact T.involutive (slotCell n u v 1)
      simpa [partnerSlotFromEdges, h02f] using hp2
  · have haway3 : aSE = true := by simpa [awayBit] using haway
    have hor : (edge03 n T u v || edge13 n T u v) = true := by
      rw [← h3]; exact haway3
    by_cases h03 : edge03 n T u v = true
    · have hp0 : T.partner (slotCell n u v 0) = slotCell n u v 3 := by
        have h := h03
        unfold edge03 at h
        exact of_decide_eq_true h
      have hp3 : T.partner (slotCell n u v 3) = slotCell n u v 0 := by
        rw [← hp0]
        exact T.involutive (slotCell n u v 0)
      simpa [partnerSlotFromEdges, h03] using hp3
    · have h03f : edge03 n T u v = false := by
        cases h : edge03 n T u v <;> simp_all
      have h13 : edge13 n T u v = true := or_eq_true_right hor h03f
      have hp1 : T.partner (slotCell n u v 1) = slotCell n u v 3 := by
        have h := h13
        unfold edge13 at h
        exact of_decide_eq_true h
      have hp3 : T.partner (slotCell n u v 3) = slotCell n u v 1 := by
        rw [← hp1]
        exact T.involutive (slotCell n u v 1)
      simpa [partnerSlotFromEdges, h03f] using hp3

noncomputable def choiceOfTiling (n : ℕ) {k : ℕ} (T : DominoTiling k)
    (q : Fin (n + 1) × Fin (n + 1)) : Bool :=
  decide (T.partner (slotCell n q.1 q.2 2) = slotCell n q.1 q.2 1)

private lemma fieldOut_partner_eq_mate (n : ℕ) (T : DominoTiling (n + 1))
    (u v : Fin (n + 1)) (slot : Fin 4)
    (haway : awayBit (outS n T u v.castSucc) (outS n T u v.succ)
      (outT n T v u.castSucc) (outT n T v u.succ) slot = true) :
    T.partner (slotCell n u v slot) =
      mateCell (outS n T) (outT n T)
        (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1)
        u v slot := by
  have hch : repelB (outS n T u v.castSucc) (outS n T u v.succ)
      (outT n T v u.castSucc) (outT n T v u.succ) = true →
      choiceAt (outS n T) (outT n T)
        (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1) u v =
      edge12 n T u v := by
    intro hrep
    have hrep' : isRepelling (outS n T) (outT n T) u v = true := by
      simpa [isRepelling] using hrep
    have hchoice : choiceAt (outS n T) (outT n T)
        (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1) u v =
        choiceOfTiling n T (u, v) := by
      unfold choiceAt
      rw [dif_pos hrep']
    rw [hchoice]
    unfold choiceOfTiling edge12
    exact partner_decide_comm T (slotCell n u v 2) (slotCell n u v 1)
  have hres := partner_away_eq_mate n T u v
    (outS n T u v.castSucc) (outS n T u v.succ)
    (outT n T v u.castSucc) (outT n T v u.succ)
    (choiceAt (outS n T) (outT n T)
      (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1) u v)
    (out_away0_eq_edges n T u v) (out_away1_eq_edges n T u v)
    (out_away2_eq_edges n T u v) (out_away3_eq_edges n T u v)
    hch slot haway
  simpa [mateCell] using hres

private lemma fieldIn_partner_eq_mate (n : ℕ) (T : DominoTiling n)
    (u v : Fin (n + 1)) (slot : Fin 4)
    (haway : awayBit (inS n T u v.castSucc) (inS n T u v.succ)
      (inT n T v u.castSucc) (inT n T v u.succ) slot = true) :
    T.partner (slotCell n u v slot) =
      mateCell (inS n T) (inT n T)
        (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1)
        u v slot := by
  have hch : repelB (inS n T u v.castSucc) (inS n T u v.succ)
      (inT n T v u.castSucc) (inT n T v u.succ) = true →
      choiceAt (inS n T) (inT n T)
        (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1) u v =
      edge12 n T u v := by
    intro hrep
    have hrep' : isRepelling (inS n T) (inT n T) u v = true := by
      simpa [isRepelling] using hrep
    have hchoice : choiceAt (inS n T) (inT n T)
        (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1) u v =
        choiceOfTiling n T (u, v) := by
      unfold choiceAt
      rw [dif_pos hrep']
    rw [hchoice]
    unfold choiceOfTiling edge12
    exact partner_decide_comm T (slotCell n u v 2) (slotCell n u v 1)
  have hres := partner_away_eq_mate n T u v
    (inS n T u v.castSucc) (inS n T u v.succ)
    (inT n T v u.castSucc) (inT n T v u.succ)
    (choiceAt (inS n T) (inT n T)
      (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1) u v)
    (in_away0_eq_edges n T u v) (in_away1_eq_edges n T u v)
    (in_away2_eq_edges n T u v) (in_away3_eq_edges n T u v)
    hch slot haway
  simpa [mateCell] using hres

/-! ## Recovering the field from the tiling -/

private lemma outS_tilingOfOut (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool)
    (u : Fin (n + 1)) (v : Fin (n + 2)) :
    outS n (tilingOfOut n F choice) u v = F.s u v := by
  let T := tilingOfOut n F choice
  by_cases hv0 : v.val = 0
  · have hv : v = 0 := by
      apply Fin.ext
      simpa using hv0
    rw [hv, outS_bdry0 n T u, F.bdry_s0 u]
  · by_cases hs : F.s u v = true
    · have hpos : 0 < v.val := by
        have := v.isLt
        omega
      let qv : Fin (n + 1) := finPred v hpos
      have hqsucc : qv.succ = v := by
        apply Fin.ext
        simp [qv, finPred]
        omega
      have hcell : swneSq n u v = slotCell n u qv 1 := by
        rw [slotCell_one, hqsucc]
      have haway : awayBit (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) 1 = true := by
        simp [awayBit, hqsucc, hs]
      have hmem : swneSq n u v ∈ aztecCells (n + 1) := swneSq_mem n u v
      have hpartner : T.partner (swneSq n u v) =
          slotCell n u qv (mateSlot (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ)
            (choiceAt F.s F.t choice u qv) 1) := by
        have hT : T.partner (swneSq n u v) =
            rawPartner n F.s F.t choice (swneSq n u v) := by
          change tilingPartnerOut n F choice (swneSq n u v) = _
          rw [tilingPartnerOut_eq_of_mem n F choice hmem]
        have hraw := rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
          (choice := choice) u qv 1 haway
        rw [hT, hcell]
        simpa [mateCell] using hraw
      have hcond' : attractB (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) = true ∨
          repelB (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ) = true ∨
          transientB (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ) = true := by
        simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond u qv
      have hspec := mateSlot_spec (F.s u qv.castSucc) (F.s u qv.succ)
        (F.t qv u.castSucc) (F.t qv u.succ) (choiceAt F.s F.t choice u qv)
        hcond' 1 haway
      have hdir := adj1_lt n u qv hspec.2.2.2
      simp only [outS]
      rw [hpartner, hcell]
      simpa [hs] using decide_eq_true hdir
    · have hsfalse : F.s u v = false := by
        cases h : F.s u v <;> simp_all
      have hvlt : v.val ≤ n := by
        by_contra h
        have hveq : v.val = n + 1 := by
          have := v.isLt
          omega
        have hvc : (v : Fin (n + 2)) = Fin.last (n + 1) := by
          apply Fin.ext
          simpa using hveq
        have htrue : F.s u v = true := by
          rw [hvc]
          exact F.bdry_s1 u
        rw [hsfalse] at htrue
        simp at htrue
      let qv : Fin (n + 1) := finCastLE v hvlt
      have hqcast : qv.castSucc = v := by
        apply Fin.ext
        simp [qv, finCastLE]
      have hcell : swneSq n u v = slotCell n u qv 0 := by
        rw [slotCell_zero, hqcast]
      have haway : awayBit (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) 0 = true := by
        simp [awayBit, hqcast, hsfalse]
      have hmem : swneSq n u v ∈ aztecCells (n + 1) := swneSq_mem n u v
      have hpartner : T.partner (swneSq n u v) =
          slotCell n u qv (mateSlot (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ)
            (choiceAt F.s F.t choice u qv) 0) := by
        have hT : T.partner (swneSq n u v) =
            rawPartner n F.s F.t choice (swneSq n u v) := by
          change tilingPartnerOut n F choice (swneSq n u v) = _
          rw [tilingPartnerOut_eq_of_mem n F choice hmem]
        have hraw := rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
          (choice := choice) u qv 0 haway
        rw [hT, hcell]
        simpa [mateCell] using hraw
      have hcond' : attractB (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) = true ∨
          repelB (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ) = true ∨
          transientB (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ) = true := by
        simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond u qv
      have hspec := mateSlot_spec (F.s u qv.castSucc) (F.s u qv.succ)
        (F.t qv u.castSucc) (F.t qv u.succ) (choiceAt F.s F.t choice u qv)
        hcond' 0 haway
      have hge := adj0_ge n u qv hspec.2.2.2
      have hnot : ¬((T.partner (swneSq n u v)).1 < (swneSq n u v).1 ∨
          (T.partner (swneSq n u v)).2 < (swneSq n u v).2) := by
        rw [hpartner, hcell]
        intro hlt
        rcases hlt with hlt | hlt <;> omega
      simp only [outS]
      rw [decide_eq_false hnot, hsfalse]

private lemma outT_tilingOfOut (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool)
    (v : Fin (n + 1)) (u : Fin (n + 2)) :
    outT n (tilingOfOut n F choice) v u = F.t v u := by
  let T := tilingOfOut n F choice
  by_cases ht : F.t v u = true
  · have hune : u.val ≠ 0 := by
      intro hu0
      have huc : (u : Fin (n + 2)) = 0 := by
        apply Fin.ext
        simp [hu0]
      have hfalse : F.t v u = false := by
        rw [huc]
        exact F.bdry_t0 v
      rw [ht] at hfalse
      simp at hfalse
    have hpos : 0 < u.val := by
      have := u.isLt
      omega
    let qu : Fin (n + 1) := finPred u hpos
    have hqsucc : qu.succ = u := by
      apply Fin.ext
      simp [qu, finPred]
      omega
    have hcell : nwseSq n v u = slotCell n qu v 3 := by
      rw [slotCell_three, hqsucc]
    have haway : awayBit (F.s qu v.castSucc) (F.s qu v.succ)
        (F.t v qu.castSucc) (F.t v qu.succ) 3 = true := by
      simp [awayBit, hqsucc, ht]
    have hmem : nwseSq n v u ∈ aztecCells (n + 1) := nwseSq_mem n v u
    have hpartner : T.partner (nwseSq n v u) =
        slotCell n qu v (mateSlot (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ)
          (choiceAt F.s F.t choice qu v) 3) := by
      have hT : T.partner (nwseSq n v u) =
          rawPartner n F.s F.t choice (nwseSq n v u) := by
        change tilingPartnerOut n F choice (nwseSq n v u) = _
        rw [tilingPartnerOut_eq_of_mem n F choice hmem]
      have hraw := rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
        (choice := choice) qu v 3 haway
      rw [hT, hcell]
      simpa [mateCell] using hraw
    have hcond' : attractB (F.s qu v.castSucc) (F.s qu v.succ)
        (F.t v qu.castSucc) (F.t v qu.succ) = true ∨
        repelB (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) = true ∨
        transientB (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) = true := by
      simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond qu v
    have hspec := mateSlot_spec (F.s qu v.castSucc) (F.s qu v.succ)
      (F.t v qu.castSucc) (F.t v qu.succ) (choiceAt F.s F.t choice qu v)
      hcond' 3 haway
    have hdir := adj3_lt n qu v hspec.2.2.2
    simp only [outT]
    rw [hpartner, hcell]
    simpa [ht] using decide_eq_true hdir
  · have htfalse : F.t v u = false := by
      cases h : F.t v u <;> simp_all
    have hult : u.val ≤ n := by
      by_contra h
      have hueq : u.val = n + 1 := by
        have := u.isLt
        omega
      have huc : (u : Fin (n + 2)) = Fin.last (n + 1) := by
        apply Fin.ext
        simpa using hueq
      have htrue : F.t v u = true := by
        rw [huc]
        exact F.bdry_t1 v
      rw [htfalse] at htrue
      simp at htrue
    let qu : Fin (n + 1) := finCastLE u hult
    have hqcast : qu.castSucc = u := by
      apply Fin.ext
      simp [qu, finCastLE]
    have hcell : nwseSq n v u = slotCell n qu v 2 := by
      rw [slotCell_two, hqcast]
    have haway : awayBit (F.s qu v.castSucc) (F.s qu v.succ)
        (F.t v qu.castSucc) (F.t v qu.succ) 2 = true := by
      simp [awayBit, hqcast, htfalse]
    have hmem : nwseSq n v u ∈ aztecCells (n + 1) := nwseSq_mem n v u
    have hpartner : T.partner (nwseSq n v u) =
        slotCell n qu v (mateSlot (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ)
          (choiceAt F.s F.t choice qu v) 2) := by
      have hT : T.partner (nwseSq n v u) =
          rawPartner n F.s F.t choice (nwseSq n v u) := by
        change tilingPartnerOut n F choice (nwseSq n v u) = _
        rw [tilingPartnerOut_eq_of_mem n F choice hmem]
      have hraw := rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
        (choice := choice) qu v 2 haway
      rw [hT, hcell]
      simpa [mateCell] using hraw
    have hcond' : attractB (F.s qu v.castSucc) (F.s qu v.succ)
        (F.t v qu.castSucc) (F.t v qu.succ) = true ∨
        repelB (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) = true ∨
        transientB (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) = true := by
      simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond qu v
    have hspec := mateSlot_spec (F.s qu v.castSucc) (F.s qu v.succ)
      (F.t v qu.castSucc) (F.t v qu.succ) (choiceAt F.s F.t choice qu v)
      hcond' 2 haway
    have hge := adj2_ge n qu v hspec.2.2.2
    have hnot : ¬((T.partner (nwseSq n v u)).1 < (nwseSq n v u).1 ∨
        (nwseSq n v u).2 < (T.partner (nwseSq n v u)).2) := by
      rw [hpartner, hcell]
      intro hlt
      rcases hlt with hlt | hlt <;> omega
    simp only [outT]
    rw [decide_eq_false hnot, htfalse]

private lemma inS_tilingOfIn (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool)
    (u : Fin (n + 1)) (v : Fin (n + 2)) :
    inS n (tilingOfIn n F choice) u v = F.s u v := by
  let T := tilingOfIn n F choice
  by_cases hv0 : v.val = 0
  · have hv : v = 0 := by
      apply Fin.ext
      simpa using hv0
    rw [hv, inS_bdry0 n T u, F.bdry_s0 u]
  · by_cases hvlast : v.val = n + 1
    · have hv : v = Fin.last (n + 1) := by
        apply Fin.ext
        simp [Fin.last, hvlast]
      rw [hv, inS_bdry1 n T u, F.bdry_s1 u]
    · have hv1 : 1 ≤ v.val := by
        have := Nat.zero_le v.val
        omega
      have hv2 : v.val ≤ n := by
        have := v.isLt
        omega
      have hc : swneSq n u v ∈ aztecCells n := by
        rw [swneSq_mem_inner_iff]
        exact ⟨hv1, hv2⟩
      by_cases hs : F.s u v = true
      · have hpos : 0 < v.val := by omega
        let qv : Fin (n + 1) := finPred v hpos
        have hqsucc : qv.succ = v := by
          apply Fin.ext
          simp [qv, finPred]
          omega
        have hcell : swneSq n u v = slotCell n u qv 1 := by
          rw [slotCell_one, hqsucc]
        have haway : awayBit (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ) 1 = true := by
          simp [awayBit, hqsucc, hs]
        have hmem : slotCell n u qv 1 ∈ aztecCells n := by
          rw [← hcell]
          exact hc
        have hpartner : T.partner (swneSq n u v) =
            slotCell n u qv (mateSlot (F.s u qv.castSucc) (F.s u qv.succ)
              (F.t qv u.castSucc) (F.t qv u.succ)
              (choiceAt F.s F.t choice u qv) 1) := by
          have hT : T.partner (swneSq n u v) =
              rawPartner n F.s F.t choice (swneSq n u v) := by
            change tilingPartnerIn n F choice (swneSq n u v) = _
            rw [tilingPartnerIn_eq_of_mem n F choice hc]
          have hraw := rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
            (choice := choice) u qv 1 haway
          rw [hT, hcell]
          simpa [mateCell] using hraw
        have hcond' : attractB (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ) = true ∨
            repelB (F.s u qv.castSucc) (F.s u qv.succ)
              (F.t qv u.castSucc) (F.t qv u.succ) = true ∨
            transientB (F.s u qv.castSucc) (F.s u qv.succ)
              (F.t qv u.castSucc) (F.t qv u.succ) = true := by
          simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond u qv
        have hspec := mateSlot_spec (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) (choiceAt F.s F.t choice u qv)
          hcond' 1 haway
        have hdir := adj1_lt n u qv hspec.2.2.2
        rw [inS_of_mem n T u v hc]
        rw [hpartner, hcell]
        simpa [hs] using decide_eq_true hdir
      · have hsfalse : F.s u v = false := by
          cases h : F.s u v <;> simp_all
        have hvlt : v.val ≤ n := by omega
        let qv : Fin (n + 1) := finCastLE v hvlt
        have hqcast : qv.castSucc = v := by
          apply Fin.ext
          simp [qv, finCastLE]
        have hcell : swneSq n u v = slotCell n u qv 0 := by
          rw [slotCell_zero, hqcast]
        have haway : awayBit (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ) 0 = true := by
          simp [awayBit, hqcast, hsfalse]
        have hmem : slotCell n u qv 0 ∈ aztecCells n := by
          rw [← hcell]
          exact hc
        have hpartner : T.partner (swneSq n u v) =
            slotCell n u qv (mateSlot (F.s u qv.castSucc) (F.s u qv.succ)
              (F.t qv u.castSucc) (F.t qv u.succ)
              (choiceAt F.s F.t choice u qv) 0) := by
          have hT : T.partner (swneSq n u v) =
              rawPartner n F.s F.t choice (swneSq n u v) := by
            change tilingPartnerIn n F choice (swneSq n u v) = _
            rw [tilingPartnerIn_eq_of_mem n F choice hc]
          have hraw := rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
            (choice := choice) u qv 0 haway
          rw [hT, hcell]
          simpa [mateCell] using hraw
        have hcond' : attractB (F.s u qv.castSucc) (F.s u qv.succ)
            (F.t qv u.castSucc) (F.t qv u.succ) = true ∨
            repelB (F.s u qv.castSucc) (F.s u qv.succ)
              (F.t qv u.castSucc) (F.t qv u.succ) = true ∨
            transientB (F.s u qv.castSucc) (F.s u qv.succ)
              (F.t qv u.castSucc) (F.t qv u.succ) = true := by
          simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond u qv
        have hspec := mateSlot_spec (F.s u qv.castSucc) (F.s u qv.succ)
          (F.t qv u.castSucc) (F.t qv u.succ) (choiceAt F.s F.t choice u qv)
          hcond' 0 haway
        have hge := adj0_ge n u qv hspec.2.2.2
        rw [inS_of_mem n T u v hc]
        have hnot : ¬((T.partner (swneSq n u v)).1 < (swneSq n u v).1 ∨
            (T.partner (swneSq n u v)).2 < (swneSq n u v).2) := by
          rw [hpartner, hcell]
          intro hlt
          rcases hlt with hlt | hlt <;> omega
        rw [decide_eq_false hnot, hsfalse]

private lemma inT_tilingOfIn (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool)
    (v : Fin (n + 1)) (u : Fin (n + 2)) :
    inT n (tilingOfIn n F choice) v u = F.t v u := by
  let T := tilingOfIn n F choice
  by_cases hu0 : u.val = 0
  · have hu : u = 0 := by
      apply Fin.ext
      simpa using hu0
    rw [hu, inT_bdry0 n T v, F.bdry_t0 v]
  · by_cases hulast : u.val = n + 1
    · have hu : u = Fin.last (n + 1) := by
        apply Fin.ext
        simp [Fin.last, hulast]
      rw [hu, inT_bdry1 n T v, F.bdry_t1 v]
    · have hu1 : 1 ≤ u.val := by
        have := Nat.zero_le u.val
        omega
      have hu2 : u.val ≤ n := by
        have := u.isLt
        omega
      have hc : nwseSq n v u ∈ aztecCells n := by
        rw [nwseSq_mem_inner_iff]
        exact ⟨hu1, hu2⟩
      by_cases ht : F.t v u = true
      · have hpos : 0 < u.val := by omega
        let qu : Fin (n + 1) := finPred u hpos
        have hqsucc : qu.succ = u := by
          apply Fin.ext
          simp [qu, finPred]
          omega
        have hcell : nwseSq n v u = slotCell n qu v 3 := by
          rw [slotCell_three, hqsucc]
        have haway : awayBit (F.s qu v.castSucc) (F.s qu v.succ)
            (F.t v qu.castSucc) (F.t v qu.succ) 3 = true := by
          simp [awayBit, hqsucc, ht]
        have hmem : slotCell n qu v 3 ∈ aztecCells n := by
          rw [← hcell]
          exact hc
        have hpartner : T.partner (nwseSq n v u) =
            slotCell n qu v (mateSlot (F.s qu v.castSucc) (F.s qu v.succ)
              (F.t v qu.castSucc) (F.t v qu.succ)
              (choiceAt F.s F.t choice qu v) 3) := by
          have hT : T.partner (nwseSq n v u) =
              rawPartner n F.s F.t choice (nwseSq n v u) := by
            change tilingPartnerIn n F choice (nwseSq n v u) = _
            rw [tilingPartnerIn_eq_of_mem n F choice hc]
          have hraw := rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
            (choice := choice) qu v 3 haway
          rw [hT, hcell]
          simpa [mateCell] using hraw
        have hcond' : attractB (F.s qu v.castSucc) (F.s qu v.succ)
            (F.t v qu.castSucc) (F.t v qu.succ) = true ∨
            repelB (F.s qu v.castSucc) (F.s qu v.succ)
              (F.t v qu.castSucc) (F.t v qu.succ) = true ∨
            transientB (F.s qu v.castSucc) (F.s qu v.succ)
              (F.t v qu.castSucc) (F.t v qu.succ) = true := by
          simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond qu v
        have hspec := mateSlot_spec (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) (choiceAt F.s F.t choice qu v)
          hcond' 3 haway
        have hdir := adj3_lt n qu v hspec.2.2.2
        rw [inT_of_mem n T v u hc]
        rw [hpartner, hcell]
        simpa [ht] using decide_eq_true hdir
      · have htfalse : F.t v u = false := by
          cases h : F.t v u <;> simp_all
        have hult : u.val ≤ n := by omega
        let qu : Fin (n + 1) := finCastLE u hult
        have hqcast : qu.castSucc = u := by
          apply Fin.ext
          simp [qu, finCastLE]
        have hcell : nwseSq n v u = slotCell n qu v 2 := by
          rw [slotCell_two, hqcast]
        have haway : awayBit (F.s qu v.castSucc) (F.s qu v.succ)
            (F.t v qu.castSucc) (F.t v qu.succ) 2 = true := by
          simp [awayBit, hqcast, htfalse]
        have hmem : slotCell n qu v 2 ∈ aztecCells n := by
          rw [← hcell]
          exact hc
        have hpartner : T.partner (nwseSq n v u) =
            slotCell n qu v (mateSlot (F.s qu v.castSucc) (F.s qu v.succ)
              (F.t v qu.castSucc) (F.t v qu.succ)
              (choiceAt F.s F.t choice qu v) 2) := by
          have hT : T.partner (nwseSq n v u) =
              rawPartner n F.s F.t choice (nwseSq n v u) := by
            change tilingPartnerIn n F choice (nwseSq n v u) = _
            rw [tilingPartnerIn_eq_of_mem n F choice hc]
          have hraw := rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
            (choice := choice) qu v 2 haway
          rw [hT, hcell]
          simpa [mateCell] using hraw
        have hcond' : attractB (F.s qu v.castSucc) (F.s qu v.succ)
            (F.t v qu.castSucc) (F.t v qu.succ) = true ∨
            repelB (F.s qu v.castSucc) (F.s qu v.succ)
              (F.t v qu.castSucc) (F.t v qu.succ) = true ∨
            transientB (F.s qu v.castSucc) (F.s qu v.succ)
              (F.t v qu.castSucc) (F.t v qu.succ) = true := by
          simpa [arrowCond, isAttracting, isRepelling, isTransient] using F.cond qu v
        have hspec := mateSlot_spec (F.s qu v.castSucc) (F.s qu v.succ)
          (F.t v qu.castSucc) (F.t v qu.succ) (choiceAt F.s F.t choice qu v)
          hcond' 2 haway
        have hge := adj2_ge n qu v hspec.2.2.2
        rw [inT_of_mem n T v u hc]
        have hnot : ¬((T.partner (nwseSq n v u)).1 < (nwseSq n v u).1 ∨
            (nwseSq n v u).2 < (T.partner (nwseSq n v u)).2) := by
          rw [hpartner, hcell]
          intro hlt
          rcases hlt with hlt | hlt <;> omega
        rw [decide_eq_false hnot, htfalse]


/-! ## The two equivalences and the recurrence -/

private lemma rawPartner_eq_partner_out (n : ℕ) (T : DominoTiling (n + 1))
    (c : Cell) (hc : c ∈ aztecCells (n + 1)) :
    rawPartner n (outS n T) (outT n T)
      (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1) c =
      T.partner c := by
  have hspec := rawPartner_out_spec n (toOutwardField n T)
    (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1) c hc
  obtain ⟨u, v, slot, hcell, haway, hraw⟩ := hspec
  have hraw' : rawPartner n (outS n T) (outT n T)
      (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1) c =
      mateCell (outS n T) (outT n T)
        (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1)
        u v slot := by
    simpa [toOutwardField] using hraw
  rw [hraw']
  have hpartner : T.partner c = mateCell (outS n T) (outT n T)
      (fun q : RepellingNode (outS n T) (outT n T) => choiceOfTiling n T q.1)
      u v slot := by
    rw [hcell]
    have haway' : awayBit (outS n T u v.castSucc) (outS n T u v.succ)
        (outT n T v u.castSucc) (outT n T v u.succ) slot = true := by
      simpa [toOutwardField] using haway
    exact fieldOut_partner_eq_mate n T u v slot haway'
  exact hpartner.symm

private lemma rawPartner_eq_partner_in (n : ℕ) (T : DominoTiling n)
    (c : Cell) (hc : c ∈ aztecCells n) :
    rawPartner n (inS n T) (inT n T)
      (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1) c =
      T.partner c := by
  have hspec := rawPartner_in_spec n (toInwardField n T)
    (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1) c hc
  obtain ⟨u, v, slot, hcell, haway, hraw⟩ := hspec
  have hraw' : rawPartner n (inS n T) (inT n T)
      (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1) c =
      mateCell (inS n T) (inT n T)
        (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1)
        u v slot := by
    simpa [toInwardField] using hraw
  rw [hraw']
  have hpartner : T.partner c = mateCell (inS n T) (inT n T)
      (fun q : RepellingNode (inS n T) (inT n T) => choiceOfTiling n T q.1)
      u v slot := by
    rw [hcell]
    have haway' : awayBit (inS n T u v.castSucc) (inS n T u v.succ)
        (inT n T v u.castSucc) (inT n T v u.succ) slot = true := by
      simpa [toInwardField] using haway
    exact fieldIn_partner_eq_mate n T u v slot haway'
  exact hpartner.symm

noncomputable def toOutDecoration (n : ℕ) (T : DominoTiling (n + 1)) :
    Σ F : OutwardField n, (RepellingNode F.s F.t → Bool) :=
  ⟨toOutwardField n T, fun q => choiceOfTiling n T q.1⟩

noncomputable def fromOutDecoration (n : ℕ)
    (X : Σ F : OutwardField n, (RepellingNode F.s F.t → Bool)) :
    DominoTiling (n + 1) :=
  tilingOfOut n X.1 X.2

noncomputable def toInDecoration (n : ℕ) (T : DominoTiling n) :
    Σ F : InwardField n, (RepellingNode F.s F.t → Bool) :=
  ⟨toInwardField n T, fun q => choiceOfTiling n T q.1⟩

noncomputable def fromInDecoration (n : ℕ)
    (X : Σ F : InwardField n, (RepellingNode F.s F.t → Bool)) :
    DominoTiling n :=
  tilingOfIn n X.1 X.2

private lemma repel_components :
    ∀ (aSW aNE aNW aSE : Bool),
      repelB aSW aNE aNW aSE = true →
      aSW = false ∧ aNE = true ∧ aNW = false ∧ aSE = true := by
  decide

private lemma choice_tilingOfOut (n : ℕ) (F : OutwardField n)
    (choice : RepellingNode F.s F.t → Bool)
    (q : RepellingNode F.s F.t) :
    choiceOfTiling n (tilingOfOut n F choice) q.1 = choice q := by
  rcases q with ⟨⟨u, v⟩, hq⟩
  have hrep : repelB (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) = true := by
    simpa [isRepelling] using hq
  obtain ⟨haSW, haNE, haNW, haSE⟩ := repel_components _ _ _ _ hrep
  have hrep' : isRepelling F.s F.t u v = true := by
    simpa [isRepelling] using hrep
  have haway2 : awayBit (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) 2 = true := by
    simp [awayBit, haNW]
  have hchoiceAt : choiceAt F.s F.t choice u v = choice ⟨(u, v), hq⟩ := by
    unfold choiceAt
    rw [dif_pos hrep']
  have hmate2 : mateSlot (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) (choiceAt F.s F.t choice u v) 2 =
      if choice ⟨(u, v), hq⟩ then (1 : Fin 4) else 0 := by
    rw [hchoiceAt]
    simp [mateSlot, haSW, haNE, haNW, haSE]
  have hmem2 : slotCell n u v 2 ∈ aztecCells (n + 1) := slotCell_mem_out n u v 2
  have hpart2 : (tilingOfOut n F choice).partner (slotCell n u v 2) =
      slotCell n u v (mateSlot (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ)
        (choiceAt F.s F.t choice u v) 2) := by
    change tilingPartnerOut n F choice (slotCell n u v 2) = _
    rw [tilingPartnerOut_eq_of_mem n F choice hmem2]
    simpa [mateCell] using rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
      (choice := choice) u v 2 haway2
  unfold choiceOfTiling
  dsimp only
  rw [hpart2, hmate2]
  by_cases hch : choice ⟨(u, v), hq⟩ = true
  · have hif : (if choice ⟨(u, v), hq⟩ = true then (1 : Fin 4) else 0) = 1 := by
      rw [if_pos hch]
    rw [hif, hch]
    exact decide_eq_true rfl
  · have hchf : choice ⟨(u, v), hq⟩ = false := by
      cases h : choice ⟨(u, v), hq⟩ <;> simp_all
    have hif : (if choice ⟨(u, v), hq⟩ = true then (1 : Fin 4) else 0) = 0 := by
      rw [if_neg (by rw [hchf]; decide)]
    rw [hif, hchf]
    exact decide_eq_false (slotCell_ne n u v (by decide : (0 : Fin 4) ≠ 1))

private lemma choice_tilingOfIn (n : ℕ) (F : InwardField n)
    (choice : RepellingNode F.s F.t → Bool)
    (q : RepellingNode F.s F.t) :
    choiceOfTiling n (tilingOfIn n F choice) q.1 = choice q := by
  rcases q with ⟨⟨u, v⟩, hq⟩
  have hrep : repelB (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) = true := by
    simpa [isRepelling] using hq
  obtain ⟨haSW, haNE, haNW, haSE⟩ := repel_components _ _ _ _ hrep
  have hrep' : isRepelling F.s F.t u v = true := by
    simpa [isRepelling] using hrep
  have haway2 : awayBit (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) 2 = true := by
    simp [awayBit, haNW]
  have hchoiceAt : choiceAt F.s F.t choice u v = choice ⟨(u, v), hq⟩ := by
    unfold choiceAt
    rw [dif_pos hrep']
  have hmate2 : mateSlot (F.s u v.castSucc) (F.s u v.succ)
      (F.t v u.castSucc) (F.t v u.succ) (choiceAt F.s F.t choice u v) 2 =
      if choice ⟨(u, v), hq⟩ then (1 : Fin 4) else 0 := by
    rw [hchoiceAt]
    simp [mateSlot, haSW, haNE, haNW, haSE]
  have hmem2 : slotCell n u v 2 ∈ aztecCells n :=
    slotCell_mem_in_of_away n F.bdry_s0 F.bdry_s1 F.bdry_t0 F.bdry_t1
      u v 2 haway2
  have hpart2 : (tilingOfIn n F choice).partner (slotCell n u v 2) =
      slotCell n u v (mateSlot (F.s u v.castSucc) (F.s u v.succ)
        (F.t v u.castSucc) (F.t v u.succ)
        (choiceAt F.s F.t choice u v) 2) := by
    change tilingPartnerIn n F choice (slotCell n u v 2) = _
    rw [tilingPartnerIn_eq_of_mem n F choice hmem2]
    simpa [mateCell] using rawPartner_slotCell_of_away (n := n) (s := F.s) (t := F.t)
      (choice := choice) u v 2 haway2
  unfold choiceOfTiling
  dsimp only
  rw [hpart2, hmate2]
  by_cases hch : choice ⟨(u, v), hq⟩ = true
  · have hif : (if choice ⟨(u, v), hq⟩ = true then (1 : Fin 4) else 0) = 1 := by
      rw [if_pos hch]
    rw [hif, hch]
    exact decide_eq_true rfl
  · have hchf : choice ⟨(u, v), hq⟩ = false := by
      cases h : choice ⟨(u, v), hq⟩ <;> simp_all
    have hif : (if choice ⟨(u, v), hq⟩ = true then (1 : Fin 4) else 0) = 0 := by
      rw [if_neg (by rw [hchf]; decide)]
    rw [hif, hchf]
    exact decide_eq_false (slotCell_ne n u v (by decide : (0 : Fin 4) ≠ 1))

noncomputable def outEquiv (n : ℕ) :
    DominoTiling (n + 1) ≃ Σ F : OutwardField n, (RepellingNode F.s F.t → Bool) where
  toFun := toOutDecoration n
  invFun := fromOutDecoration n
  left_inv := by
    intro T
    apply DominoTiling.ext
    funext c
    change tilingPartnerOut n (toOutwardField n T)
      (fun q : RepellingNode (toOutwardField n T).s (toOutwardField n T).t =>
        choiceOfTiling n T q.1) c = T.partner c
    by_cases hc : c ∈ aztecCells (n + 1)
    · rw [tilingPartnerOut_eq_of_mem n (toOutwardField n T) _ hc]
      simpa [toOutwardField] using rawPartner_eq_partner_out n T c hc
    · rw [tilingPartnerOut_eq_of_not_mem n (toOutwardField n T) _ hc]
      exact (T.fix_outside c hc).symm
  right_inv := by
    rintro ⟨F, choice⟩
    let T := tilingOfOut n F choice
    have hF : toOutwardField n T = F := by
      apply OutwardField.ext
      · funext u v
        exact outS_tilingOfOut n F choice u v
      · funext v u
        exact outT_tilingOfOut n F choice v u
    change (⟨toOutwardField n T,
      fun q : RepellingNode (toOutwardField n T).s (toOutwardField n T).t =>
        choiceOfTiling n T q.1⟩ :
        Σ F : OutwardField n, (RepellingNode F.s F.t → Bool)) = ⟨F, choice⟩
    rw [hF]
    congr 1
    funext q
    exact choice_tilingOfOut n F choice q

noncomputable def inEquiv (n : ℕ) :
    DominoTiling n ≃ Σ F : InwardField n, (RepellingNode F.s F.t → Bool) where
  toFun := toInDecoration n
  invFun := fromInDecoration n
  left_inv := by
    intro T
    apply DominoTiling.ext
    funext c
    change tilingPartnerIn n (toInwardField n T)
      (fun q : RepellingNode (toInwardField n T).s (toInwardField n T).t =>
        choiceOfTiling n T q.1) c = T.partner c
    by_cases hc : c ∈ aztecCells n
    · rw [tilingPartnerIn_eq_of_mem n (toInwardField n T) _ hc]
      simpa [toInwardField] using rawPartner_eq_partner_in n T c hc
    · rw [tilingPartnerIn_eq_of_not_mem n (toInwardField n T) _ hc]
      exact (T.fix_outside c hc).symm
  right_inv := by
    rintro ⟨F, choice⟩
    let T := tilingOfIn n F choice
    have hF : toInwardField n T = F := by
      apply InwardField.ext
      · funext u v
        exact inS_tilingOfIn n F choice u v
      · funext v u
        exact inT_tilingOfIn n F choice v u
    change (⟨toInwardField n T,
      fun q : RepellingNode (toInwardField n T).s (toInwardField n T).t =>
        choiceOfTiling n T q.1⟩ :
        Σ F : InwardField n, (RepellingNode F.s F.t → Bool)) = ⟨F, choice⟩
    rw [hF]
    congr 1
    funext q
    exact choice_tilingOfIn n F choice q

private lemma card_repellingNode {n : ℕ}
    (s : Fin (n + 1) → Fin (n + 2) → Bool)
    (t : Fin (n + 1) → Fin (n + 2) → Bool) :
    Fintype.card (RepellingNode s t) = repellingCount s t := by
  classical
  unfold RepellingNode repellingCount countNodes
  rw [Fintype.card_subtype]

private lemma card_dominoTiling_succ (n : ℕ) :
    Nat.card (DominoTiling (n + 1)) =
      ∑ F : OutwardField n, 2 ^ (repellingCount F.s F.t) := by
  classical
  rw [Nat.card_congr (outEquiv n)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro F _
  rw [Fintype.card_fun, card_repellingNode]
  simp

private lemma card_dominoTiling_inward (n : ℕ) :
    Nat.card (DominoTiling n) =
      ∑ G : InwardField n, 2 ^ (repellingCount G.s G.t) := by
  classical
  rw [Nat.card_congr (inEquiv n)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro G _
  rw [Fintype.card_fun, card_repellingNode]
  simp

lemma card_dominoTiling_succ_eq (n : ℕ) :
    Nat.card (DominoTiling (n + 1)) = 2 ^ (n + 1) * Nat.card (DominoTiling n) := by
  classical
  rw [card_dominoTiling_succ n]
  have hterm : ∀ F : OutwardField n,
      2 ^ (repellingCount F.s F.t) =
        2 ^ (attractingCount F.s F.t) * 2 ^ (n + 1) := by
    intro F
    rw [repelling_eq_attracting_add n F, pow_add]
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  have hflip : (∑ F : OutwardField n, 2 ^ (attractingCount F.s F.t)) =
      ∑ G : InwardField n, 2 ^ (repellingCount G.s G.t) := by
    refine Fintype.sum_equiv (flipEquiv n) _ _ ?_
    intro F
    change 2 ^ (attractingCount F.s F.t) =
      2 ^ (repellingCount (flipOutwardToInward F).s (flipOutwardToInward F).t)
    rw [repellingCount_flip n F]
  rw [hflip, ← card_dominoTiling_inward n]
  exact Nat.mul_comm _ _

lemma exponent_step (n : ℕ) :
    (n + 1) + n * (n + 1) / 2 = (n + 1) * (n + 2) / 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k * (2 * k + 1)) / 2 = k * (2 * k + 1) := by
      have hm := Nat.mul_div_cancel'
        (show 2 ∣ 2 * k * (2 * k + 1) from ⟨k * (2 * k + 1), by ring⟩)
      have h2 : 2 * (k * (2 * k + 1)) = 2 * k * (2 * k + 1) := by ring
      omega
    have h2q : ((2 * k + 1) * (2 * k + 2)) / 2 = (2 * k + 1) * (k + 1) := by
      have hm := Nat.mul_div_cancel'
        (show 2 ∣ (2 * k + 1) * (2 * k + 2) from
          ⟨(2 * k + 1) * (k + 1), by ring⟩)
      have h2 : 2 * ((2 * k + 1) * (k + 1)) = (2 * k + 1) * (2 * k + 2) := by ring
      omega
    rw [h1, h2q]
    ring
  · have h1 : ((2 * k + 1) * (2 * k + 1 + 1)) / 2 = (2 * k + 1) * (k + 1) := by
      have hm := Nat.mul_div_cancel'
        (show 2 ∣ (2 * k + 1) * (2 * k + 1 + 1) from
          ⟨(2 * k + 1) * (k + 1), by ring⟩)
      have h2 : 2 * ((2 * k + 1) * (k + 1)) =
          (2 * k + 1) * (2 * k + 1 + 1) := by ring
      omega
    have h2q : ((2 * k + 1 + 1) * (2 * k + 1 + 2)) / 2 =
        (k + 1) * (2 * k + 3) := by
      have hm := Nat.mul_div_cancel'
        (show 2 ∣ (2 * k + 1 + 1) * (2 * k + 1 + 2) from
          ⟨(k + 1) * (2 * k + 3), by ring⟩)
      have h2 : 2 * ((k + 1) * (2 * k + 3)) =
          (2 * k + 1 + 1) * (2 * k + 1 + 2) := by ring
      omega
    rw [h1, h2q]
    ring

end AztecDiamond
