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
    (∑ a in s, bInt (p a)) = ((s.filter (fun a => p a = true)).card : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      by_cases h : p a = true
      · have hmem : a ∉ s.filter (fun a => p a = true) := by simp [ha]
        rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem hmem]
        simp [bInt, h]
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

end AztecDiamond
