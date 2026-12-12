/-
SYN-01 counterexample extraction, 2026-11-25.

This file preserves the definitions of Ek, ekBytes, gbit, seg, dec, encByte,
eq7_1, EkTypeCheck, and okKey from
  C:\Users\Dhane\frontier\formal\Formal\EkCheck.lean
  C:\Users\Dhane\frontier\formal\Formal\ByteEncode.lean
at commit f961b7d, with one deliberate substitution: `wsum` is the
semantically identical recursive finite sum rather than a Finset sum, so the
file checks with Lean 4.22 core and does not require Mathlib.

The point is narrow: the existing model's `k` is an unconstrained Nat.  The
file kernel-checks that `okKey 5 (fun _ => 0)` is inhabited.  This is a
counterexample to reading the model as restricted to the FIPS 203 parameter
sets k = 2, 3, 4.  It is not a claim that the original file fails to build.
-/

def bit (x j : Nat) : Nat := (x / 2 ^ j) % 2

def wsum (G : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | N + 1 => wsum G N + G N * 2 ^ N

theorem wsum_zero : (N : Nat) -> wsum (fun _ => 0) N = 0
  | 0 => rfl
  | N + 1 => by
      simp [wsum, wsum_zero N]

def gbit (B : Nat -> Nat) (p : Nat) : Nat := bit (B (p / 8)) (p % 8)

def seg (B : Nat -> Nat) (i : Nat) : Nat :=
  wsum (fun j => gbit B (12 * i + j)) 12

def dec (B : Nat -> Nat) (i : Nat) : Nat := seg B i % 3329

def ebit (F : Nat -> Nat) (p : Nat) : Nat := bit (F (p / 12)) (p % 12)

def encByte (F : Nat -> Nat) (y : Nat) : Nat :=
  wsum (fun t => ebit F (8 * y + t)) 8

abbrev Ek (k : Nat) := Fin (384 * k + 32) -> Nat

def ekBytes (k : Nat) (ek : Ek k) (y : Nat) : Nat :=
  if h : y < 384 * k + 32 then ek ⟨y, h⟩ else 0

def EkTypeCheck (k : Nat) (ek : Ek k) : Prop := True

def eq7_1 (k : Nat) (ek : Ek k) : Prop :=
  ∀ y, y < 384 * k -> encByte (fun i => dec (ekBytes k ek) i) y = ekBytes k ek y

def okKey (k : Nat) (ek : Ek k) : Prop :=
  EkTypeCheck k ek ∧ (∀ y, ekBytes k ek y < 256) ∧ eq7_1 k ek

def zeroEk (k : Nat) : Ek k := fun _ => 0

theorem gbit_zero (p : Nat) : gbit (fun _ => 0) p = 0 := by
  simp [gbit, bit]

theorem seg_zero (i : Nat) : seg (fun _ => 0) i = 0 := by
  unfold seg
  have h : (fun j => gbit (fun _ => 0) (12 * i + j)) = (fun _ => 0) := by
    funext j
    exact gbit_zero (12 * i + j)
  rw [h]
  exact wsum_zero 12

theorem dec_zero (i : Nat) : dec (fun _ => 0) i = 0 := by
  simp [dec, seg_zero]

theorem ebit_zero (p : Nat) : ebit (fun _ => 0) p = 0 := by
  simp [ebit, dec_zero, bit]

theorem encByte_zero (y : Nat) : encByte (fun _ => 0) y = 0 := by
  unfold encByte
  have h : (fun t => ebit (fun _ => 0) (8 * y + t)) = (fun _ => 0) := by
    funext t
    exact ebit_zero (8 * y + t)
  rw [h]
  exact wsum_zero 8

theorem ekBytes_zero (k : Nat) (y : Nat) : ekBytes k (zeroEk k) y = 0 := by
  unfold ekBytes
  split <;> rfl

theorem ekBytes_zero_all (k : Nat) : ekBytes k (zeroEk k) = (fun _ => 0) := by
  funext y
  simp [ekBytes, zeroEk]

theorem ek5_length : 384 * 5 + 32 = 1952 := by decide

theorem okKey_all (k : Nat) : okKey k (zeroEk k) := by
  have hz := ekBytes_zero_all k
  refine ⟨trivial, ?_, ?_⟩
  · intro y
    rw [hz]
    simp
  · intro y hy
    have hfun : (fun i => dec (ekBytes k (zeroEk k)) i) = (fun _ => 0) := by
      funext i
      rw [hz]
      simp [dec, seg_zero]
    rw [hfun, encByte_zero, hz]

theorem okKey_five : okKey 5 (zeroEk 5) := okKey_all 5

#check okKey_all
#check okKey_five
#print axioms okKey_all
#print axioms okKey_five
