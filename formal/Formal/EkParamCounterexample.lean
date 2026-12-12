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

REPAIR NOTE 2026-11-25.  The historical counterexample is preserved unchanged:
`okKey_all`, `okKey_zero`, `okKey_five`, and their axiom prints remain below.
A new namespace `Fips203Domain` adds the admissibility layer the old model
lacked (`k = 2 ∨ k = 3 ∨ k = 4`) and checks negative instances for k = 0/5 and
positive instances for k = 2/3/4.  `CheckedKey` is a scoped wrapper over the
OLD `okKey`; it does not silently rewrite the historical claim.  Because this
file is Mathlib-free and imports nothing, these checks verify the extraction,
not `formal/Formal/EkCheck.lean` under Mathlib.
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

theorem okKey_zero : okKey 0 (zeroEk 0) := okKey_all 0

theorem okKey_five : okKey 5 (zeroEk 5) := okKey_all 5

/-! ## Scoped FIPS 203 parameter domain (2026-11-25 repair)

This namespace is deliberately separate from the historical definitions above.
It records the approved parameter values from FIPS 203 §8 / Table 2 and the
footnote to Algorithm 13 (PDF pp.48 and 38): k ∈ {2,3,4}.  `CheckedKey` is the
old `okKey` plus that missing hypothesis.  The old model remains exactly as it
was: `okKey_all` still proves `okKey 0` and `okKey 5`.
-/

namespace Fips203Domain

def AdmissibleK (k : Nat) : Prop := k = 2 ∨ k = 3 ∨ k = 4

def CheckedKey (k : Nat) (ek : Ek k) : Prop := AdmissibleK k ∧ okKey k ek

theorem admissibleK_two : AdmissibleK 2 := by unfold AdmissibleK; decide
theorem admissibleK_three : AdmissibleK 3 := by unfold AdmissibleK; decide
theorem admissibleK_four : AdmissibleK 4 := by unfold AdmissibleK; decide

theorem not_admissibleK_zero : ¬ AdmissibleK 0 := by unfold AdmissibleK; decide
theorem not_admissibleK_five : ¬ AdmissibleK 5 := by unfold AdmissibleK; decide

theorem checkedKey_of_admissible (k : Nat) (hk : AdmissibleK k) (ek : Ek k)
    (hok : okKey k ek) : CheckedKey k ek := ⟨hk, hok⟩

theorem checkedKey_zeroEk_of_admissible (k : Nat) (hk : AdmissibleK k) :
    CheckedKey k (zeroEk k) :=
  checkedKey_of_admissible k hk (zeroEk k) (okKey_all k)

theorem checkedKey_two : CheckedKey 2 (zeroEk 2) :=
  checkedKey_zeroEk_of_admissible 2 admissibleK_two

theorem checkedKey_three : CheckedKey 3 (zeroEk 3) :=
  checkedKey_zeroEk_of_admissible 3 admissibleK_three

theorem checkedKey_four : CheckedKey 4 (zeroEk 4) :=
  checkedKey_zeroEk_of_admissible 4 admissibleK_four

theorem not_checkedKey_of_not_admissible (k : Nat) (hk : ¬ AdmissibleK k)
    (ek : Ek k) : ¬ CheckedKey k ek := by
  intro h
  exact hk h.1

theorem not_checkedKey_zero : ¬ CheckedKey 0 (zeroEk 0) :=
  not_checkedKey_of_not_admissible 0 not_admissibleK_zero (zeroEk 0)

theorem not_checkedKey_five : ¬ CheckedKey 5 (zeroEk 5) :=
  not_checkedKey_of_not_admissible 5 not_admissibleK_five (zeroEk 5)

/-- The old model admits both out-of-domain values; the scoped domain does not.
Both conjuncts are kernel-checked, so the historical counterexample is kept
visible rather than hidden by the repair. -/
theorem old_model_admits_zero_not_repaired :
    okKey 0 (zeroEk 0) ∧ ¬ CheckedKey 0 (zeroEk 0) :=
  ⟨okKey_zero, not_checkedKey_zero⟩

theorem old_model_admits_five_not_repaired :
    okKey 5 (zeroEk 5) ∧ ¬ CheckedKey 5 (zeroEk 5) :=
  ⟨okKey_five, not_checkedKey_five⟩

/-- An admitted `k` has one of FIPS 203 Table 3's encapsulation-key byte lengths.
Only this direction is proved: a length match alone is not used to infer
admissibility. -/
theorem admissibleK_canonical_length (k : Nat) (hk : AdmissibleK k) :
    384 * k + 32 = 800 ∨ 384 * k + 32 = 1184 ∨ 384 * k + 32 = 1568 := by
  cases hk with
  | inl h2 =>
      rw [h2]
      exact Or.inl rfl
  | inr h =>
      cases h with
      | inl h3 =>
          rw [h3]
          exact Or.inr (Or.inl rfl)
      | inr h4 =>
          rw [h4]
          exact Or.inr (Or.inr rfl)

end Fips203Domain

#check okKey_all
#check okKey_zero
#check okKey_five
#check Fips203Domain.old_model_admits_zero_not_repaired
#check Fips203Domain.old_model_admits_five_not_repaired
#check Fips203Domain.checkedKey_two
#check Fips203Domain.checkedKey_three
#check Fips203Domain.checkedKey_four
#check Fips203Domain.not_checkedKey_zero
#check Fips203Domain.not_checkedKey_five
#print axioms okKey_all
#print axioms okKey_zero
#print axioms okKey_five
#print axioms Fips203Domain.admissibleK_two
#print axioms Fips203Domain.admissibleK_three
#print axioms Fips203Domain.admissibleK_four
#print axioms Fips203Domain.not_admissibleK_zero
#print axioms Fips203Domain.not_admissibleK_five
#print axioms Fips203Domain.checkedKey_of_admissible
#print axioms Fips203Domain.checkedKey_zeroEk_of_admissible
#print axioms Fips203Domain.checkedKey_two
#print axioms Fips203Domain.checkedKey_three
#print axioms Fips203Domain.checkedKey_four
#print axioms Fips203Domain.not_checkedKey_of_not_admissible
#print axioms Fips203Domain.not_checkedKey_zero
#print axioms Fips203Domain.not_checkedKey_five
#print axioms Fips203Domain.old_model_admits_zero_not_repaired
#print axioms Fips203Domain.old_model_admits_five_not_repaired
#print axioms Fips203Domain.admissibleK_canonical_length
