import Mathlib

import Solution.MacMahon.Master

open scoped BigOperators
open Finset

namespace MacMahon

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ## M4: cancellation over unions of cycles

For a self-map `τ` of `Fin n` that maps a nonempty finite set `T` into itself, the
alternating sum of the signs of the induced permutations over all `τ`-invariant
subsets of `T` vanishes.  The proof toggles a subset by a single cycle `C ⊆ T` of
`τ` using `Finset.sum_involution`. -/

section Toggle

variable {T : Finset (Fin n)} {τ : Fin n → Fin n}

/-- A periodic point of `τ` inside a nonempty finite set `T` that `τ` maps to itself. -/
lemma exists_periodic_in (hT : T.Nonempty) (hτ : ∀ x ∈ T, τ x ∈ T) :
    ∃ b ∈ T, ∃ p : ℕ, 0 < p ∧ τ^[p] b = b := by
  obtain ⟨b0, hb0⟩ := hT
  have h : ∃ b : T, ∃ p : ℕ, 0 < p ∧
      (fun x : T => (⟨τ x, hτ x x.2⟩ : T))^[p] b = b :=
    exists_periodic (fun x : T => (⟨τ x, hτ x x.2⟩ : T)) ⟨⟨b0, hb0⟩⟩
  obtain ⟨b, p, hp, hbp⟩ := h
  refine ⟨(b : Fin n), b.2, p, hp, ?_⟩
  have hcoe : ∀ k : ℕ,
      (((fun x : T => (⟨τ x, hτ x x.2⟩ : T))^[k] b : T) : Fin n) = τ^[k] (b : Fin n) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        show τ (((fun x : T => (⟨τ x, hτ x x.2⟩ : T))^[k] b : T) : Fin n)
          = τ^[k + 1] (b : Fin n)
        rw [ih]
        exact (Function.iterate_succ_apply' τ k (b : Fin n)).symm
  rw [← hcoe p, hbp]

/-- Iterates of a point stay in a `τ`-stable finite set. -/
lemma iterate_mem (hτ : ∀ x ∈ T, τ x ∈ T) {b : Fin n} (hb : b ∈ T) (r : ℕ) :
    τ^[r] b ∈ T := by
  induction r with
  | zero => simpa using hb
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hτ _ ih

/-- Toggling a `τ`-invariant set by a `τ`-invariant set stays `τ`-invariant. -/
lemma image_symmDiff_of_invariant {S C : Finset (Fin n)}
    (hS : S.image τ = S) (hC : C.image τ = C) :
    (symmDiff S C).image τ = symmDiff S C := by
  have hU : (S ∪ C).image τ = S ∪ C := by
    rw [Finset.image_union, hS, hC]
  have hfmem : ∀ x ∈ S ∪ C, F τ (S ∪ C) hU x = τ x := fun x hx => F_apply_of_mem τ _ _ hx
  have hS' : S.image (F τ (S ∪ C) hU) = S := by
    rw [Finset.image_congr (fun x hx => hfmem x (Finset.mem_union_left _ hx))]
    exact hS
  have hC' : C.image (F τ (S ∪ C) hU) = C := by
    rw [Finset.image_congr (fun x hx => hfmem x (Finset.mem_union_right _ hx))]
    exact hC
  have hmain : (symmDiff S C).image (F τ (S ∪ C) hU) = symmDiff S C := by
    rw [symmDiff, Finset.image_union, Finset.image_sdiff _ _ (F τ (S ∪ C) hU).injective,
      Finset.image_sdiff _ _ (F τ (S ∪ C) hU).injective, hS', hC']
  exact (Finset.image_congr (fun x hx => by
    rcases mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hfmem x (Finset.mem_union_left _ h1)).symm
    · exact (hfmem x (Finset.mem_union_right _ h1)).symm)).trans hmain

/-- `(-1) ^ k` in a ring only depends on `k % 2`. -/
lemma neg_one_pow_eq_pow_mod_two_R (k : ℕ) : (-1 : R) ^ k = (-1) ^ (k % 2) := by
  conv_lhs => rw [← Nat.mod_add_div k 2]
  rw [pow_add, pow_mul]
  have h2 : (-1 : R) ^ 2 = 1 := by ring
  rw [h2, one_pow, mul_one]

/-- The parity of the cardinality of a symmetric difference. -/
lemma neg_one_pow_card_symmDiff_R (S C : Finset (Fin n)) :
    (-1 : R) ^ (symmDiff S C).card = (-1 : R) ^ S.card * (-1 : R) ^ C.card := by
  have h := card_symmDiff_add S C
  have hmod : (symmDiff S C).card % 2 = (S.card + C.card) % 2 := by
    conv_rhs => rw [← h]
    rw [Nat.add_mul_mod_self_left]
  rw [← pow_add]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two_R]
  rw [neg_one_pow_eq_pow_mod_two_R, hmod]

lemma sgnR_eq_sign_F {S : Finset (Fin n)} (hS : S.image τ = S) :
    sgnR τ S = (Equiv.Perm.sign (F τ S hS) : R) := by
  rw [sgnR, dif_pos hS, ← sign_F]

/-- Toggling flips the sign of `(-1) ^ |S| * sign (τ|_S)`. -/
lemma neg_one_pow_sgnR_symmDiff {S C : Finset (Fin n)}
    (hS : S.image τ = S) (hC : C.image τ = C)
    (hCsgn : (-1 : R) ^ C.card * sgnR τ C = -1) :
    (-1 : R) ^ (symmDiff S C).card * sgnR τ (symmDiff S C)
      = - ((-1 : R) ^ S.card * sgnR τ S) := by
  have hU : (S ∪ C).image τ = S ∪ C := by rw [Finset.image_union, hS, hC]
  have hfmem : ∀ x ∈ S ∪ C, F τ (S ∪ C) hU x = τ x := fun x hx => F_apply_of_mem τ _ _ hx
  have hS' : S.image (F τ (S ∪ C) hU) = S := by
    rw [Finset.image_congr (fun x hx => hfmem x (Finset.mem_union_left _ hx))]
    exact hS
  have hC' : C.image (F τ (S ∪ C) hU) = C := by
    rw [Finset.image_congr (fun x hx => hfmem x (Finset.mem_union_right _ hx))]
    exact hC
  have hInt : (S ∩ C).image τ = S ∩ C := by
    rw [Finset.image_congr (s := S ∩ C)
      (fun x hx => (hfmem x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)).symm)]
    rw [Finset.image_inter _ _ (F τ (S ∪ C) hU).injective, hS', hC']
  have hSdiff : (S \ C).image τ = S \ C := by
    rw [Finset.image_congr (s := S \ C)
      (fun x hx => (hfmem x (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)).symm)]
    rw [Finset.image_sdiff _ _ (F τ (S ∪ C) hU).injective, hS', hC']
  have hCsdiff : (C \ S).image τ = C \ S := by
    rw [Finset.image_congr (s := C \ S)
      (fun x hx => (hfmem x (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1)).symm)]
    rw [Finset.image_sdiff _ _ (F τ (S ∪ C) hU).injective, hC', hS']
  have hSC : (symmDiff S C).image τ = symmDiff S C := image_symmDiff_of_invariant hS hC
  have hF1 : F τ S hS = F τ (S \ C) hSdiff * F τ (S ∩ C) hInt := by
    ext x
    rw [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ S ∩ C
    · have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
      have htx : τ x ∈ S ∩ C := by
        rw [← hInt]
        exact Finset.mem_image_of_mem τ hx
      rw [F_apply_of_mem τ (S ∩ C) hInt hx,
        F_apply_of_not_mem τ (S \ C) hSdiff (fun hc => (Finset.mem_sdiff.mp hc).2 htx),
        F_apply_of_mem τ S hS hxS]
    · by_cases hxS : x ∈ S
      · have hx' : x ∈ S \ C :=
          Finset.mem_sdiff.mpr ⟨hxS, fun hc => hx (Finset.mem_inter.mpr ⟨hxS, hc⟩)⟩
        rw [F_apply_of_not_mem τ (S ∩ C) hInt (fun hc => hx hc),
          F_apply_of_mem τ (S \ C) hSdiff hx', F_apply_of_mem τ S hS hxS]
      · rw [F_apply_of_not_mem τ (S ∩ C) hInt (fun hc => hxS (Finset.mem_inter.mp hc).1),
          F_apply_of_not_mem τ (S \ C) hSdiff (fun hc => hxS (Finset.mem_sdiff.mp hc).1),
          F_apply_of_not_mem τ S hS hxS]
  have hF2 : F τ C hC = F τ (C \ S) hCsdiff * F τ (S ∩ C) hInt := by
    ext x
    rw [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ S ∩ C
    · have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
      have htx : τ x ∈ S ∩ C := by
        rw [← hInt]
        exact Finset.mem_image_of_mem τ hx
      rw [F_apply_of_mem τ (S ∩ C) hInt hx,
        F_apply_of_not_mem τ (C \ S) hCsdiff (fun hc => (Finset.mem_sdiff.mp hc).2 htx),
        F_apply_of_mem τ C hC hxC]
    · by_cases hxC : x ∈ C
      · have hx' : x ∈ C \ S :=
          Finset.mem_sdiff.mpr ⟨hxC, fun hs => hx (Finset.mem_inter.mpr ⟨hs, hxC⟩)⟩
        rw [F_apply_of_not_mem τ (S ∩ C) hInt (fun hc => hx hc),
          F_apply_of_mem τ (C \ S) hCsdiff hx', F_apply_of_mem τ C hC hxC]
      · rw [F_apply_of_not_mem τ (S ∩ C) hInt (fun hc => hxC (Finset.mem_inter.mp hc).2),
          F_apply_of_not_mem τ (C \ S) hCsdiff (fun hc => hxC (Finset.mem_sdiff.mp hc).1),
          F_apply_of_not_mem τ C hC hxC]
  have hF3 : F τ (symmDiff S C) hSC = F τ (S \ C) hSdiff * F τ (C \ S) hCsdiff := by
    ext x
    rw [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ symmDiff S C
    · rcases mem_symmDiff.mp hx with hx | hx
      · have hx' : x ∈ S \ C := hx.1
        have hxn : x ∉ C \ S := fun hc => (Finset.mem_sdiff.mp hc).2 hx.1
        rw [F_apply_of_not_mem τ (C \ S) hCsdiff hxn,
          F_apply_of_mem τ (S \ C) hSdiff hx', F_apply_of_mem τ (symmDiff S C) hSC hx]
      · have hx' : x ∈ C \ S := hx.1
        have htx : τ x ∈ C \ S := by
          rw [← hCsdiff]
          exact Finset.mem_image_of_mem τ hx'
        rw [F_apply_of_mem τ (C \ S) hCsdiff hx',
          F_apply_of_not_mem τ (S \ C) hSdiff (fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mp htx).1),
          F_apply_of_mem τ (symmDiff S C) hSC hx]
    · have hx1 : x ∉ S \ C := fun hc => hx (Finset.mem_union_left _ hc)
      have hx2 : x ∉ C \ S := fun hc => hx (Finset.mem_union_right _ hc)
      rw [F_apply_of_not_mem τ (C \ S) hCsdiff hx2,
        F_apply_of_not_mem τ (S \ C) hSdiff hx1, F_apply_of_not_mem τ (symmDiff S C) hSC hx]
  have hsq : Equiv.Perm.sign (F τ (S ∩ C) hInt) * Equiv.Perm.sign (F τ (S ∩ C) hInt) = 1 := by
    apply Units.ext
    rw [Units.val_mul, Units.val_one]
    exact Int.isUnit_mul_self ⟨Equiv.Perm.sign (F τ (S ∩ C) hInt), rfl⟩
  have hsign : Equiv.Perm.sign (F τ (symmDiff S C) hSC)
      = Equiv.Perm.sign (F τ S hS) * Equiv.Perm.sign (F τ C hC) := by
    have h1 : Equiv.Perm.sign (F τ S hS)
        = Equiv.Perm.sign (F τ (S \ C) hSdiff) * Equiv.Perm.sign (F τ (S ∩ C) hInt) := by
      rw [hF1, Equiv.Perm.sign_mul]
    have h2 : Equiv.Perm.sign (F τ C hC)
        = Equiv.Perm.sign (F τ (C \ S) hCsdiff) * Equiv.Perm.sign (F τ (S ∩ C) hInt) := by
      rw [hF2, Equiv.Perm.sign_mul]
    have h3 : Equiv.Perm.sign (F τ (symmDiff S C) hSC)
        = Equiv.Perm.sign (F τ (S \ C) hSdiff) * Equiv.Perm.sign (F τ (C \ S) hCsdiff) := by
      rw [hF3, Equiv.Perm.sign_mul]
    rw [h1, h2, h3]
    rw [show Equiv.Perm.sign (F τ (S \ C) hSdiff) * Equiv.Perm.sign (F τ (S ∩ C) hInt) *
          (Equiv.Perm.sign (F τ (C \ S) hCsdiff) * Equiv.Perm.sign (F τ (S ∩ C) hInt))
        = Equiv.Perm.sign (F τ (S \ C) hSdiff) * Equiv.Perm.sign (F τ (C \ S) hCsdiff) *
          (Equiv.Perm.sign (F τ (S ∩ C) hInt) * Equiv.Perm.sign (F τ (S ∩ C) hInt)) by ac_rfl,
      hsq, mul_one]
  have hsignR : sgnR τ (symmDiff S C) = sgnR τ S * sgnR τ C := by
    rw [sgnR_eq_sign_F hSC, sgnR_eq_sign_F hS, sgnR_eq_sign_F hC, hsign]
    simp only [Units.val_mul, Int.cast_mul]
  calc (-1 : R) ^ (symmDiff S C).card * sgnR τ (symmDiff S C)
      = ((-1 : R) ^ S.card * (-1 : R) ^ C.card) * (sgnR τ S * sgnR τ C) := by
        rw [neg_one_pow_card_symmDiff_R, hsignR]
    _ = ((-1 : R) ^ S.card * sgnR τ S) * ((-1 : R) ^ C.card * sgnR τ C) := by ring
    _ = ((-1 : R) ^ S.card * sgnR τ S) * (-1) := by rw [hCsgn]
    _ = - ((-1 : R) ^ S.card * sgnR τ S) := by ring

/-- The sign contribution of a single cycle: `(-1) ^ |C| * sign (τ|_C) = -1`. -/
lemma cycle_sgnR {b : Fin n} (h : ∃ p : ℕ, 0 < p ∧ τ^[p] b = b) :
    (-1 : R) ^ ((orbitList τ b h).toFinset).card *
      sgnR τ ((orbitList τ b h).toFinset) = -1 := by
  set ℓ := (orbitList τ b h).toFinset.card with hℓ
  have hpos : 0 < ℓ := by
    rw [hℓ, List.toFinset_card_of_nodup (orbitList_nodup τ b h), orbitList_length]
    exact (Nat.find_spec h).1
  have hC : (orbitList τ b h).toFinset.image τ = (orbitList τ b h).toFinset :=
    image_toFinset_orbit τ b h
  have hZ : Equiv.Perm.sign (F τ _ hC) = (-1 : ℤˣ) ^ (ℓ - 1) := by
    rw [ofSubtype_permOf_orbit τ b h, sign_formPerm _ (orbitList_nodup τ b h)]
    rw [hℓ, List.toFinset_card_of_nodup (orbitList_nodup τ b h), orbitList_length]
  have hcast : ∀ k : ℕ, ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : R) = (-1 : R) ^ k := by
    intro k
    rw [Units.val_pow_eq_pow_val, Int.cast_pow]
    congr 1
    simp
  have hsgn : sgnR τ ((orbitList τ b h).toFinset) = (-1 : R) ^ (ℓ - 1) := by
    rw [sgnR_eq_sign_F hC, hZ]
    exact hcast (ℓ - 1)
  have hsq : (-1 : R) ^ (ℓ - 1) * (-1 : R) ^ (ℓ - 1) = 1 := by
    rw [← pow_add, show ℓ - 1 + (ℓ - 1) = 2 * (ℓ - 1) by omega, pow_mul]
    have h2 : (-1 : R) ^ 2 = 1 := by ring
    rw [h2, one_pow]
  calc (-1 : R) ^ ℓ * (-1 : R) ^ (ℓ - 1)
      = (-1 : R) ^ ((ℓ - 1) + 1) * (-1 : R) ^ (ℓ - 1) := by
        rw [show ℓ = (ℓ - 1) + 1 by omega]
    _ = ((-1 : R) ^ (ℓ - 1) * (-1)) * (-1 : R) ^ (ℓ - 1) := by rw [pow_succ]
    _ = ((-1 : R) ^ (ℓ - 1) * (-1 : R) ^ (ℓ - 1)) * (-1) := by ring
    _ = 1 * (-1) := by rw [hsq]
    _ = -1 := one_mul _

/-- The inner cancellation of M4: for a nonempty `T` and `τ : T → T`, the alternating
signed sum over `τ`-invariant subsets of `T` vanishes. -/
theorem sum_neg_one_pow_sgnR_eq_zero (hT : T.Nonempty) (hτ : ∀ x ∈ T, τ x ∈ T) :
    (∑ S ∈ T.powerset, (-1 : R) ^ S.card * sgnR τ S) = 0 := by
  classical
  obtain ⟨b, hbT, p, hp, hfix⟩ := exists_periodic_in hT hτ
  have hper : ∃ p : ℕ, 0 < p ∧ τ^[p] b = b := ⟨p, hp, hfix⟩
  have hCimg : (orbitList τ b hper).toFinset.image τ = (orbitList τ b hper).toFinset :=
    image_toFinset_orbit τ b hper
  have hCsgn : (-1 : R) ^ ((orbitList τ b hper).toFinset).card *
      sgnR τ ((orbitList τ b hper).toFinset) = -1 := cycle_sgnR hper
  have hCne : ((orbitList τ b hper).toFinset).Nonempty := by
    refine ⟨b, ?_⟩
    rw [List.mem_toFinset]
    exact mem_orbitList τ b hper 0 (period_pos τ b hper)
  have hCsub : ((orbitList τ b hper).toFinset) ⊆ T := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < period τ b hper := by rwa [orbitList_length] at hi
    rw [orbitList_getElem τ b hper i hi']
    exact iterate_mem hτ hbT i
  refine Finset.sum_involution
    (f := fun S => (-1 : R) ^ S.card * sgnR τ S)
    (g := fun S _ => symmDiff S ((orbitList τ b hper).toFinset)) ?_ ?_ ?_ ?_
  · -- the summands cancel in pairs
    intro S hS
    by_cases hInv : S.image τ = S
    · have h := neg_one_pow_sgnR_symmDiff hInv hCimg hCsgn
      rw [h]
      ring
    · have hInv' : ¬ (symmDiff S ((orbitList τ b hper).toFinset)).image τ
          = symmDiff S ((orbitList τ b hper).toFinset) := by
        intro h'
        apply hInv
        rw [← symmDiff_symmDiff S ((orbitList τ b hper).toFinset)]
        exact image_symmDiff_of_invariant h' hCimg
      simp only [sgnR, dif_neg hInv, dif_neg hInv', mul_zero, add_zero]
  · -- a nonzero summand is not fixed by the toggle
    intro S hS hf hfix'
    have hInv : S.image τ = S := by
      by_contra h
      exact hf (by simp only [sgnR, dif_neg h, mul_zero])
    have hCempty : ((orbitList τ b hper).toFinset) = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro x hx
      by_cases hxS : x ∈ S
      · have : x ∉ symmDiff S ((orbitList τ b hper).toFinset) := by
          rw [mem_symmDiff]
          rintro (⟨_, hc⟩ | ⟨_, hs⟩)
          · exact hc hx
          · exact hs hxS
        rw [hfix'] at this
        exact this hxS
      · have : x ∈ symmDiff S ((orbitList τ b hper).toFinset) := by
          rw [mem_symmDiff]
          exact Or.inr ⟨hx, hxS⟩
        rw [hfix'] at this
        exact hxS this
    exact Finset.Nonempty.ne_empty hCne hCempty
  · -- the toggle stays inside the powerset
    intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    intro x hx
    rcases mem_symmDiff.mp hx with ⟨hxS, _⟩ | ⟨hxC, _⟩
    · exact hS hxS
    · exact hCsub hxC
  · -- the toggle is an involution
    intro S hS
    exact symmDiff_symmDiff S ((orbitList τ b hper).toFinset)

end Toggle

end

end MacMahon
