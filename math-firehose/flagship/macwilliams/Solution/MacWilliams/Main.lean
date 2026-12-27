import Solution.MacWilliams.CharSum

open scoped Classical

/-!
# MacWilliams identities

The double-sum Fourier argument: expand the dual weight enumerator over all
vectors using submodule character orthogonality, evaluate the inner vector sum
by the product of single-coordinate transforms, and divide by the code size.
-/

namespace MacWilliams

/-- **MacWilliams identities** over any finite field. -/
theorem macwilliams_identity
    {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (x y : ℂ) :
    weightEnum (dualCode C) x y =
      (Nat.card C : ℂ)⁻¹ *
        weightEnum C (x + ((Fintype.card F : ℂ) - 1) * y) (x - y) := by
  classical
  obtain ⟨ψ, hne, hprim, hsum⟩ := exists_fieldChar F
  let q : ℂ := (Fintype.card F : ℂ)
  let x' : ℂ := x + (q - 1) * y
  let y' : ℂ := x - y
  let Fv : (Fin n → F) → ℂ := fun v => x ^ (n - hammingWt v) * y ^ hammingWt v
  have hRHS_eq : (∑ v : Fin n → F,
        (if v ∈ dualCode C then (Nat.card C : ℂ) else 0) * Fv v) =
      (Nat.card C : ℂ) * ∑ v : dualCode C, Fv (v : Fin n → F) := by
    rw [Finset.mul_sum]
    calc (∑ v : Fin n → F,
          (if v ∈ dualCode C then (Nat.card C : ℂ) else 0) * Fv v)
        = ∑ v : Fin n → F, if v ∈ dualCode C then (Nat.card C : ℂ) * Fv v else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            split_ifs <;> ring
      _ = ∑ v : dualCode C, (Nat.card C : ℂ) * Fv (v : Fin n → F) := by
            have h := Finset.sum_subtype (s := Finset.univ)
              (p := fun v : Fin n → F => v ∈ dualCode C) (h := by intro v; simp)
              (f := fun v : Fin n → F =>
                if v ∈ dualCode C then (Nat.card C : ℂ) * Fv v else 0)
            rw [show (∑ v : Fin n → F,
                if v ∈ dualCode C then (Nat.card C : ℂ) * Fv v else 0) =
                ∑ v : dualCode C,
                  (if (v : Fin n → F) ∈ dualCode C then (Nat.card C : ℂ) * Fv (v : Fin n → F) else 0)
                by simpa using h]
            apply Finset.sum_congr rfl
            intro v _
            rw [if_pos v.2]
  have hLdouble : (Nat.card C : ℂ) * weightEnum (dualCode C) x y =
      ∑ v : Fin n → F,
        (∑ c : C, ψ (∑ i : Fin n, v i * (c : Fin n → F) i)) * Fv v := by
    rw [weightEnum]
    rw [← hRHS_eq]
    apply Finset.sum_congr rfl
    intro v _
    rw [← sum_over_submodule_char (ψ := ψ) hne hprim C v]
  have hswap : (∑ v : Fin n → F,
        (∑ c : C, ψ (∑ i : Fin n, v i * (c : Fin n → F) i)) * Fv v) =
      ∑ c : C, ∑ v : Fin n → F,
        ψ (∑ i : Fin n, v i * (c : Fin n → F) i) * Fv v := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hinner : ∀ c : C,
      (∑ v : Fin n → F, ψ (∑ i : Fin n, v i * (c : Fin n → F) i) * Fv v) =
        x' ^ (n - hammingWt (c : Fin n → F)) * y' ^ hammingWt (c : Fin n → F) := by
    intro c
    have h1 := sum_over_all_vectors (ψ := ψ) hprim (c : Fin n → F) x y
    rw [h1]
    have hprod : (∏ i : Fin n,
          (∑ a : F, ψ ((c : Fin n → F) i * a) * (if a = 0 then x else y))) =
        ∏ i : Fin n, (if (c : Fin n → F) i = 0 then x' else y') := by
      apply Finset.prod_congr rfl
      intro i _
      rw [sum_char_coord hprim ((c : Fin n → F) i) x y]
    rw [hprod, prod_ite_eq_pow x' y' (c : Fin n → F)]
  have hinner_sum : (∑ c : C, ∑ v : Fin n → F,
        ψ (∑ i : Fin n, v i * (c : Fin n → F) i) * Fv v) =
      weightEnum C x' y' := by
    rw [weightEnum]
    exact Finset.sum_congr rfl (fun c _ => hinner c)
  have hmain : (Nat.card C : ℂ) * weightEnum (dualCode C) x y = weightEnum C x' y' := by
    rw [hLdouble, hswap, hinner_sum]
  have hcard_ne : (Nat.card C : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : C)⟩).ne'
  rw [← hmain]
  rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

end MacWilliams
