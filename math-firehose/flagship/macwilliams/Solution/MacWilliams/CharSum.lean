import Solution.MacWilliams.Basic

open scoped Classical

/-!
# Additive characters and orthogonality sums

Construction of a nontrivial additive character of a finite field into `ℂ`,
the single-coordinate character transform, submodule orthogonality, and the
product formula over `Fin n → F`.
-/

namespace MacWilliams

open LinearMap

/-- There is a primitive additive character from any finite field to `ℂ`. -/
theorem exists_fieldChar (F : Type*) [Field F] [Fintype F] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 ∧ AddChar.IsPrimitive ψ ∧
      ∀ u : F, (∑ a : F, ψ (u * a)) =
        if u = 0 then (Fintype.card F : ℂ) else 0 := by
  classical
  let p := ringChar F
  haveI hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI hnz : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  let ψ : AddChar F ℂ := AddChar.traceChar F hζ
  have hne : ψ ≠ 1 := AddChar.traceChar_ne_one hζ
  have hprim : AddChar.IsPrimitive ψ := AddChar.isPrimitive_traceChar hζ
  refine ⟨ψ, hne, hprim, ?_⟩
  intro u
  calc (∑ a : F, ψ (u * a))
      = ∑ a : F, ψ (a * u) :=
          Finset.sum_congr rfl (fun a _ => by rw [mul_comm])
    _ = ↑(if u = 0 then Fintype.card F else 0) := AddChar.sum_mulShift u hprim
    _ = if u = 0 then (Fintype.card F : ℂ) else 0 := by
          split_ifs <;> simp

/-- Single-coordinate character transform. -/
theorem sum_char_coord {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ}
    (hprim : AddChar.IsPrimitive ψ) (u : F) (x y : ℂ) :
    (∑ a : F, ψ (u * a) * (if a = 0 then x else y)) =
      if u = 0 then x + ((Fintype.card F : ℂ) - 1) * y else x - y := by
  classical
  have hS : (∑ a : F, ψ (u * a)) = if u = 0 then (Fintype.card F : ℂ) else 0 := by
    calc (∑ a : F, ψ (u * a))
        = ∑ a : F, ψ (a * u) :=
            Finset.sum_congr rfl (fun a _ => by rw [mul_comm])
      _ = ↑(if u = 0 then Fintype.card F else 0) := AddChar.sum_mulShift u hprim
      _ = if u = 0 then (Fintype.card F : ℂ) else 0 := by
            split_ifs <;> simp
  have hsplit : ∀ a : F, (if a = 0 then x else y) = y + (if a = 0 then x - y else 0) := by
    intro a
    by_cases h : a = 0 <;> simp [h]
  calc (∑ a : F, ψ (u * a) * (if a = 0 then x else y))
      = ∑ a : F, (ψ (u * a) * y + ψ (u * a) * (if a = 0 then x - y else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hsplit a]
          ring
    _ = (∑ a : F, ψ (u * a) * y) +
          ∑ a : F, ψ (u * a) * (if a = 0 then x - y else 0) := by
          rw [Finset.sum_add_distrib]
    _ = y * (∑ a : F, ψ (u * a)) + (x - y) := by
          congr 1
          · rw [← Finset.sum_mul, mul_comm]
          · rw [Finset.sum_eq_single (0 : F)]
            · simp
            · intro b _ hb
              simp [hb]
            · intro h
              simp at h
    _ = _ := by
          rw [hS]
          by_cases hu : u = 0
          · rw [if_pos hu, if_pos hu]
            ring
          · rw [if_neg hu, if_neg hu]
            ring

/-- Orthogonality sum over a linear code `C`, using a nontrivial additive character. -/
theorem sum_over_submodule_char {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ψ : AddChar F ℂ} (hne : ψ ≠ 1) (hprim : AddChar.IsPrimitive ψ)
    (C : Submodule F (Fin n → F)) (v : Fin n → F) :
    (∑ c : C, ψ (∑ i : Fin n, v i * (c : Fin n → F) i)) =
      if v ∈ dualCode C then (Nat.card C : ℂ) else 0 := by
  classical
  let S : C → F := fun c => ∑ i : Fin n, v i * (c : Fin n → F) i
  have hS_add : ∀ c c' : C, S (c + c') = S c + S c' := by
    intro c c'
    simp only [S, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hS_smul : ∀ (a : F) (c : C), S (a • c) = a * S c := by
    intro a c
    simp only [S, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    ring
  by_cases hv : v ∈ dualCode C
  · rw [if_pos hv]
    have hterm : ∀ c : C, ψ (S c) = 1 := by
      intro c
      have h0 : S c = 0 := by
        change (∑ i : Fin n, v i * (c : Fin n → F) i) = 0
        exact hv (c : Fin n → F) c.2
      rw [h0, AddChar.map_zero_eq_one]
    calc (∑ c : C, ψ (S c)) = ∑ c : C, (1 : ℂ) :=
          Finset.sum_congr rfl (fun c _ => hterm c)
      _ = (Nat.card C : ℂ) := by
          rw [Nat.card_eq_fintype_card]
          simp
  · rw [if_neg hv]
    have hex : ∃ c₀ : C, S c₀ ≠ 0 := by
      by_contra h
      apply hv
      intro c hc
      by_contra hne0
      exact h ⟨⟨c, hc⟩, hne0⟩
    obtain ⟨c₀, hc₀⟩ := hex
    obtain ⟨a₀, ha₀⟩ := AddChar.ne_one_iff.mp hne
    let c₁ : C := (a₀ * (S c₀)⁻¹) • c₀
    have hSc1 : S c₁ = a₀ := by
      change S ((a₀ * (S c₀)⁻¹) • c₀) = a₀
      rw [hS_smul, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
    have hshift : (∑ c : C, ψ (S (c + c₁))) = ∑ c : C, ψ (S c) := by
      refine Fintype.sum_equiv (Equiv.addRight c₁)
        (fun c : C => ψ (S (c + c₁))) (fun c : C => ψ (S c)) ?_
      intro c
      rfl
    have hfactor : ∀ c : C, ψ (S (c + c₁)) = ψ (S c) * ψ a₀ := by
      intro c
      rw [hS_add, hSc1, AddChar.map_add_eq_mul]
    have hsum_eq : (∑ c : C, ψ (S (c + c₁))) = (∑ c : C, ψ (S c)) * ψ a₀ := by
      rw [Finset.sum_congr rfl (fun c _ => hfactor c), Finset.sum_mul]
    have hself : (∑ c : C, ψ (S c)) = (∑ c : C, ψ (S c)) * ψ a₀ := by
      rw [← hsum_eq, hshift]
    have hzero : (∑ c : C, ψ (S c)) * (1 - ψ a₀) = 0 := by
      rw [mul_sub, mul_one, sub_eq_zero]
      exact hself
    have hne1 : (1 : ℂ) - ψ a₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm ha₀)
    exact (mul_eq_zero.mp hzero).resolve_right hne1

/-- Sum over all vectors of the character-weighted weight monomial. -/
theorem sum_over_all_vectors {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ψ : AddChar F ℂ} (hprim : AddChar.IsPrimitive ψ) (c : Fin n → F) (x y : ℂ) :
    (∑ v : Fin n → F, ψ (∑ i : Fin n, v i * c i) *
        (x ^ (n - hammingWt v) * y ^ hammingWt v)) =
      ∏ i : Fin n, (∑ a : F, ψ (c i * a) * (if a = 0 then x else y)) := by
  classical
  let g : ∀ i : Fin n, F → ℂ := fun i a => ψ (c i * a) * (if a = 0 then x else y)
  have hprod : ∀ v : Fin n → F,
      ψ (∑ i : Fin n, v i * c i) * (x ^ (n - hammingWt v) * y ^ hammingWt v) =
        ∏ i : Fin n, g i (v i) := by
    intro v
    have hsum : ψ (∑ i : Fin n, v i * c i) = ∏ i : Fin n, ψ (v i * c i) :=
      char_map_sum_univ (fun i => v i * c i)
    have hpow : x ^ (n - hammingWt v) * y ^ hammingWt v =
        ∏ i : Fin n, (if v i = 0 then x else y) :=
      (prod_ite_eq_pow x y v).symm
    rw [hsum, hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [g]
    rw [mul_comm (v i) (c i)]
  calc (∑ v : Fin n → F, ψ (∑ i : Fin n, v i * c i) *
        (x ^ (n - hammingWt v) * y ^ hammingWt v))
      = ∑ v : Fin n → F, ∏ i : Fin n, g i (v i) :=
          Finset.sum_congr rfl (fun v _ => hprod v)
    _ = ∏ i : Fin n, ∑ a : F, g i a := (Fintype.prod_sum g).symm

end MacWilliams
