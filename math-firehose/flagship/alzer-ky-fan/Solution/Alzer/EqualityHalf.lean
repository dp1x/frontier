import Solution.Alzer.PsiAlgebra
import Solution.Alzer.Variation

open scoped BigOperators

namespace Alzer

theorem minimizer_constant_of_half {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1 / 2)
    {z : Fin n → ℝ} (hzK : z ∈ K x) (hzmin : IsMinOn F (K x) z)
    (hcase1 : ∃ i0 : Fin n, z i0 = 1 / 2) :
    ∀ i j : Fin n, z i = z j := by
  classical
  have hzpos : ∀ k, 0 < z k := no_zero hn x hx hzK hzmin
  have hzhalf : ∀ k, z k ≤ 1 / 2 := fun k => (hzK.1 k).2
  let Gx : ℝ := akG z
  let Gy : ℝ := akG (fun k => 1 - z k)
  have hGy_pos : 0 < Gy :=
    akG_pos (fun k => 1 - z k) (fun k => by linarith [hzhalf k])
  let rfun : Fin n → ℝ := fun k => z k / (1 - z k)
  have hrpos : ∀ k, 0 < rfun k := by
    intro k
    dsimp [rfun]
    exact div_pos (hzpos k) (by linarith [hzhalf k])
  have hr_lt_one : ∀ k, z k < 1 / 2 → rfun k < 1 := by
    intro k hk
    have h1k : 0 < 1 - z k := by linarith [hzhalf k]
    dsimp [rfun]
    rw [div_lt_one h1k]
    linarith
  have hr_one : ∀ k, z k = 1 / 2 → rfun k = 1 := by
    intro k hk
    dsimp [rfun]
    rw [hk]
    norm_num
  have hrinj : ∀ a b : Fin n, rfun a = rfun b → z a = z b := by
    intro a b h
    dsimp [rfun] at h
    have h1a : 0 < 1 - z a := by linarith [hzhalf a]
    have h1b : 0 < 1 - z b := by linarith [hzhalf b]
    have hcross := (div_eq_div_iff_pos h1a h1b).mp h
    nlinarith [hcross]
  have hr_mono : ∀ a b : Fin n, z a ≤ z b → rfun a ≤ rfun b := by
    intro a b hle
    have h1a : 0 < 1 - z a := by linarith [hzhalf a]
    have h1b : 0 < 1 - z b := by linarith [hzhalf b]
    dsimp [rfun]
    rw [div_le_div_iff_pos h1a h1b]
    nlinarith [hle]
  let P : ℝ := ∏ k : Fin n, rfun k
  have hP_pos : 0 < P := Finset.prod_pos fun k _ => hrpos k
  have hrho_eq : Gx / Gy = P ^ ((n : ℝ)⁻¹) := by
    have hdiv := akG_div z (fun k => 1 - z k)
      (fun k => le_of_lt (hzpos k)) (fun k => by linarith [hzhalf k])
    have hG : akG rfun = Gx / Gy := by
      dsimp [rfun, Gx, Gy]
      exact hdiv
    rw [← hG]
    rfl
  have hrho_pow : (Gx / Gy) ^ n = P := by
    rw [hrho_eq]
    exact Real.rpow_inv_natCast_pow (le_of_lt hP_pos) (Nat.ne_of_gt hn)
  rcases hcase1 with ⟨i0, hi0⟩
  have hri0 : rfun i0 = 1 := hr_one i0 hi0
  have hAllEq : ∀ k, z k = 1 / 2 := by
    by_contra hnot
    have hexlt : ∃ k, z k < 1 / 2 := by
      by_contra hnone
      apply hnot
      intro k
      have hle := hzhalf k
      have hnotlt : ¬ z k < 1 / 2 := fun h => hnone ⟨k, h⟩
      exact le_antisymm hle (le_of_not_gt hnotlt)
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact Finset.univ_nonempty
    obtain ⟨imin, -, himin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin n)) z huniv_ne
    have himin_le : ∀ k, z imin ≤ z k := fun k => himin k (Finset.mem_univ k)
    have himin_lt : z imin < 1 / 2 := by
      rcases hexlt with ⟨k, hk⟩
      exact lt_of_le_of_lt (himin_le k) hk
    have hneq_i0 : imin ≠ i0 := by
      intro h
      subst h
      rw [hi0] at himin_lt
      linarith
    have hpsi_le := psi_le_of_isMinOn hn x hx hzK hzmin imin i0 hneq_i0 himin_lt
    have hpsi_le' : psi Gx Gy (z imin) ≤ psi Gx Gy (1 / 2) := by
      simpa [hi0] using hpsi_le
    have hratio_le : Gx / Gy ≤ rfun imin := by
      have h := (psi_le_iff (Gx := Gx) (Gy := Gy) hGy_pos (hzpos imin)
        himin_lt (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)).mp hpsi_le'
      have hright : (z imin / (1 - z imin)) * ((1 / 2) / (1 - 1 / 2)) = rfun imin := by
        dsimp [rfun]
        norm_num
      rw [hright] at h
      exact h
    have hri_lt_one : rfun imin < 1 := hr_lt_one imin himin_lt
    have hprod_gt : rfun imin ^ n < P := by
      have hj_erase : i0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i0
      have hsplit : rfun i0 * (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i0, rfun k) = P := by
        dsimp [P]
        exact Finset.mul_prod_erase Finset.univ rfun (Finset.mem_univ i0)
      have hcard : ((Finset.univ : Finset (Fin n)).erase i0).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
          Fintype.card_fin]
      have hrest_ge : rfun imin ^ (n - 1) ≤
          ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i0, rfun k := by
        calc
          rfun imin ^ (n - 1) = ∏ _k ∈ (Finset.univ : Finset (Fin n)).erase i0,
              rfun imin := by
            rw [Finset.prod_const, hcard]
          _ ≤ ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i0, rfun k := by
            refine Finset.prod_le_prod ?_ ?_
            · intro k _
              exact le_of_lt (hrpos imin)
            · intro k _
              exact hr_mono imin k (himin_le k)
      have hn1 : 1 ≤ n := by omega
      have hpow_n : rfun imin ^ n = rfun imin ^ (n - 1) * rfun imin := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1]
        rw [pow_succ]
      have hri_pow_pos : 0 < rfun imin ^ (n - 1) := pow_pos (hrpos imin) _
      have hstep1 : rfun imin ^ (n - 1) * rfun imin < rfun imin ^ (n - 1) * 1 :=
        mul_lt_mul_of_pos_left hri_lt_one hri_pow_pos
      have hstep2 : rfun imin ^ (n - 1) * 1 ≤
          rfun i0 * (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i0, rfun k) := by
        rw [hri0, one_mul, mul_one]
        exact hrest_ge
      calc
        rfun imin ^ n = rfun imin ^ (n - 1) * rfun imin := hpow_n
        _ < rfun imin ^ (n - 1) * 1 := hstep1
        _ ≤ rfun i0 * (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i0, rfun k) := hstep2
        _ = P := hsplit
    have hri_lt_rho : rfun imin < Gx / Gy := by
      have hp_pos : 0 < ((n : ℝ)⁻¹) := inv_pos.mpr (by exact_mod_cast hn)
      have hpow_lt : (rfun imin ^ n) ^ ((n : ℝ)⁻¹) < P ^ ((n : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (le_of_lt (pow_pos (hrpos imin) n)) hprod_gt hp_pos
      have hleft : (rfun imin ^ n) ^ ((n : ℝ)⁻¹) = rfun imin :=
        Real.pow_rpow_inv_natCast (le_of_lt (hrpos imin)) (Nat.ne_of_gt hn)
      rw [hleft, ← hrho_eq] at hpow_lt
      exact hpow_lt
    linarith
  intro a b
  rw [hAllEq a, hAllEq b]

end Alzer
