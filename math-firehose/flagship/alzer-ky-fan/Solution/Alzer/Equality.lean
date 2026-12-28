import Solution.Alzer.PsiAlgebra
import Solution.Alzer.EqualityHalf

open scoped BigOperators

namespace Alzer

theorem minimizer_constant {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1 / 2)
    {z : Fin n → ℝ} (hzK : z ∈ K x) (hzmin : IsMinOn F (K x) z) :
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
  by_cases hcase1 : ∃ i0 : Fin n, z i0 = 1 / 2
  · exact minimizer_constant_of_half hn x hx hzK hzmin hcase1
  · have hlt : ∀ k, z k < 1 / 2 := by
      intro k
      have hle : z k ≤ 1 / 2 := hzhalf k
      have hne : z k ≠ 1 / 2 := fun h => hcase1 ⟨k, h⟩
      exact lt_of_le_of_ne hle hne
    by_contra hnot
    have hex_neq : ∃ a b : Fin n, z a ≠ z b := by
      by_contra hnone
      apply hnot
      intro a b
      by_contra hab
      exact hnone ⟨a, b, hab⟩
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact Finset.univ_nonempty
    obtain ⟨imin, -, himin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin n)) z huniv_ne
    obtain ⟨jmax, -, hjmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n)) z huniv_ne
    have himin_le : ∀ k, z imin ≤ z k := fun k => himin k (Finset.mem_univ k)
    have hjmax_ge : ∀ k, z k ≤ z jmax := fun k => hjmax k (Finset.mem_univ k)
    let α : ℝ := z imin
    let β : ℝ := z jmax
    have hα_le_β : α ≤ β := himin_le jmax
    have hα_lt_β : α < β := by
      rcases lt_or_eq_of_le hα_le_β with h | h
      · exact h
      · exfalso
        have hall : ∀ k, z k = α := by
          intro k
          have h1 := himin_le k
          have h2 := hjmax_ge k
          dsimp [α, β] at h h1 h2
          rw [h] at h2
          exact le_antisymm h2 h1
        rcases hex_neq with ⟨a, b, hab⟩
        exact hab ((hall a).trans (hall b).symm)
    have hpsi_eq_all : ∀ a b : Fin n, psi Gx Gy (z a) = psi Gx Gy (z b) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        rfl
      · apply le_antisymm
        · exact psi_le_of_isMinOn hn x hx hzK hzmin a b hab (hlt a)
        · exact psi_le_of_isMinOn hn x hx hzK hzmin b a hab.symm (hlt b)
    have hpsi_αβ : psi Gx Gy α = psi Gx Gy β := by
      dsimp [α, β]
      exact hpsi_eq_all imin jmax
    have hα_lt_half : α < 1 / 2 := by dsimp [α]; exact hlt imin
    have hβ_le_half : β ≤ 1 / 2 := by dsimp [β]; exact le_of_lt (hlt jmax)
    have hrα_pos : 0 < rfun imin := hrpos imin
    have hrβ_pos : 0 < rfun jmax := hrpos jmax
    have hrα_lt1 : rfun imin < 1 := by
      dsimp [α] at hα_lt_half
      exact hr_lt_one imin hα_lt_half
    have hrβ_lt1 : rfun jmax < 1 := hr_lt_one jmax (hlt jmax)
    have hr_eq : Gx / Gy = rfun imin * rfun jmax := by
      have h := (psi_eq_iff (Gx := Gx) (Gy := Gy) hGy_pos (hzpos imin)
        hα_lt_β hβ_le_half).mp hpsi_αβ
      dsimp [α, β] at h
      simpa [rfun] using h
    have hP_eq : P = rfun imin ^ n * rfun jmax ^ n := by
      have h1 := hrho_pow
      rw [hr_eq, mul_pow] at h1
      exact h1.symm
    have hdich : ∀ k, z k = α ∨ z k = β := by
      intro k
      by_cases hkα : z k = α
      · exact Or.inl hkα
      · right
        have hα_le_k : α ≤ z k := himin_le k
        have hα_lt_k : α < z k := lt_of_le_of_ne hα_le_k (Ne.symm hkα)
        have hpsi_k : psi Gx Gy (z k) = psi Gx Gy α := hpsi_eq_all k imin
        have hpsi_k' : psi Gx Gy α = psi Gx Gy (z k) := hpsi_k.symm
        have hk_le_half : z k ≤ 1 / 2 := le_of_lt (hlt k)
        have h := (psi_eq_iff (Gx := Gx) (Gy := Gy) hGy_pos (hzpos imin)
          hα_lt_k hk_le_half).mp hpsi_k'
        have hcancel : rfun imin * rfun jmax = rfun imin * rfun k := by
          rw [← hr_eq]
          simpa [rfun] using h
        have hjk : rfun jmax = rfun k := (mul_left_cancel₀ (ne_of_gt hrα_pos)) hcancel
        have hzkβ : z k = z jmax := hrinj k jmax hjk.symm
        dsimp [β]
        exact hzkβ
    let Sα : Finset (Fin n) := Finset.univ.filter (fun k => z k = α)
    let Sβ : Finset (Fin n) := Finset.univ.filter (fun k => ¬ z k = α)
    let p : ℕ := Sα.card
    let q : ℕ := Sβ.card
    have hi_mem_Sα : imin ∈ Sα :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ imin, rfl⟩
    have hp_pos : 0 < p := Finset.card_pos.mpr ⟨imin, hi_mem_Sα⟩
    have hj_mem_Sβ : jmax ∈ Sβ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ jmax, ?_⟩
      intro h
      have h' : β = α := h
      linarith [hα_lt_β, h']
    have hq_pos : 0 < q := Finset.card_pos.mpr ⟨jmax, hj_mem_Sβ⟩
    have hpq : p + q = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun k => z k = α)
      dsimp [p, q, Sα, Sβ]
      rw [h, Finset.card_univ, Fintype.card_fin]
    have hprod_Sα : (∏ k ∈ Sα, rfun k) = rfun imin ^ p := by
      calc
        (∏ k ∈ Sα, rfun k) = ∏ _k ∈ Sα, rfun imin := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hzk : z k = α := (Finset.mem_filter.mp hk).2
          have hzk' : z k = z imin := by simpa [α] using hzk
          dsimp [rfun]
          rw [hzk']
        _ = rfun imin ^ p := by
          rw [Finset.prod_const]
          rfl
    have hprod_Sβ : (∏ k ∈ Sβ, rfun k) = rfun jmax ^ q := by
      calc
        (∏ k ∈ Sβ, rfun k) = ∏ _k ∈ Sβ, rfun jmax := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hk_not : ¬ z k = α := (Finset.mem_filter.mp hk).2
          have hkβ : z k = β := by
            rcases hdich k with h | h
            · exact absurd h hk_not
            · exact h
          have hkβ' : z k = z jmax := by simpa [β] using hkβ
          dsimp [rfun]
          rw [hkβ']
        _ = rfun jmax ^ q := by
          rw [Finset.prod_const]
          rfl
    have hprod_pq : P = rfun imin ^ p * rfun jmax ^ q := by
      dsimp [P]
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
        (fun k => z k = α) (fun k => rfun k)
      change (∏ k ∈ Sα, rfun k) * (∏ k ∈ Sβ, rfun k) = ∏ k : Fin n, rfun k at hsplit
      rw [← hsplit, hprod_Sα, hprod_Sβ]
    have hEq : rfun imin ^ p * rfun jmax ^ q = rfun imin ^ n * rfun jmax ^ n := by
      rw [← hprod_pq]
      exact hP_eq.symm
    have hpow_split : rfun imin ^ n * rfun jmax ^ n =
        (rfun imin ^ p * rfun jmax ^ q) * (rfun imin ^ q * rfun jmax ^ p) := by
      rw [hpq, pow_add, pow_add]
      ring
    have hApos : 0 < rfun imin ^ p * rfun jmax ^ q :=
      mul_pos (pow_pos hrα_pos p) (pow_pos hrβ_pos q)
    have hmul_eq : (rfun imin ^ p * rfun jmax ^ q) * 1 =
        (rfun imin ^ p * rfun jmax ^ q) * (rfun imin ^ q * rfun jmax ^ p) := by
      rw [mul_one]
      exact hEq.trans hpow_split
    have hone : 1 = rfun imin ^ q * rfun jmax ^ p :=
      (mul_left_cancel₀ (ne_of_gt hApos)) hmul_eq
    have hαq_lt : rfun imin ^ q < 1 := by
      have h := pow_lt_pow_left₀ hrα_lt1 (le_of_lt hrα_pos) (Nat.ne_of_gt hq_pos)
      simpa using h
    have hβp_lt : rfun jmax ^ p < 1 := by
      have h := pow_lt_pow_left₀ hrβ_lt1 (le_of_lt hrβ_pos) (Nat.ne_of_gt hp_pos)
      simpa using h
    have hprod_lt : rfun imin ^ q * rfun jmax ^ p < 1 := by
      have h1 : rfun imin ^ q * rfun jmax ^ p < 1 * rfun jmax ^ p :=
        mul_lt_mul_of_pos_right hαq_lt (pow_pos hrβ_pos p)
      have h2 : (1 : ℝ) * rfun jmax ^ p < 1 := by simpa using hβp_lt
      exact lt_trans h1 h2
    linarith

end Alzer
