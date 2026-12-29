import Mathlib

namespace ReverseCS

private lemma sum_defect_eq {n : ℕ} (m M : ℝ) (a b : Fin n → ℝ) :
    ∑ i : Fin n, (b i - m * a i) * (M * a i - b i) =
      (m + M) * (∑ i : Fin n, a i * b i) -
        ((∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2)) := by
  have hpt : ∀ i : Fin n,
      (b i - m * a i) * (M * a i - b i) =
        (m + M) * (a i * b i) - b i ^ 2 - m * M * a i ^ 2 := fun i => by ring
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma diaz_metcalf {n : ℕ} (m M : ℝ) (a b : Fin n → ℝ)
    (h : ∀ i : Fin n, 0 ≤ (b i - m * a i) * (M * a i - b i)) :
    (∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2) ≤
      (m + M) * (∑ i : Fin n, a i * b i) ∧
    ((∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2) =
      (m + M) * (∑ i : Fin n, a i * b i) ↔
      ∀ i : Fin n, b i = m * a i ∨ b i = M * a i) := by
  have hsum : 0 ≤ ∑ i : Fin n, (b i - m * a i) * (M * a i - b i) :=
    Finset.sum_nonneg fun i _ => h i
  have heq := sum_defect_eq m M a b
  refine ⟨by linarith only [hsum, heq], ?_⟩
  constructor
  · intro h0 i
    have hsz : ∑ j : Fin n, (b j - m * a j) * (M * a j - b j) = 0 := by linarith only [heq, h0]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h j).mp hsz i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hzero with h1 | h2
    · left; linarith only [h1]
    · right; linarith only [h2]
  · intro hall
    have hsz : ∑ j : Fin n, (b j - m * a j) * (M * a j - b j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rcases hall j with h1 | h2
        · rw [h1]; ring
        · rw [h2]; ring
    linarith only [heq, hsz]

private lemma mul_le_div_four_sq {m M A B C : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlin : B + m * M * A ≤ (m + M) * C) :
    A * B ≤ (m + M) ^ 2 / (4 * m * M) * C ^ 2 := by
  have hden : 0 < 4 * m * M := by positivity
  have h1 : 4 * m * M * (A * B) ≤ (B + m * M * A) ^ 2 := by
    have hdiff : (B + m * M * A) ^ 2 - 4 * m * M * (A * B) =
        (B - m * M * A) ^ 2 := by ring
    linarith only [hdiff, sq_nonneg (B - m * M * A)]
  have h2 : (B + m * M * A) ^ 2 ≤ ((m + M) * C) ^ 2 := by
    have hX : 0 ≤ B + m * M * A :=
      add_nonneg hB (mul_nonneg (mul_nonneg hm.le hM.le) hA)
    have hY : 0 ≤ (m + M) * C := mul_nonneg (add_pos hm hM).le hC
    have hprod : 0 ≤ (((m + M) * C) - (B + m * M * A)) *
        (((m + M) * C) + (B + m * M * A)) :=
      mul_nonneg (sub_nonneg.mpr hlin) (add_nonneg hY hX)
    have hdiff : ((m + M) * C) ^ 2 - (B + m * M * A) ^ 2 =
        (((m + M) * C) - (B + m * M * A)) *
          (((m + M) * C) + (B + m * M * A)) := by ring
    linarith only [hprod, hdiff]
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith only [h1, h2]

private lemma polya_szego {n : ℕ} (m₁ M₁ m₂ M₂ : ℝ) (a b : Fin n → ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ i : Fin n, m₁ ≤ a i ∧ a i ≤ M₁)
    (hb : ∀ i : Fin n, m₂ ≤ b i ∧ b i ≤ M₂) :
    (∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, b i ^ 2) ≤
      (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) *
        (∑ i : Fin n, a i * b i) ^ 2 := by
  by_cases hn : n = 0
  · subst n; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hM₁ : 0 < M₁ := lt_of_lt_of_le hm₁ ((ha ⟨0, hpos⟩).1.trans (ha ⟨0, hpos⟩).2)
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hm₂ ((hb ⟨0, hpos⟩).1.trans (hb ⟨0, hpos⟩).2)
    have hdm := (diaz_metcalf (m₂ / M₁) (M₂ / m₁) a b fun i => by
      have ha1 := (ha i).1; have ha2 := (ha i).2
      have hb1 := (hb i).1; have hb2 := (hb i).2
      have hL : (m₂ / M₁) * a i ≤ b i := by
        calc (m₂ / M₁) * a i ≤ (m₂ / M₁) * M₁ :=
              mul_le_mul_of_nonneg_left ha2 (div_nonneg hm₂.le hM₁.le)
          _ = m₂ := div_mul_cancel₀ m₂ hM₁.ne'
          _ ≤ b i := hb1
      have hR : b i ≤ (M₂ / m₁) * a i := by
        calc b i ≤ M₂ := hb2
          _ = (M₂ / m₁) * m₁ := (div_mul_cancel₀ M₂ hm₁.ne').symm
          _ ≤ (M₂ / m₁) * a i :=
              mul_le_mul_of_nonneg_left ha1 (div_nonneg hM₂.le hm₁.le)
      exact mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)).1
    have hA : 0 ≤ ∑ i : Fin n, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
    have hB : 0 ≤ ∑ i : Fin n, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (b i)
    have hC : 0 ≤ ∑ i : Fin n, a i * b i := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hm₁.le.trans (ha i).1) (hm₂.le.trans (hb i).1)
    have hstep := mul_le_div_four_sq (div_pos hm₂ hM₁) (div_pos hM₂ hm₁) hA hB hC hdm
    have hconst : (m₂ / M₁ + M₂ / m₁) ^ 2 / (4 * (m₂ / M₁) * (M₂ / m₁)) =
        (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) := by
      field_simp [hm₁.ne', hm₂.ne', hM₁.ne', hM₂.ne'] <;> ring
    rw [hconst] at hstep
    exact hstep

private lemma kantorovich {n : ℕ} (m M : ℝ) (w x : Fin n → ℝ)
    (hm : 0 < m) (hw : ∀ i : Fin n, 0 ≤ w i) (hx : ∀ i : Fin n, m ≤ x i ∧ x i ≤ M) :
    (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤
      (m + M) ^ 2 / (4 * m * M) * (∑ i : Fin n, w i) ^ 2 := by
  by_cases hn : n = 0
  · subst n; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hM : 0 < M := lt_of_lt_of_le hm ((hx ⟨0, hpos⟩).1.trans (hx ⟨0, hpos⟩).2)
    let u : Fin n → ℝ := fun i => Real.sqrt (w i / x i)
    let v : Fin n → ℝ := fun i => Real.sqrt (w i * x i)
    have hxpos : ∀ i : Fin n, 0 < x i := fun i => lt_of_lt_of_le hm (hx i).1
    have hu2 : ∀ i : Fin n, u i ^ 2 = w i / x i := fun i =>
      Real.sq_sqrt (div_nonneg (hw i) (hxpos i).le)
    have hv2 : ∀ i : Fin n, v i ^ 2 = w i * x i := fun i =>
      Real.sq_sqrt (mul_nonneg (hw i) (hxpos i).le)
    have huv : ∀ i : Fin n, u i * v i = w i := fun i => by
      dsimp only [u, v]
      rw [← Real.sqrt_mul (div_nonneg (hw i) (hxpos i).le)]
      have heq : w i / x i * (w i * x i) = w i ^ 2 := by
        field_simp [(hxpos i).ne'] <;> ring
      rw [heq, Real.sqrt_sq (hw i)]
    have hvu : ∀ i : Fin n, v i = x i * u i := fun i => by
      dsimp only [u, v]
      have heq : w i * x i = x i ^ 2 * (w i / x i) := by
        field_simp [(hxpos i).ne'] <;> ring
      rw [heq, Real.sqrt_mul (sq_nonneg (x i)), Real.sqrt_sq (hxpos i).le]
    have hdm := (diaz_metcalf m M u v fun i => by
      rw [hvu i]
      have hfac : (x i * u i - m * u i) * (M * u i - x i * u i) =
          (x i - m) * (M - x i) * u i ^ 2 := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx i).1) (sub_nonneg.mpr (hx i).2))
        (sq_nonneg (u i))).1
    have hstep := mul_le_div_four_sq hm hM
      (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
      (Finset.sum_nonneg fun i _ => sq_nonneg (v i))
      (Finset.sum_nonneg fun i _ => hw i)
      (by simpa only [huv] using hdm)
    simp only [hu2, hv2, huv] at hstep
    rw [mul_comm] at hstep
    exact hstep

private lemma schweitzer {n : ℕ} (m M : ℝ) (x : Fin n → ℝ)
    (hm : 0 < m) (hx : ∀ i : Fin n, m ≤ x i ∧ x i ≤ M) :
    (∑ i : Fin n, x i) * (∑ i : Fin n, (x i)⁻¹) ≤
      (m + M) ^ 2 / (4 * m * M) * (n : ℝ) ^ 2 := by
  have hk := kantorovich m M (fun _ => 1) x hm (fun _ => zero_le_one) hx
  simpa only [one_mul, one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hk

private lemma cassels {n : ℕ} (m M : ℝ) (w a b : Fin n → ℝ)
    (hm : 0 < m) (hw : ∀ i : Fin n, 0 ≤ w i) (hb : ∀ i : Fin n, 0 < b i)
    (hr : ∀ i : Fin n, m ≤ a i / b i ∧ a i / b i ≤ M) :
    (∑ i : Fin n, w i * a i ^ 2) * (∑ i : Fin n, w i * b i ^ 2) ≤
      (m + M) ^ 2 / (4 * m * M) * (∑ i : Fin n, w i * a i * b i) ^ 2 := by
  by_cases hn : n = 0
  · subst n; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hM : 0 < M := lt_of_lt_of_le hm ((hr ⟨0, hpos⟩).1.trans (hr ⟨0, hpos⟩).2)
    let u : Fin n → ℝ := fun i => Real.sqrt (w i) * b i
    let v : Fin n → ℝ := fun i => Real.sqrt (w i) * a i
    have hu2 : ∀ i : Fin n, u i ^ 2 = w i * b i ^ 2 := fun i => by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt (hw i)]
    have hv2 : ∀ i : Fin n, v i ^ 2 = w i * a i ^ 2 := fun i => by
      dsimp only [v]; rw [mul_pow, Real.sq_sqrt (hw i)]
    have huv : ∀ i : Fin n, u i * v i = w i * a i * b i := fun i => by
      dsimp only [u, v]
      have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := by
        rw [← sq, Real.sq_sqrt (hw i)]
      calc Real.sqrt (w i) * b i * (Real.sqrt (w i) * a i)
          = Real.sqrt (w i) * Real.sqrt (w i) * a i * b i := by ring
        _ = w i * a i * b i := by rw [hsq]
    have hdm := (diaz_metcalf m M u v fun i => by
      have h1 : m * b i ≤ a i := (le_div_iff₀ (hb i)).mp (hr i).1
      have h2 : a i ≤ M * b i := (div_le_iff₀ (hb i)).mp (hr i).2
      have hL : m * u i ≤ v i := by
        dsimp only [u, v]
        nlinarith only [h1, Real.sqrt_nonneg (w i)]
      have hR : v i ≤ M * u i := by
        dsimp only [u, v]
        nlinarith only [h2, Real.sqrt_nonneg (w i)]
      exact mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)).1
    have hC : 0 ≤ ∑ i : Fin n, u i * v i := Finset.sum_nonneg fun i _ => by
      rw [huv i]
      have ha_nn : 0 ≤ a i := le_trans (mul_nonneg hm.le (hb i).le) ((le_div_iff₀ (hb i)).mp (hr i).1)
      exact mul_nonneg (mul_nonneg (hw i) ha_nn) (hb i).le
    have hstep := mul_le_div_four_sq hm hM
      (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
      (Finset.sum_nonneg fun i _ => sq_nonneg (v i))
      hC hdm
    simp only [hu2, hv2, huv] at hstep
    rw [mul_comm] at hstep
    exact hstep

theorem reverse_cauchy_schwarz_suite :
    (∀ {n : ℕ} (m M : ℝ) (a b : Fin n → ℝ),
      (∀ i : Fin n, 0 ≤ (b i - m * a i) * (M * a i - b i)) →
      (∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2) ≤
        (m + M) * (∑ i : Fin n, a i * b i) ∧
      ((∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2) =
        (m + M) * (∑ i : Fin n, a i * b i) ↔
        ∀ i : Fin n, b i = m * a i ∨ b i = M * a i)) ∧
    (∀ {n : ℕ} (m₁ M₁ m₂ M₂ : ℝ) (a b : Fin n → ℝ),
      0 < m₁ → 0 < m₂ →
      (∀ i : Fin n, m₁ ≤ a i ∧ a i ≤ M₁) →
      (∀ i : Fin n, m₂ ≤ b i ∧ b i ≤ M₂) →
      (∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, b i ^ 2) ≤
        (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) *
          (∑ i : Fin n, a i * b i) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (w x : Fin n → ℝ),
      0 < m → (∀ i : Fin n, 0 ≤ w i) → (∀ i : Fin n, m ≤ x i ∧ x i ≤ M) →
      (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤
        (m + M) ^ 2 / (4 * m * M) * (∑ i : Fin n, w i) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (x : Fin n → ℝ),
      0 < m → (∀ i : Fin n, m ≤ x i ∧ x i ≤ M) →
      (∑ i : Fin n, x i) * (∑ i : Fin n, (x i)⁻¹) ≤
        (m + M) ^ 2 / (4 * m * M) * (n : ℝ) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (w a b : Fin n → ℝ),
      0 < m → (∀ i : Fin n, 0 ≤ w i) → (∀ i : Fin n, 0 < b i) →
      (∀ i : Fin n, m ≤ a i / b i ∧ a i / b i ≤ M) →
      (∑ i : Fin n, w i * a i ^ 2) * (∑ i : Fin n, w i * b i ^ 2) ≤
        (m + M) ^ 2 / (4 * m * M) * (∑ i : Fin n, w i * a i * b i) ^ 2) :=
  ⟨fun m M a b h => diaz_metcalf m M a b h,
   fun m₁ M₁ m₂ M₂ a b hm₁ hm₂ ha hb => polya_szego m₁ M₁ m₂ M₂ a b hm₁ hm₂ ha hb,
   fun m M w x hm hw hx => kantorovich m M w x hm hw hx,
   fun m M x hm hx => schweitzer m M x hm hx,
   fun m M w a b hm hw hb hr => cassels m M w a b hm hw hb hr⟩

end ReverseCS
