import Mathlib
namespace Schur
private noncomputable def expr (r x y z : ℝ) : ℝ :=
  x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) + z ^ r * (z - x) * (z - y)
private lemma expr_swap12 (r x y z : ℝ) : expr r y x z = expr r x y z := by
  unfold expr; ring
private lemma expr_swap23 (r x y z : ℝ) : expr r x z y = expr r x y z := by
  unfold expr; ring
private lemma wlog_ordered {P : ℝ → ℝ → ℝ → Prop}
    (hs12 : ∀ x y z, P y x z → P x y z)
    (hs23 : ∀ x y z, P x z y → P x y z)
    (hord : ∀ x y z, z ≤ y → y ≤ x → P x y z)
    (x y z : ℝ) : P x y z := by
  by_cases h1 : y ≤ x
  · by_cases h2 : z ≤ y
    · exact hord x y z h2 h1
    · by_cases h3 : z ≤ x
      · exact hs23 x y z (hord x z y (le_of_not_ge h2) h3)
      · exact hs23 x y z (hs12 x z y (hord z x y h1 (le_of_not_ge h3)))
  · by_cases h2 : z ≤ x
    · exact hs12 x y z (hord y x z h2 (le_of_not_ge h1))
    · by_cases h3 : z ≤ y
      · exact hs12 x y z (hs23 y x z (hord y z x (le_of_not_ge h2) h3))
      · exact hs23 x y z (hs12 x z y (hs23 z x y (hord z y x (le_of_not_ge h1) (le_of_not_ge h3))))
private lemma eq_zero_swap12 (a b c : ℝ) :
    (b = a ∧ a = c) ↔ (a = b ∧ b = c) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h1.trans h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h1.trans h2⟩
private lemma eq_zero_swap23 (a b c : ℝ) :
    (a = c ∧ c = b) ↔ (a = b ∧ b = c) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2, h2.symm⟩
private lemma D_swap12 (a b c : ℝ) :
    ((b = a ∧ a = c) ∨ (b = a ∧ c = 0) ∨ (a = c ∧ b = 0) ∨ (c = b ∧ a = 0)) ↔
    ((a = b ∧ b = c) ∨ (a = b ∧ c = 0) ∨ (b = c ∧ a = 0) ∨ (c = a ∧ b = 0)) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h1.trans h2⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h1.trans h2⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
private lemma D_swap23 (a b c : ℝ) :
    ((a = c ∧ c = b) ∨ (a = c ∧ b = 0) ∨ (c = b ∧ a = 0) ∨ (b = a ∧ c = 0)) ↔
    ((a = b ∧ b = c) ∨ (a = b ∧ c = 0) ∨ (b = c ∧ a = 0) ∨ (c = a ∧ b = 0)) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.trans h2, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.trans h2, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
private lemma ordered_nonneg {r x y z : ℝ} (hr : 0 ≤ r)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : 0 ≤ expr r x y z := by
  have hfac : expr r x y z =
      (x - y) * (x ^ r * (x - z) - y ^ r * (y - z)) + z ^ r * (x - z) * (y - z) := by
    unfold expr; ring
  rw [hfac]
  have hy : 0 ≤ y := hz.trans hzy
  have hx : 0 ≤ x := hy.trans hyx
  have hpow : y ^ r ≤ x ^ r := Real.rpow_le_rpow hy hyx hr
  have ht1 : y ^ r * (y - z) ≤ x ^ r * (x - z) :=
    mul_le_mul hpow (by linarith only [hyx]) (sub_nonneg.mpr hzy) (Real.rpow_nonneg hx r)
  have ht2 : 0 ≤ z ^ r * (x - z) * (y - z) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hz r) (by linarith only [hzy, hyx]))
      (sub_nonneg.mpr hzy)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr ht1)) ht2
private lemma ordered_zero_eq {x y z : ℝ} (hzy : z ≤ y) (hyx : y ≤ x) :
    expr 0 x y z = 0 ↔ x = y ∧ y = z := by
  have hfac : expr 0 x y z = (x - y) ^ 2 + (x - z) * (y - z) := by
    unfold expr; simp only [Real.rpow_zero]; ring
  rw [hfac]
  have hA : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have hB : 0 ≤ (x - z) * (y - z) :=
    mul_nonneg (sub_nonneg.mpr (hzy.trans hyx)) (sub_nonneg.mpr hzy)
  constructor
  · intro h
    have hA0 : (x - y) ^ 2 = 0 := by linarith only [h, hA, hB]
    have hB0 : (x - z) * (y - z) = 0 := by linarith only [h, hA, hB]
    have hxy : x = y := by
      have h0 : x - y = 0 := sq_eq_zero_iff.mp hA0
      linarith only [h0]
    have hyz : y = z := by
      have hsq : (y - z) ^ 2 = 0 := by
        have hB0' : (y - z) * (y - z) = 0 := by simpa only [hxy] using hB0
        simpa only [sq] using hB0'
      have h0 : y - z = 0 := sq_eq_zero_iff.mp hsq
      linarith only [h0]
    exact ⟨hxy, hyz⟩
  · rintro ⟨rfl, rfl⟩; ring
private lemma ordered_pos_eq {r x y z : ℝ} (hr : 0 < r)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    expr r x y z = 0 ↔
      (x = y ∧ y = z) ∨ (x = y ∧ z = 0) ∨ (y = z ∧ x = 0) ∨ (z = x ∧ y = 0) := by
  have hfac : expr r x y z =
      (x - y) * (x ^ r * (x - z) - y ^ r * (y - z)) + z ^ r * (x - z) * (y - z) := by
    unfold expr; ring
  have hy : 0 ≤ y := hz.trans hzy
  have hx : 0 ≤ x := hy.trans hyx
  constructor
  · intro h0
    rw [hfac] at h0
    have hpow : y ^ r ≤ x ^ r := Real.rpow_le_rpow hy hyx hr.le
    have hA : 0 ≤ (x - y) * (x ^ r * (x - z) - y ^ r * (y - z)) :=
      mul_nonneg (sub_nonneg.mpr hyx)
        (sub_nonneg.mpr (mul_le_mul hpow (by linarith only [hyx]) (sub_nonneg.mpr hzy)
          (Real.rpow_nonneg hx r)))
    have hB : 0 ≤ z ^ r * (x - z) * (y - z) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hz r) (by linarith only [hzy, hyx]))
        (sub_nonneg.mpr hzy)
    have hA0 : (x - y) * (x ^ r * (x - z) - y ^ r * (y - z)) = 0 := by linarith only [h0, hA, hB]
    have hB0 : z ^ r * (x - z) * (y - z) = 0 := by linarith only [h0, hA, hB]
    rcases mul_eq_zero.mp hB0 with hB1 | hyz0
    · rcases mul_eq_zero.mp hB1 with hzr | hxz0
      · have hz0 : z = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hz (Ne.symm hne)) r).ne' hzr
        rw [hz0] at hA0
        simp only [sub_zero] at hA0
        have hr1 : r + 1 ≠ 0 := by linarith only [hr]
        rw [← Real.rpow_add_one' hx hr1, ← Real.rpow_add_one' hy hr1] at hA0
        rcases mul_eq_zero.mp hA0 with hxy0 | hpow0
        · exact Or.inr (Or.inl ⟨by linarith only [hxy0], hz0⟩)
        · have hpe : x ^ (r + 1) = y ^ (r + 1) := by linarith only [hpow0]
          have hxy : x = y := by
            by_contra hne
            have hlt : y < x := lt_of_le_of_ne hyx (Ne.symm hne)
            exact (Real.rpow_lt_rpow hy hlt (by linarith only [hr])).ne' hpe
          exact Or.inr (Or.inl ⟨hxy, hz0⟩)
      · left; exact ⟨by linarith only [hxz0, hzy, hyx], by linarith only [hxz0, hzy, hyx]⟩
    · have hyz : y = z := by linarith only [hyz0]
      have hsq0 : x ^ r * (x - z) ^ 2 = 0 := by
        have h' : (x - z) * (x ^ r * (x - z) - z ^ r * (z - z)) = 0 := by
          simpa only [hyz] using hA0
        have h'' : (x - z) * (x ^ r * (x - z)) = 0 := by
          simpa only [sub_self, mul_zero, sub_zero] using h'
        calc x ^ r * (x - z) ^ 2 = (x - z) * (x ^ r * (x - z)) := by ring
          _ = 0 := h''
      rcases mul_eq_zero.mp hsq0 with hxr | hxsq
      · have hx0 : x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hne)) r).ne' hxr
        left; exact ⟨by linarith only [hx0, hyx, hyz, hz], by linarith only [hyz]⟩
      · have hxz : x = z := by
          have : x - z = 0 := sq_eq_zero_iff.mp hxsq
          linarith only [this]
        left; exact ⟨by linarith only [hxz, hyz], hyz⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · unfold expr; ring
    · unfold expr; simp [Real.zero_rpow hr.ne']
    · unfold expr; simp [Real.zero_rpow hr.ne']
    · unfold expr; simp [Real.zero_rpow hr.ne']
private lemma ordered_neg {r x y z : ℝ} (hr : r < 0)
    (hz : 0 < z) (hzy : z ≤ y) (hyx : y ≤ x) :
    0 ≤ expr r x y z ∧ (expr r x y z = 0 ↔ x = y ∧ y = z) := by
  have hy : 0 < y := lt_of_lt_of_le hz hzy
  have hx : 0 < x := lt_of_lt_of_le hy hyx
  have hfac : expr r x y z =
      x ^ r * (x - y) * (x - z) + (y - z) * (z ^ r * (x - z) - y ^ r * (x - y)) := by
    unfold expr; ring
  have hpow : y ^ r ≤ z ^ r := Real.rpow_le_rpow_of_nonpos hz hzy hr.le
  have hA : 0 ≤ x ^ r * (x - y) * (x - z) :=
    mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx r).le (sub_nonneg.mpr hyx))
      (by linarith only [hzy, hyx])
  have hB : 0 ≤ (y - z) * (z ^ r * (x - z) - y ^ r * (x - y)) :=
    mul_nonneg (sub_nonneg.mpr hzy)
      (sub_nonneg.mpr (mul_le_mul hpow (by linarith only [hzy]) (sub_nonneg.mpr hyx)
        (Real.rpow_pos_of_pos hz r).le))
  refine ⟨by rw [hfac]; exact add_nonneg hA hB, ?_⟩
  constructor
  · intro h0
    rw [hfac] at h0
    have hA0 : x ^ r * (x - y) * (x - z) = 0 := by linarith only [h0, hA, hB]
    have hB0 : (y - z) * (z ^ r * (x - z) - y ^ r * (x - y)) = 0 := by linarith only [h0, hA, hB]
    have hxy : x = y := by
      by_contra hne
      have hlt : y < x := lt_of_le_of_ne hyx (Ne.symm hne)
      have hpos : 0 < x ^ r * (x - y) * (x - z) :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos hx r) (sub_pos.mpr hlt))
          (by linarith only [hzy, hlt])
      linarith only [hA0, hpos]
    have hzsq : z ^ r * (y - z) ^ 2 = 0 := by
      have h' : (y - z) * (z ^ r * (y - z) - y ^ r * (y - y)) = 0 := by
        simpa only [hxy] using hB0
      have h'' : (y - z) * (z ^ r * (y - z)) = 0 := by
        simpa only [sub_self, mul_zero, sub_zero] using h'
      calc z ^ r * (y - z) ^ 2 = (y - z) * (z ^ r * (y - z)) := by ring
        _ = 0 := h''
    rcases mul_eq_zero.mp hzsq with hzr | hsq
    · exact absurd hzr (Real.rpow_pos_of_pos hz r).ne'
    · have : y - z = 0 := sq_eq_zero_iff.mp hsq
      exact ⟨hxy, by linarith only [this]⟩
  · rintro ⟨rfl, rfl⟩; unfold expr; ring
theorem schur_general_real :
    (∀ (r : ℝ), 0 ≤ r → ∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y)) ∧
    (∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x ^ (0 : ℝ) * (x - y) * (x - z) + y ^ (0 : ℝ) * (y - z) * (y - x) +
        z ^ (0 : ℝ) * (z - x) * (z - y) = 0 ↔ x = y ∧ y = z)) ∧
    (∀ (r : ℝ), 0 < r → ∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) = 0 ↔
        (x = y ∧ y = z) ∨ (x = y ∧ z = 0) ∨ (y = z ∧ x = 0) ∨ (z = x ∧ y = 0))) ∧
    (∀ (r : ℝ), r < 0 → ∀ (x y z : ℝ), 0 < x → 0 < y → 0 < z →
      0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) ∧
      (x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) = 0 ↔ x = y ∧ y = z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr x y z hx hy hz
    change 0 ≤ expr r x y z
    exact wlog_ordered (P := fun a b c => 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ expr r a b c)
      (fun a b c h ha hb hc => by rw [← expr_swap12]; exact h hb ha hc)
      (fun a b c h ha hb hc => by rw [← expr_swap23]; exact h ha hc hb)
      (fun a b c hcb hba _ _ hc => ordered_nonneg hr hc hcb hba) x y z hx hy hz
  · intro x y z hx hy hz
    change expr 0 x y z = 0 ↔ x = y ∧ y = z
    exact wlog_ordered (P := fun a b c => expr 0 a b c = 0 ↔ a = b ∧ b = c)
      (fun a b c h => by rw [← expr_swap12, h]; exact eq_zero_swap12 a b c)
      (fun a b c h => by rw [← expr_swap23, h]; exact eq_zero_swap23 a b c)
      (fun a b c hcb hba => ordered_zero_eq hcb hba) x y z
  · intro r hr x y z hx hy hz
    change expr r x y z = 0 ↔ _
    exact wlog_ordered (P := fun a b c => 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (expr r a b c = 0 ↔
        (a = b ∧ b = c) ∨ (a = b ∧ c = 0) ∨ (b = c ∧ a = 0) ∨ (c = a ∧ b = 0)))
      (fun a b c h ha hb hc => by
        have h' := h hb ha hc
        rw [← expr_swap12, h']
        exact D_swap12 a b c)
      (fun a b c h ha hb hc => by
        have h' := h ha hc hb
        rw [← expr_swap23, h']
        exact D_swap23 a b c)
      (fun a b c hcb hba _ _ hc => ordered_pos_eq hr hc hcb hba) x y z hx hy hz
  · intro r hr x y z hx hy hz
    change 0 ≤ expr r x y z ∧ (expr r x y z = 0 ↔ x = y ∧ y = z)
    exact wlog_ordered (P := fun a b c => 0 < a → 0 < b → 0 < c →
      0 ≤ expr r a b c ∧ (expr r a b c = 0 ↔ a = b ∧ b = c))
      (fun a b c h ha hb hc => by
        rw [← expr_swap12]
        have h' := h hb ha hc
        exact ⟨h'.1, by rw [h'.2]; exact eq_zero_swap12 a b c⟩)
      (fun a b c h ha hb hc => by
        rw [← expr_swap23]
        have h' := h ha hc hb
        exact ⟨h'.1, by rw [h'.2]; exact eq_zero_swap23 a b c⟩)
      (fun a b c hcb hba _ _ hc => ordered_neg hr hc hcb hba) x y z hx hy hz
end Schur
