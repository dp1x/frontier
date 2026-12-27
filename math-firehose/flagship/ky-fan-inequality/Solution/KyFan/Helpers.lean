import Mathlib

open scoped BigOperators

/-- Arithmetic mean on `Fin n`. -/
noncomputable def kfA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Geometric mean on `Fin n`. -/
noncomputable def kfG {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)

/-- Harmonic mean on `Fin n`. -/
noncomputable def kfH {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) / ∑ i : Fin n, (x i)⁻¹

namespace KyFan

lemma kfA_one_sub {n : ℕ} (hn : (n : ℝ) ≠ 0) (x : Fin n → ℝ) :
    kfA (fun i => 1 - x i) = 1 - kfA x := by
  unfold kfA
  rw [Finset.sum_sub_distrib]
  have hsum_one : (∑ i : Fin n, (1 : ℝ)) = (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum_one, sub_div, div_self hn]

lemma kfG_pos {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) : 0 < kfG x := by
  unfold kfG
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hx i) _

lemma kfA_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    0 < kfA x := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold kfA
  apply div_pos
  · exact Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  · exact_mod_cast hn

lemma kfG_div {n : ℕ} (u v : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    kfG (fun i => u i / v i) = kfG u / kfG v := by
  unfold kfG
  rw [Finset.prod_div_distrib]
  exact Real.div_rpow (Finset.prod_nonneg fun i _ => hu i)
    (Finset.prod_nonneg fun i _ => hv i) _

lemma kfG_const {n : ℕ} (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    kfG (fun _ : Fin n => r) = r := by
  unfold kfG
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Real.pow_rpow_inv_natCast (x := r) hr (Nat.ne_of_gt hn))

end KyFan
