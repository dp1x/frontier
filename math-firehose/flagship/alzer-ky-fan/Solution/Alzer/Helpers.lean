import Mathlib

open scoped BigOperators

/-- Arithmetic mean on `Fin n`. -/
noncomputable def akA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Geometric mean on `Fin n`. -/
noncomputable def akG {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)

namespace Alzer

lemma akA_one_sub {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    akA (fun i => 1 - x i) = 1 - akA x := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold akA
  rw [Finset.sum_sub_distrib]
  have hsum_one : (∑ i : Fin n, (1 : ℝ)) = (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum_one, sub_div, div_self hnR]

lemma akG_pos {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) : 0 < akG x := by
  unfold akG
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hx i) _

lemma akA_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    0 < akA x := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold akA
  apply div_pos
  · exact Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  · exact_mod_cast hn

lemma akG_div {n : ℕ} (u v : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    akG (fun i => u i / v i) = akG u / akG v := by
  unfold akG
  rw [Finset.prod_div_distrib]
  exact Real.div_rpow (Finset.prod_nonneg fun i _ => hu i)
    (Finset.prod_nonneg fun i _ => hv i) _

lemma akG_const {n : ℕ} (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    akG (fun _ : Fin n => r) = r := by
  unfold akG
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Real.pow_rpow_inv_natCast (x := r) hr (Nat.ne_of_gt hn))

lemma akG_exp_log {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    akG w = Real.exp ((∑ i : Fin n, Real.log (w i)) / (n : ℝ)) := by
  unfold akG
  have hPpos : 0 < ∏ i : Fin n, w i := Finset.prod_pos fun i _ => hw i
  rw [Real.rpow_def_of_pos hPpos]
  have hlog : Real.log (∏ i : Fin n, w i) = ∑ i : Fin n, Real.log (w i) :=
    Real.log_prod fun i _ => ne_of_gt (hw i)
  rw [hlog, div_eq_mul_inv]

lemma akG_le_one {n : ℕ} (w : Fin n → ℝ) (hw0 : ∀ i, 0 < w i)
    (hw1 : ∀ i, w i ≤ 1) : akG w ≤ 1 := by
  unfold akG
  have hPpos : 0 < ∏ i : Fin n, w i := Finset.prod_pos fun i _ => hw0 i
  have hPle : (∏ i : Fin n, w i) ≤ 1 := by
    calc
      (∏ i : Fin n, w i) ≤ ∏ _i : Fin n, (1 : ℝ) := by
        refine Finset.prod_le_prod ?_ ?_
        · intro i _; exact le_of_lt (hw0 i)
        · intro i _; exact hw1 i
      _ = 1 := by simp
  exact Real.rpow_le_one (le_of_lt hPpos) hPle
    (inv_nonneg.mpr (Nat.cast_nonneg n))

noncomputable def F {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  akG (fun i => 1 - z i) - akG z

def K {n : ℕ} (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 2) ∧ ∑ i, z i = ∑ i, x i}

noncomputable def psi (Gx Gy t : ℝ) : ℝ :=
  Gx / t + Gy / (1 - t)

lemma div_le_div_iff_pos {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    a / c ≤ b / d ↔ a * d ≤ b * c := by
  rw [div_le_iff₀ hc, div_mul_eq_mul_div, le_div_iff₀ hd]

lemma div_eq_div_iff_pos {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    a / c = b / d ↔ a * d = b * c := by
  constructor
  · intro h
    have h1 : a / c ≤ b / d := le_of_eq h
    have h2 : b / d ≤ a / c := le_of_eq h.symm
    exact le_antisymm ((div_le_div_iff_pos hc hd).mp h1)
      ((div_le_div_iff_pos hd hc).mp h2)
  · intro h
    apply le_antisymm
    · exact (div_le_div_iff_pos hc hd).mpr (le_of_eq h)
    · exact (div_le_div_iff_pos hd hc).mpr (le_of_eq h.symm)

lemma continuous_finset_prod' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      have h := (hf a (Finset.mem_insert_self a s)).mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      have h' : Continuous (fun x => f a x * ∏ i ∈ s, f i x) := h
      simpa only [Finset.prod_insert ha] using h'

lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      have h := (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      have h' : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := h
      simpa only [Finset.sum_insert ha] using h'

lemma continuous_akG (n : ℕ) : Continuous (fun z : Fin n → ℝ => akG z) := by
  unfold akG
  have hprod : Continuous (fun z : Fin n → ℝ => ∏ i : Fin n, z i) :=
    continuous_finset_prod' Finset.univ (fun i _ => continuous_apply i)
  exact hprod.rpow_const (p := (n : ℝ)⁻¹) (fun _ =>
    Or.inr (inv_nonneg.mpr (Nat.cast_nonneg n)))

lemma continuous_F (n : ℕ) : Continuous (fun z : Fin n → ℝ => F z) := by
  unfold F
  have hmap : Continuous (fun z : Fin n → ℝ => fun i : Fin n => 1 - z i) :=
    continuous_pi fun i => continuous_const.sub (continuous_apply i)
  exact ((continuous_akG n).comp hmap).sub (continuous_akG n)

end Alzer
