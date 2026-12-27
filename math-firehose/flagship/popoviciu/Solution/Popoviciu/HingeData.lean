import Mathlib
import Solution.Popoviciu.Hinge

open scoped BigOperators

lemma popoviciu_hinge_aux {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (S avg : ℝ)
    (hS : S = ∑ i : Fin n, x i)
    (havg : avg = S / (n : ℝ))
    (p q : Fin (n * (n - 1)) → ℝ)
    (hp_eq : ∀ pr : Fin n × Fin (n - 1),
      p (finProdFinEquiv pr) = if pr.2.val = 0 then x pr.1 else avg)
    (hq_eq : ∀ pr : Fin n × Fin (n - 1),
      q (finProdFinEquiv pr) = (S - x pr.1) / ((n : ℝ) - 1))
    (c : ℝ) :
    ∑ idx : Fin (n * (n - 1)), max (q idx - c) 0 ≤
      ∑ idx : Fin (n * (n - 1)), max (p idx - c) 0 := by
  classical
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1pos : 0 < (n : ℝ) - 1 := by linarith
  have hn1ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1pos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  let e : Fin n × Fin (n - 1) ≃ Fin (n * (n - 1)) := finProdFinEquiv
  let t : Fin n → ℝ := fun i => x i - c
  let T : ℝ := ∑ i : Fin n, t i
  have hT : T = S - (n : ℝ) * c := by
    dsimp [T, t]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← hS]
    ring
  have hmax_div1 : ∀ a : ℝ, max (a / ((n : ℝ) - 1)) 0 =
      max a 0 / ((n : ℝ) - 1) := by
    intro a
    by_cases h : 0 ≤ a
    · have h' : 0 ≤ a / ((n : ℝ) - 1) := div_nonneg h hn1pos.le
      rw [max_eq_left h', max_eq_left h]
    · have hlt : a ≤ 0 := le_of_not_ge h
      have h' : a / ((n : ℝ) - 1) ≤ 0 := by
        rw [div_eq_mul_inv]
        exact mul_nonpos_of_nonpos_of_nonneg hlt (inv_nonneg.mpr hn1pos.le)
      rw [max_eq_right h', max_eq_right hlt, zero_div]
  have hmax_divn : ∀ a : ℝ, max (a / (n : ℝ)) 0 = max a 0 / (n : ℝ) := by
    intro a
    by_cases h : 0 ≤ a
    · have h' : 0 ≤ a / (n : ℝ) := div_nonneg h hnpos.le
      rw [max_eq_left h', max_eq_left h]
    · have hlt : a ≤ 0 := le_of_not_ge h
      have h' : a / (n : ℝ) ≤ 0 := by
        rw [div_eq_mul_inv]
        exact mul_nonpos_of_nonpos_of_nonneg hlt (inv_nonneg.mpr hnpos.le)
      rw [max_eq_right h', max_eq_right hlt, zero_div]
  have hq_hinge : ∑ idx : Fin (n * (n - 1)), max (q idx - c) 0 =
      ∑ i : Fin n, max (T - t i) 0 := by
    have hq_e : ∀ pr : Fin n × Fin (n - 1), q (e pr) - c =
        (T - t pr.1) / ((n : ℝ) - 1) := by
      intro pr
      have h1 : q (e pr) = (S - x pr.1) / ((n : ℝ) - 1) := hq_eq pr
      rw [h1, hT]
      dsimp [t]
      field_simp [hn1ne]
      ring
    calc ∑ idx : Fin (n * (n - 1)), max (q idx - c) 0
        = ∑ pr : Fin n × Fin (n - 1), max (q (e pr) - c) 0 :=
          (Equiv.sum_comp e (fun idx => max (q idx - c) 0)).symm
      _ = ∑ pr : Fin n × Fin (n - 1), max ((T - t pr.1) / ((n : ℝ) - 1)) 0 := by
          refine Finset.sum_congr rfl fun pr _ => ?_
          rw [hq_e pr]
      _ = ∑ pr : Fin n × Fin (n - 1), max (T - t pr.1) 0 / ((n : ℝ) - 1) := by
          refine Finset.sum_congr rfl fun pr _ => ?_
          rw [hmax_div1]
      _ = ∑ i : Fin n, ∑ j : Fin (n - 1),
            max (T - t i) 0 / ((n : ℝ) - 1) := by
          rw [Fintype.sum_prod_type]
      _ = ∑ i : Fin n, max (T - t i) 0 := by
          have hinner : ∀ i : Fin n,
              ∑ j : Fin (n - 1), max (T - t i) 0 / ((n : ℝ) - 1) =
                max (T - t i) 0 := by
            intro i
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast1]
            field_simp [hn1ne]
          exact Finset.sum_congr rfl fun i _ => hinner i
  have hp_hinge : ∑ idx : Fin (n * (n - 1)), max (p idx - c) 0 =
      (∑ i : Fin n, max (t i) 0) + ((n : ℝ) - 2) * max T 0 := by
    have hp_e : ∀ pr : Fin n × Fin (n - 1), p (e pr) - c =
        if pr.2.val = 0 then t pr.1 else T / (n : ℝ) := by
      intro pr
      have h1 : p (e pr) = if pr.2.val = 0 then x pr.1 else avg := hp_eq pr
      have havgc : avg - c = T / (n : ℝ) := by
        rw [havg, hT]
        field_simp [hnne]
      rw [h1]
      by_cases h : pr.2.val = 0
      · simp [h, t]
      · simp [h, havgc]
    have hinner : ∀ i : Fin n,
        ∑ j : Fin (n - 1), max (if j.val = 0 then t i else T / (n : ℝ)) 0 =
          max (t i) 0 + ((n : ℝ) - 2) * (max T 0 / (n : ℝ)) := by
      intro i
      let j0 : Fin (n - 1) := ⟨0, by omega⟩
      have hcard_erase : (Finset.univ.erase j0 : Finset (Fin (n - 1))).card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
          Fintype.card_fin]
        omega
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (n - 1)))
        (fun j : Fin (n - 1) => max (if j.val = 0 then t i else T / (n : ℝ)) 0)
        (Finset.mem_univ j0)
      rw [← hsplit]
      have hg0 : max (if j0.val = 0 then t i else T / (n : ℝ)) 0 = max (t i) 0 := by
        simp [j0]
      have hother : ∑ j ∈ Finset.univ.erase j0,
            max (if j.val = 0 then t i else T / (n : ℝ)) 0 =
          ((n : ℝ) - 2) * (max T 0 / (n : ℝ)) := by
        have hconst : ∀ j ∈ Finset.univ.erase j0,
            max (if j.val = 0 then t i else T / (n : ℝ)) 0 =
              max (T / (n : ℝ)) 0 := by
          intro j hj
          have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hv : j.val ≠ 0 := by
            intro h0
            apply hne
            exact Fin.ext (by simp [j0, h0])
          simp [hv]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_erase,
          nsmul_eq_mul, hmax_divn, hcast2]
      rw [hg0, hother]
    calc ∑ idx : Fin (n * (n - 1)), max (p idx - c) 0
        = ∑ pr : Fin n × Fin (n - 1), max (p (e pr) - c) 0 :=
          (Equiv.sum_comp e (fun idx => max (p idx - c) 0)).symm
      _ = ∑ pr : Fin n × Fin (n - 1),
            max (if pr.2.val = 0 then t pr.1 else T / (n : ℝ)) 0 := by
          refine Finset.sum_congr rfl fun pr _ => ?_
          rw [hp_e pr]
      _ = ∑ i : Fin n, ∑ j : Fin (n - 1),
            max (if j.val = 0 then t i else T / (n : ℝ)) 0 := by
          rw [Fintype.sum_prod_type]
      _ = ∑ i : Fin n, (max (t i) 0 + ((n : ℝ) - 2) * (max T 0 / (n : ℝ))) :=
          Finset.sum_congr rfl (fun i _ => hinner i)
      _ = (∑ i : Fin n, max (t i) 0) + ((n : ℝ) - 2) * max T 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hc : (n : ℝ) * (((n : ℝ) - 2) * (max T 0 / (n : ℝ))) =
              ((n : ℝ) - 2) * max T 0 := by
            field_simp [hnne]
          rw [hc]
  rw [hq_hinge, hp_hinge]
  exact hinge_popoviciu hn t
