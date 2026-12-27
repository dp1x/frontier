import Mathlib
import Solution.Popoviciu.Basics
import Solution.Popoviciu.Hinge
import Solution.Popoviciu.HingeData
import Solution.Popoviciu.Karamata

open scoped BigOperators

lemma popoviciu_general {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ s) :
    ((n : ℝ) - 1) * ∑ i : Fin n, f
        (((∑ j : Fin n, x j) - x i) / ((n : ℝ) - 1)) ≤
      (∑ i : Fin n, f (x i)) +
        ((n : ℝ) * ((n : ℝ) - 2)) * f ((∑ j : Fin n, x j) / (n : ℝ)) := by
  classical
  let S : ℝ := ∑ i : Fin n, x i
  let avg : ℝ := S / (n : ℝ)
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
  have havg_mem : avg ∈ s := by
    have hsum_w : ∑ i : Fin n, (n : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnne]
    have h := hf.1.sum_mem (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
      (z := fun i : Fin n => x i) (fun i _ => inv_nonneg.mpr hnpos.le) hsum_w
      (fun i _ => hx i)
    have hcalc : ∑ i : Fin n, (n : ℝ)⁻¹ • x i = avg := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum]
      dsimp [avg, S]
      rw [div_eq_inv_mul]
      ring
    rwa [hcalc] at h
  let e : Fin n × Fin (n - 1) ≃ Fin (n * (n - 1)) := finProdFinEquiv
  let p : Fin (n * (n - 1)) → ℝ := fun idx =>
    let pr := e.symm idx
    if pr.2.val = 0 then x pr.1 else avg
  let q : Fin (n * (n - 1)) → ℝ := fun idx =>
    let pr := e.symm idx
    (S - x pr.1) / ((n : ℝ) - 1)
  have hmem_p : ∀ idx, p idx ∈ s := by
    intro idx
    have hpr : p idx = if (e.symm idx).2.val = 0 then x (e.symm idx).1 else avg := rfl
    rw [hpr]
    by_cases h : (e.symm idx).2.val = 0
    · simp [h, hx]
    · simp [h, havg_mem]
  have hq_fsum : ∑ idx : Fin (n * (n - 1)), f (q idx) =
      ((n : ℝ) - 1) * ∑ i : Fin n, f ((S - x i) / ((n : ℝ) - 1)) := by
    calc ∑ idx : Fin (n * (n - 1)), f (q idx)
        = ∑ pr : Fin n × Fin (n - 1),
            f ((S - x pr.1) / ((n : ℝ) - 1)) := by
          calc ∑ idx : Fin (n * (n - 1)), f (q idx)
              = ∑ pr : Fin n × Fin (n - 1), f (q (e pr)) :=
                (Equiv.sum_comp e (fun idx => f (q idx))).symm
            _ = ∑ pr : Fin n × Fin (n - 1),
                  f ((S - x pr.1) / ((n : ℝ) - 1)) := by
                refine Finset.sum_congr rfl fun pr _ => ?_
                simp [q]
      _ = ∑ i : Fin n, ∑ j : Fin (n - 1),
            f ((S - x i) / ((n : ℝ) - 1)) := by
          rw [Fintype.sum_prod_type]
      _ = ((n : ℝ) - 1) * ∑ i : Fin n, f ((S - x i) / ((n : ℝ) - 1)) := by
          have hinner : ∀ i : Fin n,
              ∑ j : Fin (n - 1), f ((S - x i) / ((n : ℝ) - 1)) =
                ((n : ℝ) - 1) * f ((S - x i) / ((n : ℝ) - 1)) := by
            intro i
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast1]
          rw [Finset.sum_congr rfl (fun i _ => hinner i), ← Finset.mul_sum]
  have hp_fsum : ∑ idx : Fin (n * (n - 1)), f (p idx) =
      (∑ i : Fin n, f (x i)) + ((n : ℝ) * ((n : ℝ) - 2)) * f avg := by
    let j0 : Fin (n - 1) := ⟨0, by omega⟩
    have hcard_erase : (Finset.univ.erase j0 : Finset (Fin (n - 1))).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
      omega
    have hinner : ∀ i : Fin n,
        ∑ j : Fin (n - 1), f (if j.val = 0 then x i else avg) =
          f (x i) + ((n : ℝ) - 2) * f avg := by
      intro i
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (n - 1)))
        (fun j : Fin (n - 1) => f (if j.val = 0 then x i else avg))
        (Finset.mem_univ j0)
      rw [← hsplit]
      have hg0 : f (if j0.val = 0 then x i else avg) = f (x i) := by simp [j0]
      have hother : ∑ j ∈ Finset.univ.erase j0,
            f (if j.val = 0 then x i else avg) = ((n : ℝ) - 2) * f avg := by
        have hconst : ∀ j ∈ Finset.univ.erase j0,
            f (if j.val = 0 then x i else avg) = f avg := by
          intro j hj
          have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hv : j.val ≠ 0 := by
            intro h0
            apply hne
            exact Fin.ext (by simp [j0, h0])
          simp [hv]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_erase,
          nsmul_eq_mul, hcast2]
      rw [hg0, hother]
    calc ∑ idx : Fin (n * (n - 1)), f (p idx)
        = ∑ pr : Fin n × Fin (n - 1),
            f (if pr.2.val = 0 then x pr.1 else avg) := by
          calc ∑ idx : Fin (n * (n - 1)), f (p idx)
              = ∑ pr : Fin n × Fin (n - 1), f (p (e pr)) :=
                (Equiv.sum_comp e (fun idx => f (p idx))).symm
            _ = ∑ pr : Fin n × Fin (n - 1),
                  f (if pr.2.val = 0 then x pr.1 else avg) := by
                refine Finset.sum_congr rfl fun pr _ => ?_
                simp [p]
      _ = ∑ i : Fin n, ∑ j : Fin (n - 1),
            f (if j.val = 0 then x i else avg) := by
          rw [Fintype.sum_prod_type]
      _ = ∑ i : Fin n, (f (x i) + ((n : ℝ) - 2) * f avg) :=
          Finset.sum_congr rfl (fun i _ => hinner i)
      _ = (∑ i : Fin n, f (x i)) + ((n : ℝ) * ((n : ℝ) - 2)) * f avg := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hc : (n : ℝ) * (((n : ℝ) - 2) * f avg) =
              ((n : ℝ) * ((n : ℝ) - 2)) * f avg := by ring
          rw [hc]
  have hq_sum_eq : ∑ idx : Fin (n * (n - 1)), q idx = ((n : ℝ) - 1) * S := by
    calc ∑ idx : Fin (n * (n - 1)), q idx
        = ∑ pr : Fin n × Fin (n - 1), (S - x pr.1) / ((n : ℝ) - 1) := by
          calc ∑ idx : Fin (n * (n - 1)), q idx
              = ∑ pr : Fin n × Fin (n - 1), q (e pr) :=
                (Equiv.sum_comp e (fun idx => q idx)).symm
            _ = ∑ pr : Fin n × Fin (n - 1), (S - x pr.1) / ((n : ℝ) - 1) := by
                refine Finset.sum_congr rfl fun pr _ => ?_
                simp [q]
      _ = ∑ i : Fin n, ∑ j : Fin (n - 1), (S - x i) / ((n : ℝ) - 1) := by
          rw [Fintype.sum_prod_type]
      _ = ∑ i : Fin n, (S - x i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast1]
          field_simp [hn1ne]
      _ = ((n : ℝ) - 1) * S := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          dsimp [S]
          ring
  have hp_sum_eq : ∑ idx : Fin (n * (n - 1)), p idx = ((n : ℝ) - 1) * S := by
    let j0 : Fin (n - 1) := ⟨0, by omega⟩
    have hcard_erase : (Finset.univ.erase j0 : Finset (Fin (n - 1))).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
      omega
    have hinner : ∀ i : Fin n,
        ∑ j : Fin (n - 1), (if j.val = 0 then x i else avg) =
          x i + ((n : ℝ) - 2) * avg := by
      intro i
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (n - 1)))
        (fun j : Fin (n - 1) => if j.val = 0 then x i else avg)
        (Finset.mem_univ j0)
      rw [← hsplit]
      have hg0 : (if j0.val = 0 then x i else avg) = x i := by simp [j0]
      have hother : ∑ j ∈ Finset.univ.erase j0,
            (if j.val = 0 then x i else avg) = ((n : ℝ) - 2) * avg := by
        have hconst : ∀ j ∈ Finset.univ.erase j0,
            (if j.val = 0 then x i else avg) = avg := by
          intro j hj
          have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hv : j.val ≠ 0 := by
            intro h0
            apply hne
            exact Fin.ext (by simp [j0, h0])
          simp [hv]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_erase,
          nsmul_eq_mul, hcast2]
      rw [hg0, hother]
    calc ∑ idx : Fin (n * (n - 1)), p idx
        = ∑ pr : Fin n × Fin (n - 1),
            (if pr.2.val = 0 then x pr.1 else avg) := by
          calc ∑ idx : Fin (n * (n - 1)), p idx
              = ∑ pr : Fin n × Fin (n - 1), p (e pr) :=
                (Equiv.sum_comp e (fun idx => p idx)).symm
            _ = ∑ pr : Fin n × Fin (n - 1),
                  (if pr.2.val = 0 then x pr.1 else avg) := by
                refine Finset.sum_congr rfl fun pr _ => ?_
                simp [p]
      _ = ∑ i : Fin n, ∑ j : Fin (n - 1),
            (if j.val = 0 then x i else avg) := by
          rw [Fintype.sum_prod_type]
      _ = ∑ i : Fin n, (x i + ((n : ℝ) - 2) * avg) :=
          Finset.sum_congr rfl (fun i _ => hinner i)
      _ = ((n : ℝ) - 1) * S := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hc : (n : ℝ) * (((n : ℝ) - 2) * avg) = ((n : ℝ) - 2) * S := by
            dsimp [avg]
            field_simp [hnne]
          rw [hc]
          dsimp [S]
          ring
  have hsum_qp : ∑ idx : Fin (n * (n - 1)), q idx =
      ∑ idx : Fin (n * (n - 1)), p idx := by
    rw [hq_sum_eq, hp_sum_eq]
  have hhinge : ∀ c : ℝ, ∑ idx : Fin (n * (n - 1)), max (q idx - c) 0 ≤
      ∑ idx : Fin (n * (n - 1)), max (p idx - c) 0 := by
    intro c
    exact popoviciu_hinge_aux hn x S avg rfl rfl p q
      (fun pr => by
        have h : finProdFinEquiv.symm (finProdFinEquiv pr) = pr :=
          Equiv.symm_apply_apply finProdFinEquiv pr
        dsimp only [p, e]
        rw [h])
      (fun pr => by
        have h : finProdFinEquiv.symm (finProdFinEquiv pr) = pr :=
          Equiv.symm_apply_apply finProdFinEquiv pr
        dsimp only [q, e]
        rw [h]) c
  have hK := karamata_general hf q p hhinge hsum_qp hmem_p
  rw [hq_fsum, hp_fsum] at hK
  dsimp only [avg] at hK
  exact hK
