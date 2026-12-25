import Mathlib
import Solution.Muirhead.Majorize

open scoped BigOperators

noncomputable def tTrans {n : ℕ} (p : Fin n → ℝ) (j k : Fin n) (t : ℝ) : Fin n → ℝ :=
  Function.update (Function.update p j ((1 - t) * p j + t * p k)) k
    (t * p j + (1 - t) * p k)

lemma tTrans_apply_j {n : ℕ} (p : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) (t : ℝ) :
    tTrans p j k t j = (1 - t) * p j + t * p k := by
  unfold tTrans
  rw [Function.update_of_ne hjk, Function.update_self]

lemma tTrans_apply_k {n : ℕ} (p : Fin n → ℝ) {j k : Fin n} (_hjk : j ≠ k) (t : ℝ) :
    tTrans p j k t k = t * p j + (1 - t) * p k := by
  unfold tTrans
  rw [Function.update_self]

lemma tTrans_apply_of_ne {n : ℕ} (p : Fin n → ℝ) {j k i : Fin n} (t : ℝ)
    (hij : i ≠ j) (hik : i ≠ k) :
    tTrans p j k t i = p i := by
  unfold tTrans
  rw [Function.update_of_ne hik, Function.update_of_ne hij]

lemma tTrans_sum {n : ℕ} (p : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) (t : ℝ) :
    (∑ i : Fin n, tTrans p j k t i) = ∑ i : Fin n, p i := by
  rw [sum_split_two (tTrans p j k t) hjk, sum_split_two p hjk]
  have hother : (∑ i ∈ (Finset.univ.erase j).erase k, tTrans p j k t i) =
      ∑ i ∈ (Finset.univ.erase j).erase k, p i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    exact tTrans_apply_of_ne p t hij hik
  rw [hother, tTrans_apply_j p hjk t, tTrans_apply_k p hjk t]
  ring

lemma rpow_diff_product_nonneg {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ (u ^ (1 - t) - v ^ (1 - t)) * (u ^ t - v ^ t) := by
  rcases lt_trichotomy u v with huv | huv | huv
  · have h1 : u ^ (1 - t) < v ^ (1 - t) :=
      Real.rpow_lt_rpow hu.le huv (by linarith)
    have h2 : u ^ t < v ^ t := Real.rpow_lt_rpow hu.le huv ht0
    have hpos : 0 < (v ^ (1 - t) - u ^ (1 - t)) * (v ^ t - u ^ t) :=
      mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
    have heq : (v ^ (1 - t) - u ^ (1 - t)) * (v ^ t - u ^ t) =
        (u ^ (1 - t) - v ^ (1 - t)) * (u ^ t - v ^ t) := by ring
    rw [heq] at hpos
    exact hpos.le
  · subst huv
    simp
  · have h1 : v ^ (1 - t) < u ^ (1 - t) :=
      Real.rpow_lt_rpow hv.le huv (by linarith)
    have h2 : v ^ t < u ^ t := Real.rpow_lt_rpow hv.le huv ht0
    exact (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)).le

lemma rpow_diff_product_pos {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht0 : 0 < t) (ht1 : t < 1) (huv : u ≠ v) :
    0 < (u ^ (1 - t) - v ^ (1 - t)) * (u ^ t - v ^ t) := by
  rcases lt_or_gt_of_ne huv with huv | huv
  · have h1 : u ^ (1 - t) < v ^ (1 - t) :=
      Real.rpow_lt_rpow hu.le huv (by linarith)
    have h2 : u ^ t < v ^ t := Real.rpow_lt_rpow hu.le huv ht0
    have hpos : 0 < (v ^ (1 - t) - u ^ (1 - t)) * (v ^ t - u ^ t) :=
      mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
    have heq : (v ^ (1 - t) - u ^ (1 - t)) * (v ^ t - u ^ t) =
        (u ^ (1 - t) - v ^ (1 - t)) * (u ^ t - v ^ t) := by ring
    rwa [heq] at hpos
  · have h1 : v ^ (1 - t) < u ^ (1 - t) :=
      Real.rpow_lt_rpow hv.le huv (by linarith)
    have h2 : v ^ t < u ^ t := Real.rpow_lt_rpow hv.le huv ht0
    exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)

lemma pair_tTransform_diff {x y pj pk t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (_hpk : pk < pj) (_ht0 : 0 < t) (_ht1 : t < 1) :
    (x ^ pj * y ^ pk + x ^ pk * y ^ pj) -
      (x ^ ((1 - t) * pj + t * pk) * y ^ (t * pj + (1 - t) * pk) +
       x ^ (t * pj + (1 - t) * pk) * y ^ ((1 - t) * pj + t * pk))
    = (x ^ pk * y ^ pk) *
      (((x ^ (pj - pk)) ^ (1 - t) - (y ^ (pj - pk)) ^ (1 - t)) *
        ((x ^ (pj - pk)) ^ t - (y ^ (pj - pk)) ^ t)) := by
  let d := pj - pk
  let u := x ^ d
  let v := y ^ d
  have hx_pj : x ^ pj = x ^ pk * u := by
    have hpj : pj = pk + d := by dsimp [d]; ring
    rw [hpj, Real.rpow_add hx]
  have hy_pj : y ^ pj = y ^ pk * v := by
    have hpj : pj = pk + d := by dsimp [d]; ring
    rw [hpj, Real.rpow_add hy]
  have hx_pj' : x ^ ((1 - t) * pj + t * pk) = x ^ pk * u ^ (1 - t) := by
    have hexp : (1 - t) * pj + t * pk = pk + d * (1 - t) := by
      dsimp [d]; ring
    rw [hexp, Real.rpow_add hx, Real.rpow_mul hx.le]
  have hy_pk' : y ^ (t * pj + (1 - t) * pk) = y ^ pk * v ^ t := by
    have hexp : t * pj + (1 - t) * pk = pk + d * t := by
      dsimp [d]; ring
    rw [hexp, Real.rpow_add hy, Real.rpow_mul hy.le]
  have hx_pk' : x ^ (t * pj + (1 - t) * pk) = x ^ pk * u ^ t := by
    have hexp : t * pj + (1 - t) * pk = pk + d * t := by
      dsimp [d]; ring
    rw [hexp, Real.rpow_add hx, Real.rpow_mul hx.le]
  have hy_pj' : y ^ ((1 - t) * pj + t * pk) = y ^ pk * v ^ (1 - t) := by
    have hexp : (1 - t) * pj + t * pk = pk + d * (1 - t) := by
      dsimp [d]; ring
    rw [hexp, Real.rpow_add hy, Real.rpow_mul hy.le]
  have hpair_p : x ^ pj * y ^ pk + x ^ pk * y ^ pj =
      (x ^ pk * y ^ pk) * (u + v) := by
    rw [hx_pj, hy_pj]
    ring
  have hpair_p' : x ^ ((1 - t) * pj + t * pk) * y ^ (t * pj + (1 - t) * pk) +
        x ^ (t * pj + (1 - t) * pk) * y ^ ((1 - t) * pj + t * pk) =
      (x ^ pk * y ^ pk) * (u ^ (1 - t) * v ^ t + u ^ t * v ^ (1 - t)) := by
    rw [hx_pj', hy_pk', hx_pk', hy_pj']
    ring
  have hu_split : u ^ (1 - t) * u ^ t = u := by
    rw [← Real.rpow_add (Real.rpow_pos_of_pos hx d)]
    have hsum : 1 - t + t = 1 := by ring
    rw [hsum, Real.rpow_one]
  have hv_split : v ^ (1 - t) * v ^ t = v := by
    rw [← Real.rpow_add (Real.rpow_pos_of_pos hy d)]
    have hsum : 1 - t + t = 1 := by ring
    rw [hsum, Real.rpow_one]
  have hprod : (u ^ (1 - t) - v ^ (1 - t)) * (u ^ t - v ^ t) =
      (u + v) - (u ^ (1 - t) * v ^ t + u ^ t * v ^ (1 - t)) := by
    have hexpand : (u ^ (1 - t) - v ^ (1 - t)) * (u ^ t - v ^ t) =
        u ^ (1 - t) * u ^ t - u ^ (1 - t) * v ^ t
          - v ^ (1 - t) * u ^ t + v ^ (1 - t) * v ^ t := by ring
    rw [hexpand, hu_split, hv_split]
    ring
  rw [hpair_p, hpair_p', hprod]
  ring

lemma pair_tTransform_ge {x y pj pk t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hpk : pk < pj) (ht0 : 0 < t) (ht1 : t < 1) :
    x ^ ((1 - t) * pj + t * pk) * y ^ (t * pj + (1 - t) * pk) +
      x ^ (t * pj + (1 - t) * pk) * y ^ ((1 - t) * pj + t * pk)
    ≤ x ^ pj * y ^ pk + x ^ pk * y ^ pj := by
  have hdiff := pair_tTransform_diff hx hy hpk ht0 ht1
  let d := pj - pk
  have hd : 0 < d := sub_pos.mpr hpk
  have hu : 0 < x ^ d := Real.rpow_pos_of_pos hx d
  have hv : 0 < y ^ d := Real.rpow_pos_of_pos hy d
  have hprod := rpow_diff_product_nonneg hu hv ht0 ht1
  have hB : 0 < x ^ pk * y ^ pk :=
    mul_pos (Real.rpow_pos_of_pos hx pk) (Real.rpow_pos_of_pos hy pk)
  have hprod' : 0 ≤ ((x ^ (pj - pk)) ^ (1 - t) - (y ^ (pj - pk)) ^ (1 - t)) *
      ((x ^ (pj - pk)) ^ t - (y ^ (pj - pk)) ^ t) := by
    simpa [d] using hprod
  have hnonneg : 0 ≤ (x ^ pj * y ^ pk + x ^ pk * y ^ pj) -
      (x ^ ((1 - t) * pj + t * pk) * y ^ (t * pj + (1 - t) * pk) +
        x ^ (t * pj + (1 - t) * pk) * y ^ ((1 - t) * pj + t * pk)) := by
    rw [hdiff]
    exact mul_nonneg hB.le hprod'
  linarith

lemma pair_tTransform_lt {x y pj pk t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hpk : pk < pj) (ht0 : 0 < t) (ht1 : t < 1) (hxy : x ≠ y) :
    x ^ ((1 - t) * pj + t * pk) * y ^ (t * pj + (1 - t) * pk) +
      x ^ (t * pj + (1 - t) * pk) * y ^ ((1 - t) * pj + t * pk)
    < x ^ pj * y ^ pk + x ^ pk * y ^ pj := by
  have hdiff := pair_tTransform_diff hx hy hpk ht0 ht1
  let d := pj - pk
  have hd : 0 < d := sub_pos.mpr hpk
  have hu : 0 < x ^ d := Real.rpow_pos_of_pos hx d
  have hv : 0 < y ^ d := Real.rpow_pos_of_pos hy d
  have huv : x ^ d ≠ y ^ d := by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have hlt' : x ^ d < y ^ d := Real.rpow_lt_rpow hx.le hlt hd
      exact ne_of_lt hlt'
    · exact absurd heq hxy
    · have hgt' : y ^ d < x ^ d := Real.rpow_lt_rpow hy.le hgt hd
      exact ne_of_gt hgt'
  have hprod := rpow_diff_product_pos hu hv ht0 ht1 huv
  have hB : 0 < x ^ pk * y ^ pk :=
    mul_pos (Real.rpow_pos_of_pos hx pk) (Real.rpow_pos_of_pos hy pk)
  have hprod' : 0 < ((x ^ (pj - pk)) ^ (1 - t) - (y ^ (pj - pk)) ^ (1 - t)) *
      ((x ^ (pj - pk)) ^ t - (y ^ (pj - pk)) ^ t) := by
    simpa [d] using hprod
  have hpos : 0 < (x ^ pj * y ^ pk + x ^ pk * y ^ pj) -
      (x ^ ((1 - t) * pj + t * pk) * y ^ (t * pj + (1 - t) * pk) +
        x ^ (t * pj + (1 - t) * pk) * y ^ ((1 - t) * pj + t * pk)) := by
    rw [hdiff]
    exact mul_pos hB hprod'
  linarith

lemma term_pair_le {n : ℕ} (z p : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k)
    (hpk : p k < p j) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hz : ∀ i, 0 < z i) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, z (σ i) ^ tTrans p j k t i) +
      (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i) ≤
    (∏ i : Fin n, z (σ i) ^ p i) +
      (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ p i) := by
  classical
  let R := ∏ i ∈ (Finset.univ.erase j).erase k, z (σ i) ^ p i
  let x := z (σ j)
  let y := z (σ k)
  have hx : 0 < x := hz (σ j)
  have hy : 0 < y := hz (σ k)
  have hRpos : 0 < R :=
    Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hz (σ i)) _)
  have hσj : (σ * Equiv.swap j k) j = σ k := by
    simp [Equiv.Perm.mul_apply]
  have hσk : (σ * Equiv.swap j k) k = σ j := by
    simp [Equiv.Perm.mul_apply]
  have hσi : ∀ i : Fin n, i ≠ j → i ≠ k → (σ * Equiv.swap j k) i = σ i := by
    intro i hij hik
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hij, hik]
  have hp'j : tTrans p j k t j = (1 - t) * p j + t * p k :=
    tTrans_apply_j p hjk t
  have hp'k : tTrans p j k t k = t * p j + (1 - t) * p k :=
    tTrans_apply_k p hjk t
  have h1 : (∏ i : Fin n, z (σ i) ^ p i) = R * x ^ p j * y ^ p k := by
    rw [prod_split_two (fun i : Fin n => z (σ i) ^ p i) hjk]
  have h2 : (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ p i) =
      R * x ^ p k * y ^ p j := by
    rw [prod_split_two (fun i : Fin n => z ((σ * Equiv.swap j k) i) ^ p i) hjk]
    have hR : (∏ i ∈ (Finset.univ.erase j).erase k,
        z ((σ * Equiv.swap j k) i) ^ p i) = R := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hσi i hij hik]
    rw [hR, hσj, hσk]
    simp only [x, y]
    ring
  have h3 : (∏ i : Fin n, z (σ i) ^ tTrans p j k t i) =
      R * x ^ ((1 - t) * p j + t * p k) * y ^ (t * p j + (1 - t) * p k) := by
    rw [prod_split_two (fun i : Fin n => z (σ i) ^ tTrans p j k t i) hjk]
    have hR : (∏ i ∈ (Finset.univ.erase j).erase k,
        z (σ i) ^ tTrans p j k t i) = R := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [tTrans_apply_of_ne p t hij hik]
    rw [hR, hp'j, hp'k]
  have h4 : (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i) =
      R * x ^ (t * p j + (1 - t) * p k) * y ^ ((1 - t) * p j + t * p k) := by
    rw [prod_split_two
      (fun i : Fin n => z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i) hjk]
    have hR : (∏ i ∈ (Finset.univ.erase j).erase k,
        z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i) = R := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hσi i hij hik, tTrans_apply_of_ne p t hij hik]
    rw [hR, hσj, hσk, hp'j, hp'k]
    simp only [x, y]
    ring
  have hpair := pair_tTransform_ge hx hy hpk ht0 ht1
  calc
    (∏ i : Fin n, z (σ i) ^ tTrans p j k t i) +
        (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i)
        = R * (x ^ ((1 - t) * p j + t * p k) * y ^ (t * p j + (1 - t) * p k) +
            x ^ (t * p j + (1 - t) * p k) * y ^ ((1 - t) * p j + t * p k)) := by
          rw [h3, h4]; ring
    _ ≤ R * (x ^ p j * y ^ p k + x ^ p k * y ^ p j) := by
          exact mul_le_mul_of_nonneg_left hpair hRpos.le
    _ = (∏ i : Fin n, z (σ i) ^ p i) +
        (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ p i) := by
          rw [h1, h2]; ring

lemma term_pair_lt {n : ℕ} (z p : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k)
    (hpk : p k < p j) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hz : ∀ i, 0 < z i) (σ : Equiv.Perm (Fin n)) (hxy : z (σ j) ≠ z (σ k)) :
    (∏ i : Fin n, z (σ i) ^ tTrans p j k t i) +
      (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i) <
    (∏ i : Fin n, z (σ i) ^ p i) +
      (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ p i) := by
  classical
  let R := ∏ i ∈ (Finset.univ.erase j).erase k, z (σ i) ^ p i
  let x := z (σ j)
  let y := z (σ k)
  have hx : 0 < x := hz (σ j)
  have hy : 0 < y := hz (σ k)
  have hRpos : 0 < R :=
    Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hz (σ i)) _)
  have hσj : (σ * Equiv.swap j k) j = σ k := by
    simp [Equiv.Perm.mul_apply]
  have hσk : (σ * Equiv.swap j k) k = σ j := by
    simp [Equiv.Perm.mul_apply]
  have hσi : ∀ i : Fin n, i ≠ j → i ≠ k → (σ * Equiv.swap j k) i = σ i := by
    intro i hij hik
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hij, hik]
  have hp'j : tTrans p j k t j = (1 - t) * p j + t * p k :=
    tTrans_apply_j p hjk t
  have hp'k : tTrans p j k t k = t * p j + (1 - t) * p k :=
    tTrans_apply_k p hjk t
  have h1 : (∏ i : Fin n, z (σ i) ^ p i) = R * x ^ p j * y ^ p k := by
    rw [prod_split_two (fun i : Fin n => z (σ i) ^ p i) hjk]
  have h2 : (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ p i) =
      R * x ^ p k * y ^ p j := by
    rw [prod_split_two (fun i : Fin n => z ((σ * Equiv.swap j k) i) ^ p i) hjk]
    have hR : (∏ i ∈ (Finset.univ.erase j).erase k,
        z ((σ * Equiv.swap j k) i) ^ p i) = R := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hσi i hij hik]
    rw [hR, hσj, hσk]
    simp only [x, y]
    ring
  have h3 : (∏ i : Fin n, z (σ i) ^ tTrans p j k t i) =
      R * x ^ ((1 - t) * p j + t * p k) * y ^ (t * p j + (1 - t) * p k) := by
    rw [prod_split_two (fun i : Fin n => z (σ i) ^ tTrans p j k t i) hjk]
    have hR : (∏ i ∈ (Finset.univ.erase j).erase k,
        z (σ i) ^ tTrans p j k t i) = R := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [tTrans_apply_of_ne p t hij hik]
    rw [hR, hp'j, hp'k]
  have h4 : (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i) =
      R * x ^ (t * p j + (1 - t) * p k) * y ^ ((1 - t) * p j + t * p k) := by
    rw [prod_split_two
      (fun i : Fin n => z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i) hjk]
    have hR : (∏ i ∈ (Finset.univ.erase j).erase k,
        z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i) = R := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hσi i hij hik, tTrans_apply_of_ne p t hij hik]
    rw [hR, hσj, hσk, hp'j, hp'k]
    simp only [x, y]
    ring
  have hpair := pair_tTransform_lt hx hy hpk ht0 ht1 (by simpa [x, y] using hxy)
  calc
    (∏ i : Fin n, z (σ i) ^ tTrans p j k t i) +
        (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ tTrans p j k t i)
        = R * (x ^ ((1 - t) * p j + t * p k) * y ^ (t * p j + (1 - t) * p k) +
            x ^ (t * p j + (1 - t) * p k) * y ^ ((1 - t) * p j + t * p k)) := by
          rw [h3, h4]; ring
    _ < R * (x ^ p j * y ^ p k + x ^ p k * y ^ p j) := by
          exact mul_lt_mul_of_pos_left hpair hRpos
    _ = (∏ i : Fin n, z (σ i) ^ p i) +
        (∏ i : Fin n, z ((σ * Equiv.swap j k) i) ^ p i) := by
          rw [h1, h2]; ring

lemma sum_add_comp_mulRight {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ)
    (s : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), (f σ + f (σ * s))) = 2 * ∑ σ, f σ := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight s) f

lemma symmMean_tTrans_le {n : ℕ} (z p : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k)
    (hpk : p k < p j) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hz : ∀ i, 0 < z i) :
    symmMean z (tTrans p j k t) ≤ symmMean z p := by
  classical
  rw [symmMean_eq_sum_apply z (tTrans p j k t), symmMean_eq_sum_apply z p]
  let f' : Equiv.Perm (Fin n) → ℝ :=
    fun σ => ∏ i : Fin n, z (σ i) ^ tTrans p j k t i
  let f : Equiv.Perm (Fin n) → ℝ :=
    fun σ => ∏ i : Fin n, z (σ i) ^ p i
  change (∑ σ : Equiv.Perm (Fin n), f' σ) ≤ ∑ σ : Equiv.Perm (Fin n), f σ
  have hpair : ∀ σ : Equiv.Perm (Fin n),
      f' σ + f' (σ * Equiv.swap j k) ≤ f σ + f (σ * Equiv.swap j k) := by
    intro σ
    exact term_pair_le z p hjk hpk ht0 ht1 hz σ
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hpair σ)
  rw [sum_add_comp_mulRight f' (Equiv.swap j k),
    sum_add_comp_mulRight f (Equiv.swap j k)] at hsum
  linarith

lemma exists_perm_apply_ne {n : ℕ} {z : Fin n → ℝ} {j k : Fin n} (hjk : j ≠ k)
    (hne : ∃ i₁ i₂, z i₁ ≠ z i₂) :
    ∃ σ : Equiv.Perm (Fin n), z (σ j) ≠ z (σ k) := by
  obtain ⟨i₁, i₂, hzi⟩ := hne
  have hi12 : i₁ ≠ i₂ := by
    intro h
    subst h
    exact hzi rfl
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap j i₁
  have hσ₁j : σ₁ j = i₁ := by
    simp [σ₁]
  have hσ₁k_ne : σ₁ k ≠ i₁ := by
    intro h
    have hc : σ₁ (σ₁ k) = σ₁ i₁ := congrArg σ₁ h
    have hck : σ₁ (σ₁ k) = k := by
      simp [σ₁]
    have hci : σ₁ i₁ = j := by
      simp [σ₁]
    rw [hck, hci] at hc
    exact hjk hc.symm
  let τ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ k) i₂
  let σ₀ : Equiv.Perm (Fin n) := τ * σ₁
  have hσ₀j : σ₀ j = i₁ := by
    simp only [σ₀, Equiv.Perm.mul_apply, hσ₁j]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hσ₁k_ne) hi12
  have hσ₀k : σ₀ k = i₂ := by
    simp only [σ₀, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (σ₁ k) i₂
  refine ⟨σ₀, ?_⟩
  rw [hσ₀j, hσ₀k]
  exact hzi

lemma symmMean_tTrans_lt {n : ℕ} (z p : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k)
    (hpk : p k < p j) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hz : ∀ i, 0 < z i) (hne : ∃ i₁ i₂, z i₁ ≠ z i₂) :
    symmMean z (tTrans p j k t) < symmMean z p := by
  classical
  rw [symmMean_eq_sum_apply z (tTrans p j k t), symmMean_eq_sum_apply z p]
  let f' : Equiv.Perm (Fin n) → ℝ :=
    fun σ => ∏ i : Fin n, z (σ i) ^ tTrans p j k t i
  let f : Equiv.Perm (Fin n) → ℝ :=
    fun σ => ∏ i : Fin n, z (σ i) ^ p i
  change (∑ σ : Equiv.Perm (Fin n), f' σ) < ∑ σ : Equiv.Perm (Fin n), f σ
  have hle : ∀ σ : Equiv.Perm (Fin n),
      f' σ + f' (σ * Equiv.swap j k) ≤ f σ + f (σ * Equiv.swap j k) := by
    intro σ
    exact term_pair_le z p hjk hpk ht0 ht1 hz σ
  obtain ⟨σ0, hσ0⟩ := exists_perm_apply_ne hjk hne
  have hlt : f' σ0 + f' (σ0 * Equiv.swap j k) < f σ0 + f (σ0 * Equiv.swap j k) := by
    exact term_pair_lt z p hjk hpk ht0 ht1 hz σ0 hσ0
  have hsumlt : (∑ σ : Equiv.Perm (Fin n), (f' σ + f' (σ * Equiv.swap j k))) <
      ∑ σ : Equiv.Perm (Fin n), (f σ + f (σ * Equiv.swap j k)) :=
    Finset.sum_lt_sum (fun σ _ => hle σ) ⟨σ0, Finset.mem_univ _, hlt⟩
  rw [sum_add_comp_mulRight f' (Equiv.swap j k),
    sum_add_comp_mulRight f (Equiv.swap j k)] at hsumlt
  linarith
