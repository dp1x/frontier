import Mathlib
import Solution.Muirhead.Majorize
import Solution.Muirhead.Descent

open scoped BigOperators

def stepVec {n : ℕ} (K : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun j => if j.val < K then t else 1

lemma sum_eq_of_symmMean_le {n : ℕ} {q p : Fin n → ℝ}
    (h : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) → symmMean z q ≤ symmMean z p) :
    (∑ i : Fin n, q i) = ∑ i : Fin n, p i := by
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have h2 := h (fun _ : Fin n => (2 : ℝ)) (fun _ => by norm_num)
  have hhalf := h (fun _ : Fin n => (1 / 2 : ℝ)) (fun _ => by norm_num)
  rw [symmMean_const q (by norm_num : (0 : ℝ) < 2),
    symmMean_const p (by norm_num : (0 : ℝ) < 2)] at h2
  rw [symmMean_const q (by norm_num : (0 : ℝ) < 1 / 2),
    symmMean_const p (by norm_num : (0 : ℝ) < 1 / 2)] at hhalf
  have hpow2 : (2 : ℝ) ^ (∑ i : Fin n, q i) ≤ (2 : ℝ) ^ (∑ i : Fin n, p i) := by
    have h2' : (2 : ℝ) ^ (∑ i : Fin n, q i) * (Nat.factorial n : ℝ) ≤
        (2 : ℝ) ^ (∑ i : Fin n, p i) * (Nat.factorial n : ℝ) := by
      simpa [mul_comm] using h2
    exact (mul_le_mul_iff_left₀ hfac).mp h2'
  have hpowhalf : ((1 / 2 : ℝ) ^ (∑ i : Fin n, q i)) ≤
      (1 / 2 : ℝ) ^ (∑ i : Fin n, p i) := by
    have hhalf' : (1 / 2 : ℝ) ^ (∑ i : Fin n, q i) * (Nat.factorial n : ℝ) ≤
        (1 / 2 : ℝ) ^ (∑ i : Fin n, p i) * (Nat.factorial n : ℝ) := by
      simpa [mul_comm] using hhalf
    exact (mul_le_mul_iff_left₀ hfac).mp hhalf'
  have hle1 : (∑ i : Fin n, q i) ≤ ∑ i : Fin n, p i :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow2
  have hle2 : (∑ i : Fin n, p i) ≤ ∑ i : Fin n, q i :=
    (Real.rpow_le_rpow_left_iff_of_base_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mp hpowhalf
  exact le_antisymm hle1 hle2

lemma step_term_eq {n : ℕ} (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    {K : ℕ} {t : ℝ} (ht : 0 < t) :
    (∏ i : Fin n, stepVec (n := n) K t (σ i) ^ u i) =
      t ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n => (σ i).val < K), u i) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (σ i).val < K)
  have hterm : ∀ i : Fin n, stepVec (n := n) K t (σ i) ^ u i =
      if i ∈ S then t ^ u i else 1 := by
    intro i
    by_cases h : (σ i).val < K
    · have hi : i ∈ S := by simp [S, h]
      simp [stepVec, h, hi]
    · have hi : i ∉ S := by simp [S, h]
      simp [stepVec, h, hi, Real.one_rpow]
  calc
    (∏ i : Fin n, stepVec (n := n) K t (σ i) ^ u i)
        = ∏ i : Fin n, (if i ∈ S then t ^ u i else 1) := by
            refine Finset.prod_congr rfl ?_
            intro i _
            exact hterm i
    _ = ∏ i ∈ S, t ^ u i := Fintype.prod_ite_mem S (fun i => t ^ u i)
    _ = t ^ (∑ i ∈ S, u i) := (Real.rpow_sum_of_pos ht u S).symm

lemma step_term_refl {n : ℕ} (u : Fin n → ℝ) {K : ℕ} {t : ℝ} (ht : 0 < t) :
    (∏ i : Fin n, stepVec (n := n) K t
        ((1 : Equiv.Perm (Fin n)) i) ^ u i) = t ^ prefixSum u K := by
  rw [step_term_eq u 1 ht]
  rfl

lemma step_term_le {n : ℕ} {u : Fin n → ℝ} (hu : Antitone u) {K : ℕ} {t : ℝ}
    (ht1 : 1 ≤ t) (hK : K ≤ n) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, stepVec (n := n) K t (σ i) ^ u i) ≤ t ^ prefixSum u K := by
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [step_term_eq u σ ht]
  refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
  have hTK : (Finset.univ.filter (fun i : Fin n => (σ i).val < K)).card = K :=
    card_preimage_filter_lt σ hK
  exact sum_le_prefix_of_card hu _ hTK hK

lemma symmMean_step_le {n : ℕ} {p : Fin n → ℝ} (hp : Antitone p)
    {K : ℕ} (hK : K ≤ n) {t : ℝ} (ht1 : 1 ≤ t) :
    symmMean (stepVec (n := n) K t) p ≤
      (Nat.factorial n : ℝ) * t ^ prefixSum p K := by
  classical
  rw [symmMean_eq_sum_apply]
  calc
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, stepVec (n := n) K t (σ i) ^ p i)
        ≤ ∑ _σ : Equiv.Perm (Fin n), t ^ prefixSum p K := by
            refine Finset.sum_le_sum ?_
            intro σ _
            exact step_term_le hp ht1 hK σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * t ^ prefixSum p K := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Nat.factorial n : ℝ) * t ^ prefixSum p K := by
            rw [Fintype.card_perm, Fintype.card_fin]

lemma step_term_le_symmMean {n : ℕ} {q : Fin n → ℝ} {K : ℕ} {t : ℝ} (ht : 0 < t) :
    t ^ prefixSum q K ≤ symmMean (stepVec (n := n) K t) q := by
  classical
  have hbase_pos : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      0 < stepVec (n := n) K t (σ i) := by
    intro σ i
    dsimp [stepVec]
    split_ifs with h
    · exact ht
    · norm_num
  rw [symmMean_eq_sum_apply]
  have hle := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun σ : Equiv.Perm (Fin n) =>
      ∏ i : Fin n, stepVec (n := n) K t (σ i) ^ q i)
    (fun σ _ => Finset.prod_nonneg (fun i _ =>
      (Real.rpow_pos_of_pos (hbase_pos σ i) _).le))
    (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
  have hterm1 : (∏ i : Fin n, stepVec (n := n) K t
      ((1 : Equiv.Perm (Fin n)) i) ^ q i) = t ^ prefixSum q K := step_term_refl q ht
  rw [← hterm1]
  exact hle

lemma prefix_le_of_symmMean_le {n : ℕ} {q p : Fin n → ℝ}
    (_hq : Antitone q) (hp : Antitone p)
    (h : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) → symmMean z q ≤ symmMean z p)
    (hsum : ∑ i : Fin n, q i = ∑ i : Fin n, p i) :
    ∀ K : ℕ, prefixSum q K ≤ prefixSum p K := by
  intro K
  by_cases hK0 : K = 0
  · subst hK0
    rw [prefixSum_zero, prefixSum_zero]
  by_cases hKn : n ≤ K
  · rw [prefixSum_full q hKn, prefixSum_full p hKn, hsum]
  have hKlt : K < n := lt_of_not_ge hKn
  have hKle : K ≤ n := le_of_lt hKlt
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
  by_contra hnot
  have hlt : prefixSum p K < prefixSum q K := lt_of_not_ge hnot
  let Mq := prefixSum q K
  let Mp := prefixSum p K
  have hMY : Mp < Mq := by simpa [Mp, Mq] using hlt
  let d := Mq - Mp
  have hd : 0 < d := sub_pos.mpr hMY
  let base : ℝ := (Nat.factorial n : ℝ) + 1
  have hbase_gt1 : 1 < base := by
    dsimp [base]
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    linarith
  have hbase_pos : 0 < base := lt_trans zero_lt_one hbase_gt1
  let t : ℝ := base ^ (1 / d)
  have ht_gt1 : 1 < t := by
    have hExp : 0 < 1 / d := one_div_pos.mpr hd
    have h := Real.rpow_lt_rpow zero_le_one hbase_gt1 hExp
    simpa [t, Real.one_rpow] using h
  have ht1 : 1 ≤ t := le_of_lt ht_gt1
  have ht0 : 0 < t := lt_trans zero_lt_one ht_gt1
  have htd : t ^ d = base := by
    dsimp [t]
    rw [← Real.rpow_mul hbase_pos.le (1 / d) d]
    have hdmul : (1 / d) * d = 1 := by
      field_simp [ne_of_gt hd]
    rw [hdmul, Real.rpow_one]
  have hzpos : ∀ i : Fin n, 0 < stepVec (n := n) K t i := by
    intro i
    dsimp [stepVec]
    split_ifs with h
    · exact ht0
    · norm_num
  have hlow := step_term_le_symmMean (q := q) (K := K) (t := t) ht0
  have hupp := symmMean_step_le (p := p) hp hKle ht1
  have hmid := h (stepVec (n := n) K t) hzpos
  have hchain : t ^ Mq ≤ (Nat.factorial n : ℝ) * t ^ Mp := by
    have h := le_trans (le_trans hlow hmid) hupp
    simpa [Mq, Mp] using h
  have hfactor : t ^ Mq = base * t ^ Mp := by
    have hq_eq : Mq = Mp + d := by dsimp [d]; ring
    rw [hq_eq, Real.rpow_add ht0, htd]
    ring
  have hMp_pos : 0 < t ^ Mp := Real.rpow_pos_of_pos ht0 Mp
  have hcontra : ((Nat.factorial n : ℝ) + 1) * t ^ Mp ≤
      (Nat.factorial n : ℝ) * t ^ Mp := by
    have h := hchain
    rw [hfactor] at h
    dsimp [base] at h
    exact h
  have hzero_le : t ^ Mp ≤ 0 := by
    have h' : (Nat.factorial n : ℝ) * t ^ Mp + t ^ Mp ≤
        (Nat.factorial n : ℝ) * t ^ Mp := by
      calc
        (Nat.factorial n : ℝ) * t ^ Mp + t ^ Mp =
            ((Nat.factorial n : ℝ) + 1) * t ^ Mp := by ring
        _ ≤ _ := hcontra
    linarith
  linarith

lemma majorizes_of_symmMean_le {n : ℕ} {q p : Fin n → ℝ}
    (h : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) → symmMean z q ≤ symmMean z p) :
    Majorizes q p := by
  let σp := Tuple.sortDesc p
  let σq := Tuple.sortDesc q
  have hp : Antitone (p ∘ σp) := Tuple.antitone_sortDesc p
  have hq : Antitone (q ∘ σq) := Tuple.antitone_sortDesc q
  have hsum_qp : (∑ i : Fin n, q i) = ∑ i : Fin n, p i :=
    sum_eq_of_symmMean_le h
  have hsum_sorted : (∑ i : Fin n, (q ∘ σq) i) = ∑ i : Fin n, (p ∘ σp) i := by
    have hqsum : (∑ i : Fin n, (q ∘ σq) i) = ∑ i : Fin n, q i := by
      simpa [Function.comp_apply] using Equiv.sum_comp σq q
    have hpsum : (∑ i : Fin n, (p ∘ σp) i) = ∑ i : Fin n, p i := by
      simpa [Function.comp_apply] using Equiv.sum_comp σp p
    rw [hqsum, hpsum, hsum_qp]
  have h' : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      symmMean z (q ∘ σq) ≤ symmMean z (p ∘ σp) := by
    intro z hz
    rw [symmMean_comp_perm z q σq, symmMean_comp_perm z p σp]
    exact h z hz
  have hpre : ∀ K : ℕ, prefixSum (q ∘ σq) K ≤ prefixSum (p ∘ σp) K :=
    prefix_le_of_symmMean_le hq hp h' hsum_sorted
  refine ⟨σp, σq, hp, hq, ?_, hsum_qp⟩
  intro k
  exact hpre k
