import Solution.Sinkhorn.Basic
import Solution.Sinkhorn.Uniqueness

namespace Sinkhorn

/-- Continuity of a finite sum of continuous real-valued functions, by induction on the
index finset. -/
lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty =>
      intro _
      simpa using continuous_const
  | @insert a s ha ih =>
      intro hf
      have h := (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      simpa [Finset.sum_insert ha] using h

/-- The log-sum-exp cost function whose minimizer gives the Sinkhorn scaling. -/
noncomputable def cost {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ i, ∑ j, A i j * Real.exp (p.1 i + p.2 j)) - (∑ i, p.1 i) - (∑ j, p.2 j)

lemma cost_continuous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (cost A) := by
  unfold cost
  refine ((?hE).sub ?hU).sub ?hV
  · refine continuous_finset_sum' _ (fun i _ => ?_)
    refine continuous_finset_sum' _ (fun j _ => ?_)
    exact continuous_const.mul
      (Real.continuous_exp.comp
        (((continuous_apply i).comp continuous_fst).add
          ((continuous_apply j).comp continuous_snd)))
  · exact continuous_finset_sum' _ (fun i _ => (continuous_apply i).comp continuous_fst)
  · exact continuous_finset_sum' _ (fun j _ => (continuous_apply j).comp continuous_snd)

/-- Translation invariance of the cost along the gauge direction. -/
lemma cost_translation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (c : ℝ) :
    cost A ((fun i => u i - c), (fun j => v j + c)) = cost A (u, v) := by
  have hexp : ∀ i j : Fin n, (u i - c) + (v j + c) = u i + v j := fun i j => by ring
  have hN : (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold cost
  simp only [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  ring

lemma exp_ge_sq_half {t : ℝ} (ht : 0 ≤ t) : (t / 2) ^ 2 ≤ Real.exp t := by
  have h1 : t / 2 ≤ Real.exp (t / 2) := by
    have h := Real.add_one_le_exp (t / 2)
    linarith
  have h2 : (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h3] at h2
  exact h2

/-- The one-dimensional profile `m * exp t - t / N` is bounded below. -/
lemma psi_lower {m N : ℝ} (hm : 0 < m) (hN : 0 < N) (t : ℝ) :
    -1 / (m * N ^ 2) ≤ m * Real.exp t - t / N := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hN0 : N ≠ 0 := ne_of_gt hN
  rcases le_or_lt t 0 with ht | ht
  · have hc0 : -1 / (m * N ^ 2) ≤ 0 := by
      have hpos : (0 : ℝ) < 1 / (m * N ^ 2) := by positivity
      linarith
    have h1 : 0 ≤ m * Real.exp t := mul_nonneg hm.le (Real.exp_pos t).le
    have h2 : 0 ≤ -t / N := div_nonneg (by linarith) hN.le
    linarith
  · have hexp : (t / 2) ^ 2 ≤ Real.exp t := exp_ge_sq_half ht.le
    have hsq : (0 : ℝ) ≤ m * (t / 2 - 1 / (m * N)) ^ 2 :=
      mul_nonneg hm.le (sq_nonneg _)
    have hid : m * (t / 2) ^ 2 - t / N - (-1 / (m * N ^ 2))
        = m * (t / 2 - 1 / (m * N)) ^ 2 := by
      field_simp
      ring
    have h3 : m * (t / 2) ^ 2 - t / N ≤ m * Real.exp t - t / N := by
      have hmul := mul_le_mul_of_nonneg_left hexp hm.le
      linarith
    linarith

/-- For large `t`, the profile dominates the linear term. -/
lemma psi_ge_of_large {m N : ℝ} (hm : 0 < m) (hN : 0 < N) {t : ℝ}
    (ht : 8 / (m * N) ≤ t) : t / N ≤ m * Real.exp t - t / N := by
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hexp : (t / 2) ^ 2 ≤ Real.exp t := exp_ge_sq_half htpos.le
  have h8 : (8 : ℝ) ≤ t * (m * N) := (div_le_iff₀ (mul_pos hm hN)).mp ht
  have hquad : 2 * t / N ≤ m * t ^ 2 / 4 := by
    rw [div_le_iff₀ hN]
    nlinarith [h8, htpos, mul_le_mul_of_nonneg_right h8 htpos.le]
  have h1 : m * (t / 2) ^ 2 ≤ m * Real.exp t :=
    mul_le_mul_of_nonneg_left hexp hm.le
  have h2 : m * (t / 2) ^ 2 = m * t ^ 2 / 4 := by ring
  linarith

/-- Existence of the Sinkhorn scaling, by minimizing the log-sum-exp cost. -/
lemma exists_scaling {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ (r s : Fin n → ℝ), (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧
      Matrix.diagonal r * A * Matrix.diagonal s ∈ doublyStochastic ℝ (Fin n) := by
  classical
  have hN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN0 : (n : ℝ) ≠ 0 := ne_of_gt hN
  have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨m, hmpos, hmle⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i j, m ≤ A i j := by
    have hne2 : (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(i0, i0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    obtain ⟨⟨im, jm⟩, -, hm_min⟩ :=
      Finset.exists_min_image _ (fun ij : Fin n × Fin n => A ij.1 ij.2) hne2
    refine ⟨A im jm, hA im jm, fun i j => ?_⟩
    exact hm_min (i, j)
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  set S0 : ℝ := cost A (0, 0) with hS0def
  have hcost0 : cost A (0, 0) = ∑ i, ∑ j, A i j := by
    unfold cost
    simp
  have hS0pos : 0 < S0 := by
    rw [hS0def, hcost0]
    exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => hA i j) hne) hne
  set c0 : ℝ := -1 / (m * (n : ℝ) ^ 2) with hc0def
  set U1 : ℝ := S0 - ((n : ℝ) * (n : ℝ) - 1) * c0 with hU1def
  have hc0neg : c0 < 0 := by
    rw [hc0def]
    have hpos : (0 : ℝ) < 1 / (m * (n : ℝ) ^ 2) := by positivity
    linarith
  have hU1ge : S0 ≤ U1 := by
    rw [hU1def]
    have h1 : (0 : ℝ) ≤ (n : ℝ) * (n : ℝ) - 1 := by nlinarith [hN1, hN]
    have h2 : ((n : ℝ) * (n : ℝ) - 1) * c0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 hc0neg.le
    linarith
  have hU1pos : 0 < U1 := lt_of_lt_of_le hS0pos hU1ge
  set R : ℝ := 8 / (m * (n : ℝ)) + (n : ℝ) * U1 with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]
    have h1 : (0 : ℝ) < 8 / (m * (n : ℝ)) := by positivity
    have h2 : (0 : ℝ) ≤ (n : ℝ) * U1 := mul_nonneg hN.le hU1pos.le
    linarith
  -- The coercivity trap: every `u i + v j` is trapped in `[-R, R]` on the sublevel set.
  have htrap : ∀ (u v : Fin n → ℝ), cost A (u, v) ≤ S0 →
      ∀ i j, |u i + v j| ≤ R := by
    intro u v hcost i j
    set τ : Fin n × Fin n → ℝ := fun p =>
      A p.1 p.2 * Real.exp (u p.1 + v p.2) - (u p.1 + v p.2) / (n : ℝ) with hτdef
    have hτ_apply : ∀ p, τ p
        = A p.1 p.2 * Real.exp (u p.1 + v p.2) - (u p.1 + v p.2) / (n : ℝ) :=
      fun _ => rfl
    have hlin : ∑ i, ∑ j, (u i + v j) / (n : ℝ) = (∑ i, u i) + (∑ j, v j) := by
      calc ∑ i, ∑ j, (u i + v j) / (n : ℝ)
          = ∑ i, ((∑ j, u i) + (∑ j, v j)) / (n : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_div, Finset.sum_add_distrib]
        _ = ∑ i, ((n : ℝ) * u i + ∑ j, v j) / (n : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ i, (u i + (∑ j, v j) / (n : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            field_simp
            ring
        _ = (∑ i, u i) + (∑ j, v j) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hN0]
    have hτsum : ∑ p ∈ Finset.univ ×ˢ Finset.univ, τ p = cost A (u, v) := by
      have h1 : ∑ p ∈ Finset.univ ×ˢ Finset.univ, τ p
          = ∑ i, ∑ j, (A i j * Real.exp (u i + v j) - (u i + v j) / (n : ℝ)) := by
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hτ_apply (i, j)
      rw [h1]
      unfold cost
      simp only [Finset.sum_sub_distrib, hlin]
    have hτge : ∀ p, c0 ≤ τ p := by
      intro p
      rw [hτ_apply]
      have h1 : m * Real.exp (u p.1 + v p.2) - (u p.1 + v p.2) / (n : ℝ) ≤
          A p.1 p.2 * Real.exp (u p.1 + v p.2) - (u p.1 + v p.2) / (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right (hmle p.1 p.2) (Real.exp_pos _).le
        linarith
      have h2 := psi_lower hmpos hN (u p.1 + v p.2)
      rw [hc0def]
      linarith
    have hmem : (i, j) ∈ Finset.univ ×ˢ Finset.univ :=
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hcard : (((Finset.univ ×ˢ Finset.univ).erase (i, j)).card : ℝ)
        = (n : ℝ) * (n : ℝ) - 1 := by
      have h1n : 1 ≤ n * n :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hn.ne' hn.ne')
      rw [Finset.card_erase_of_mem hmem, Finset.card_product, Finset.card_univ,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_sub h1n]
      push_cast
      ring
    have hτle : τ (i, j) ≤ U1 := by
      have hsplit := Finset.add_sum_erase (Finset.univ ×ˢ Finset.univ) τ hmem
      have herase := Finset.card_nsmul_le_sum _ τ c0 (fun p _ => hτge p)
      rw [nsmul_eq_mul, hcard] at herase
      rw [hτsum] at hsplit
      rw [hU1def]
      linarith
    have hψle : m * Real.exp (u i + v j) - (u i + v j) / (n : ℝ) ≤ U1 := by
      have hmul := mul_le_mul_of_nonneg_right (hmle i j) (Real.exp_pos _).le
      have hτij : τ (i, j)
          = A i j * Real.exp (u i + v j) - (u i + v j) / (n : ℝ) := hτ_apply (i, j)
      linarith
    set w : ℝ := u i + v j with hwdef
    have hRge1 : (8 : ℝ) / (m * (n : ℝ)) ≤ R := by
      rw [hRdef]
      have h2 : (0 : ℝ) ≤ (n : ℝ) * U1 := mul_nonneg hN.le hU1pos.le
      linarith
    have hRge2 : (n : ℝ) * U1 ≤ R := by
      rw [hRdef]
      have h1 : (0 : ℝ) < 8 / (m * (n : ℝ)) := by positivity
      linarith
    apply abs_le.mpr
    constructor
    · rcases le_or_lt w 0 with hw | hw
      · have h1 : 0 ≤ m * Real.exp w := mul_nonneg hmpos.le (Real.exp_pos w).le
        have h2 : -w / (n : ℝ) ≤ U1 := by linarith [hψle]
        have h3 : -w ≤ (n : ℝ) * U1 := by
          have := (div_le_iff₀ hN).mp h2
          linarith [this]
        linarith [hRge2]
      · have : -R ≤ 0 := by linarith [hRpos.le]
        linarith
    · rcases lt_or_ge w (8 / (m * (n : ℝ))) with hw | hw
      · linarith [hRge1]
      · have h1 : w / (n : ℝ) ≤ U1 :=
          le_trans (psi_ge_of_large hmpos hN hw) hψle
        have h2 : w ≤ (n : ℝ) * U1 := by
          have h3 := (div_le_iff₀ hN).mp h1
          rw [mul_comm] at h3
          exact h3
        linarith [hRge2]
  -- The compact gauge slice and a minimizer on it.
  set K : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    ((Set.univ.pi fun _ => Set.Icc (-(2 * R)) (2 * R)) ×ˢ
      (Set.univ.pi fun _ => Set.Icc (-R) R)) ∩ {p | p.1 i0 = 0} with hKdef
  have hKcompact : IsCompact K := by
    rw [hKdef]
    exact (IsCompact.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
      (isCompact_univ_pi (fun _ => isCompact_Icc))).inter_right
        (isClosed_eq ((continuous_apply i0).comp continuous_fst) continuous_const)
  have h00K : (0, 0) ∈ K := by
    rw [hKdef]
    constructor
    · constructor
      · rw [Set.mem_univ_pi]
        intro i
        simp only [Pi.zero_apply]
        exact ⟨by linarith [hRpos.le], by linarith [hRpos.le]⟩
      · rw [Set.mem_univ_pi]
        intro j
        simp only [Pi.zero_apply]
        exact ⟨by linarith [hRpos.le], by linarith [hRpos.le]⟩
    · simp
  have hKne : K.Nonempty := ⟨(0, 0), h00K⟩
  obtain ⟨pstar, hpstarK, hpstarmin⟩ :=
    hKcompact.exists_isMinOn hKne (cost_continuous A).continuousOn
  have hpstarmin' : ∀ q ∈ K, cost A pstar ≤ cost A q :=
    Filter.eventually_principal.mp hpstarmin
  have hglobal : ∀ q, cost A pstar ≤ cost A q := by
    intro q
    rcases le_or_lt (cost A q) S0 with hc | hc
    · set q' : (Fin n → ℝ) × (Fin n → ℝ) :=
        ((fun i => q.1 i - q.1 i0), (fun j => q.2 j + q.1 i0)) with hq'def
      have hq'K : q' ∈ K := by
        constructor
        · constructor
          · rw [Set.mem_univ_pi]
            intro i
            have e : q.1 i - q.1 i0 = (q.1 i + q.2 i0) - (q.1 i0 + q.2 i0) := by ring
            have habs := abs_add (q.1 i + q.2 i0) (-(q.1 i0 + q.2 i0))
            rw [abs_neg] at habs
            have e2 : (q.1 i + q.2 i0) + (-(q.1 i0 + q.2 i0))
                = (q.1 i + q.2 i0) - (q.1 i0 + q.2 i0) := by ring
            rw [e2] at habs
            have hbound : |q.1 i - q.1 i0| ≤ 2 * R := by
              rw [e]
              have h1 := htrap q.1 q.2 hc i i0
              have h2 := htrap q.1 q.2 hc i0 i0
              linarith [habs, h1, h2]
            exact abs_le.mp hbound
          · rw [Set.mem_univ_pi]
            intro j
            have e : q.2 j + q.1 i0 = q.1 i0 + q.2 j := by ring
            have hbound : |q.2 j + q.1 i0| ≤ R := by
              rw [e]
              exact htrap q.1 q.2 hc i0 j
            exact abs_le.mp hbound
        · show q'.1 i0 = 0
          rw [hq'def]
          simp
      have hcosteq : cost A q' = cost A q := cost_translation A q.1 q.2 (q.1 i0)
      have hle := hpstarmin' q' hq'K
      rwa [hcosteq] at hle
    · have hle := hpstarmin' (0, 0) h00K
      rw [← hS0def] at hle
      linarith
  -- First-order optimality in each row.
  have hrow_opt : ∀ i, ∑ j, A i j * Real.exp (pstar.1 i + pstar.2 j) = 1 := by
    intro i
    set C : ℝ := (∑ i' ∈ Finset.univ.erase i,
        ∑ j, A i' j * Real.exp (pstar.1 i' + pstar.2 j))
      - (∑ i' ∈ Finset.univ.erase i, pstar.1 i') - (∑ j, pstar.2 j) with hCdef
    have hfun : ∀ t : ℝ,
        cost A (Function.update pstar.1 i (pstar.1 i + t), pstar.2)
          = (∑ j, A i j * Real.exp (pstar.1 i + t + pstar.2 j)) - (pstar.1 i + t) + C := by
      intro t
      have hexp : (∑ i', ∑ j, A i' j * Real.exp
            (Function.update pstar.1 i (pstar.1 i + t) i' + pstar.2 j))
          = (∑ j, A i j * Real.exp (pstar.1 i + t + pstar.2 j))
            + ∑ i' ∈ Finset.univ.erase i,
              ∑ j, A i' j * Real.exp (pstar.1 i' + pstar.2 j) := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun i' => ∑ j, A i' j * Real.exp
            (Function.update pstar.1 i (pstar.1 i + t) i' + pstar.2 j)) (Finset.mem_univ i)]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by rw [Function.update_self]
        · exact Finset.sum_congr rfl fun i' hi' => by
            rw [Finset.sum_congr rfl (g := fun j =>
              A i' j * Real.exp (pstar.1 i' + pstar.2 j)) fun j _ => by
              rw [Function.update_noteq (Finset.ne_of_mem_erase hi')]]
      have hlin : (∑ i', Function.update pstar.1 i (pstar.1 i + t) i')
          = (pstar.1 i + t) + ∑ i' ∈ Finset.univ.erase i, pstar.1 i' := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun i' => Function.update pstar.1 i (pstar.1 i + t) i') (Finset.mem_univ i),
          Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun i' hi' => by
          rw [Function.update_noteq (Finset.ne_of_mem_erase hi')]
      show ((∑ i', ∑ j, A i' j * Real.exp
          (Function.update pstar.1 i (pstar.1 i + t) i' + pstar.2 j))
        - (∑ i', Function.update pstar.1 i (pstar.1 i + t) i')
        - (∑ j, pstar.2 j)) = _
      rw [hexp, hlin, hCdef]
      ring
    have hterm : ∀ j ∈ Finset.univ,
        HasDerivAt (fun t : ℝ => A i j * Real.exp (pstar.1 i + t + pstar.2 j))
          (A i j * Real.exp (pstar.1 i + pstar.2 j)) 0 := by
      intro j _
      have h1 : HasDerivAt (fun t : ℝ => pstar.1 i + t + pstar.2 j) 1 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (pstar.1 i)).add
          (hasDerivAt_id' (0 : ℝ))).add_const (pstar.2 j)
      have h2 := (h1.exp).const_mul (A i j)
      simpa using h2
    have hsum : HasDerivAt (fun t : ℝ => ∑ j, A i j * Real.exp (pstar.1 i + t + pstar.2 j))
        (∑ j, A i j * Real.exp (pstar.1 i + pstar.2 j)) 0 := by
      have h := HasDerivAt.sum hterm
      simpa [Finset.sum_apply] using h
    have hlin : HasDerivAt (fun t : ℝ => pstar.1 i + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (pstar.1 i)).add (hasDerivAt_id' (0 : ℝ))
    have hderiv : HasDerivAt
        (fun t => cost A (Function.update pstar.1 i (pstar.1 i + t), pstar.2))
        ((∑ j, A i j * Real.exp (pstar.1 i + pstar.2 j)) - 1) 0 := by
      have h3 := (hsum.sub hlin).add_const C
      exact h3.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext hfun)) (hfun 0)
    have hmin : IsLocalMin
        (fun t => cost A (Function.update pstar.1 i (pstar.1 i + t), pstar.2)) 0 := by
      refine Filter.eventually_of_forall fun t => ?_
      have h0 : Function.update pstar.1 i (pstar.1 i + (0 : ℝ)) = pstar.1 := by
        funext k
        by_cases hk : k = i
        · subst hk
          simp [Function.update_self]
        · rw [Function.update_noteq hk]
      have hle := hglobal (Function.update pstar.1 i (pstar.1 i + t), pstar.2)
      rw [h0] at hle
      exact hle
    have hz := hmin.hasDerivAt_eq_zero hderiv
    exact sub_eq_zero.mp hz
  -- First-order optimality in each column.
  have hcol_opt : ∀ j, ∑ i, A i j * Real.exp (pstar.1 i + pstar.2 j) = 1 := by
    intro j
    set C' : ℝ := (∑ j' ∈ Finset.univ.erase j,
        ∑ i, A i j' * Real.exp (pstar.1 i + pstar.2 j'))
      - (∑ j' ∈ Finset.univ.erase j, pstar.2 j') - (∑ i, pstar.1 i) with hC'def
    have hfun : ∀ t : ℝ,
        cost A (pstar.1, Function.update pstar.2 j (pstar.2 j + t))
          = (∑ i, A i j * Real.exp (pstar.1 i + (pstar.2 j + t)))
            - (pstar.2 j + t) + C' := by
      intro t
      have hexp : (∑ i, ∑ j', A i j' * Real.exp
            (pstar.1 i + Function.update pstar.2 j (pstar.2 j + t) j'))
          = (∑ i, A i j * Real.exp (pstar.1 i + (pstar.2 j + t)))
            + ∑ j' ∈ Finset.univ.erase j,
              ∑ i, A i j' * Real.exp (pstar.1 i + pstar.2 j') := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ
          (fun j' => ∑ i, A i j' * Real.exp
            (pstar.1 i + Function.update pstar.2 j (pstar.2 j + t) j'))
          (Finset.mem_univ j)]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by rw [Function.update_self]
        · exact Finset.sum_congr rfl fun j' hj' => by
            rw [Finset.sum_congr rfl (g := fun i =>
              A i j' * Real.exp (pstar.1 i + pstar.2 j')) fun i _ => by
              rw [Function.update_noteq (Finset.ne_of_mem_erase hj')]]
      have hlin : (∑ j', Function.update pstar.2 j (pstar.2 j + t) j')
          = (pstar.2 j + t) + ∑ j' ∈ Finset.univ.erase j, pstar.2 j' := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j' => Function.update pstar.2 j (pstar.2 j + t) j') (Finset.mem_univ j),
          Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun j' hj' => by
          rw [Function.update_noteq (Finset.ne_of_mem_erase hj')]
      show ((∑ i, ∑ j', A i j' * Real.exp
          (pstar.1 i + Function.update pstar.2 j (pstar.2 j + t) j'))
        - (∑ i, pstar.1 i)
        - (∑ j', Function.update pstar.2 j (pstar.2 j + t) j')) = _
      rw [hexp, hlin, hC'def]
      ring
    have hterm : ∀ i ∈ Finset.univ,
        HasDerivAt (fun t : ℝ => A i j * Real.exp (pstar.1 i + (pstar.2 j + t)))
          (A i j * Real.exp (pstar.1 i + pstar.2 j)) 0 := by
      intro i _
      have h1 : HasDerivAt (fun t : ℝ => pstar.1 i + (pstar.2 j + t)) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (pstar.1 i)).add
          ((hasDerivAt_const (0 : ℝ) (pstar.2 j)).add (hasDerivAt_id' (0 : ℝ)))
      have h2 := (h1.exp).const_mul (A i j)
      simpa using h2
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ i, A i j * Real.exp (pstar.1 i + (pstar.2 j + t)))
        (∑ i, A i j * Real.exp (pstar.1 i + pstar.2 j)) 0 := by
      have h := HasDerivAt.sum hterm
      simpa [Finset.sum_apply] using h
    have hlin : HasDerivAt (fun t : ℝ => pstar.2 j + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (pstar.2 j)).add (hasDerivAt_id' (0 : ℝ))
    have hderiv : HasDerivAt
        (fun t => cost A (pstar.1, Function.update pstar.2 j (pstar.2 j + t)))
        ((∑ i, A i j * Real.exp (pstar.1 i + pstar.2 j)) - 1) 0 := by
      have h3 := (hsum.sub hlin).add_const C'
      exact h3.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext hfun)) (hfun 0)
    have hmin : IsLocalMin
        (fun t => cost A (pstar.1, Function.update pstar.2 j (pstar.2 j + t))) 0 := by
      refine Filter.eventually_of_forall fun t => ?_
      have h0 : Function.update pstar.2 j (pstar.2 j + (0 : ℝ)) = pstar.2 := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp [Function.update_self]
        · rw [Function.update_noteq hk]
      have hle := hglobal (pstar.1, Function.update pstar.2 j (pstar.2 j + t))
      rw [h0] at hle
      exact hle
    have hz := hmin.hasDerivAt_eq_zero hderiv
    exact sub_eq_zero.mp hz
  -- Assemble the scaling.
  refine ⟨fun i => Real.exp (pstar.1 i), fun j => Real.exp (pstar.2 j),
    fun i => Real.exp_pos _, fun j => Real.exp_pos _, ?_⟩
  have hentry : ∀ i j, (Matrix.diagonal (fun i => Real.exp (pstar.1 i)) * A *
        Matrix.diagonal (fun j => Real.exp (pstar.2 j))) i j
      = A i j * Real.exp (pstar.1 i + pstar.2 j) := by
    intro i j
    rw [scaled_apply, Real.exp_add]
    ring
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => by rw [hentry]; positivity, ?_, ?_⟩
  · intro i
    rw [Finset.sum_congr rfl (g := fun j => A i j * Real.exp (pstar.1 i + pstar.2 j))
      (fun j _ => hentry i j)]
    exact hrow_opt i
  · intro j
    rw [Finset.sum_congr rfl (g := fun i => A i j * Real.exp (pstar.1 i + pstar.2 j))
      (fun i _ => hentry i j)]
    exact hcol_opt j

end Sinkhorn
