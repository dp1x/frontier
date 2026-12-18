import FormalConjectures.ErdosProblems.«1002»

open Real Set Filter Finset MeasureTheory Topology

/-
# Erdős Problem 1002 -- Phase 9 salvo candidate, round 2 (unverified)

For `0 < α < 1` and `n ≥ 1` let

`f α n = (1 / log n) * ∑ k ∈ Icc 1 n, (1 / 2 - Int.fract (α * k))`.

The problem asks whether `f · n` has an asymptotic distribution function: a
monotone `g : ℝ → ℝ` with `Tendsto g atBot (𝓝 0)`, `Tendsto g atTop (𝓝 1)`
and `volume {α ∈ (0,1) : f α n ≤ c} → g c` for every `c`.

Kesten [Ke60] proved the two-parameter version: for the sums
`∑ (1/2 - {β + α k})` with `(α, β)` ranging over the unit square the
asymptotic distribution is the Cauchy-type law
`g c = (1/π) * ∫ t in Iic (ρ * c), 1 / (1 + t^2)` with an explicit `ρ > 0`.
The one-parameter case `β = 0` asked here is the Erdős problem itself and is
still open upstream.

What is proved below: `distFn n` is a monotone map `(0,1)`-valued map, the
normalised sums are bounded by `± n / 2`, and consequently `distFn n` is `0`
far to the left and `1` far to the right.  What is missing: the actual limit
theorem (a stable-law limit for the Birkhoff sums of `1/2 - {k α}`), which is
a research-level result absent from Mathlib.
-/

namespace Erdos1002Salvo

/-- Distribution function of the normalised discrepancy sum `f α n`,
restricted to `α ∈ (0, 1)`. -/
noncomputable def distFn (n : ℕ) (c : ℝ) : ℝ :=
  (volume { α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
    (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n,
      (1 / 2 - Int.fract (α * k)) ≤ c }).toReal

lemma distFn_nonneg (n : ℕ) (c : ℝ) : 0 ≤ distFn n c := by
  unfold distFn
  exact ENNReal.toReal_nonneg

lemma distFn_le_one (n : ℕ) (c : ℝ) : distFn n c ≤ 1 := by
  unfold distFn
  have h : volume { α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n,
        (1 / 2 - Int.fract (α * k)) ≤ c } ≤ volume (Set.Ioo (0 : ℝ) 1) :=
    MeasureTheory.measure_mono fun _ hx => hx.1
  have h2 : (volume { α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n,
        (1 / 2 - Int.fract (α * k)) ≤ c }).toReal
      ≤ (volume (Set.Ioo (0 : ℝ) 1)).toReal :=
    ENNReal.toReal_mono (by rw [Real.volume_Ioo]; simp) h
  rw [Real.volume_Ioo] at h2
  simpa using h2

lemma distFn_monotone (n : ℕ) : Monotone (distFn n) := by
  intro c d hcd
  unfold distFn
  have hsub : { α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n,
        (1 / 2 - Int.fract (α * k)) ≤ c }
      ⊆ { α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n,
        (1 / 2 - Int.fract (α * k)) ≤ d } := by
    intro α hα
    exact ⟨hα.1, le_trans hα.2 hcd⟩
  have hfin : volume { α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n,
        (1 / 2 - Int.fract (α * k)) ≤ d } ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; simp)
      (MeasureTheory.measure_mono fun _ hx => hx.1)
  exact ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)

lemma log_pos_of_two_le (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log n := by
  apply Real.log_pos
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

lemma sum_half_sub_fract_lower (α : ℝ) (n : ℕ) :
    -(n : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k)) := by
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) n,
      -(1 / 2 : ℝ) ≤ 1 / 2 - Int.fract (α * k) := by
    intro k _
    have h := Int.fract_lt_one (α * k)
    linarith
  have hconst : ∑ k ∈ Finset.Icc (1 : ℕ) n, (-(1 / 2 : ℝ)) = -(n : ℝ) / 2 := by
    calc ∑ k ∈ Finset.Icc (1 : ℕ) n, (-(1 / 2 : ℝ))
        = (Finset.Icc (1 : ℕ) n).card • (-(1 / 2 : ℝ)) := Finset.sum_const
      _ = n • (-(1 / 2 : ℝ)) := by
          rw [Nat.card_Icc, show n + 1 - 1 = n by omega]
      _ = -(n : ℝ) / 2 := by
          rw [nsmul_eq_mul]
          ring
  rw [← hconst]
  exact Finset.sum_le_sum hterm

lemma sum_half_sub_fract_upper (α : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k)) ≤ (n : ℝ) / 2 := by
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) n,
      1 / 2 - Int.fract (α * k) ≤ (1 / 2 : ℝ) := by
    intro k _
    have h := Int.fract_nonneg (α * k)
    linarith
  have hconst : ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 : ℝ) = (n : ℝ) / 2 := by
    calc ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 : ℝ)
        = (Finset.Icc (1 : ℕ) n).card • (1 / 2 : ℝ) := Finset.sum_const
      _ = n • (1 / 2 : ℝ) := by
          rw [Nat.card_Icc, show n + 1 - 1 = n by omega]
      _ = (n : ℝ) / 2 := by
          rw [nsmul_eq_mul]
          ring
  rw [← hconst]
  exact Finset.sum_le_sum hterm

/-- Far to the left, the distribution function vanishes. -/
lemma distFn_eq_zero_of_lt (n : ℕ) (hn : 2 ≤ n) {c : ℝ}
    (hc : c < (1 / Real.log n) * (-(n : ℝ) / 2)) : distFn n c = 0 := by
  have hlog : 0 < Real.log n := log_pos_of_two_le n hn
  have hpos : (0 : ℝ) ≤ 1 / Real.log n := le_of_lt (one_div_pos.mpr hlog)
  unfold distFn
  have hempty : { α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n,
        (1 / 2 - Int.fract (α * k)) ≤ c } = ∅ := by
    apply Set.eq_of_subset_of_subset
    · intro α hα
      exfalso
      have h := mul_le_mul_of_nonneg_left (sum_half_sub_fract_lower α n) hpos
      linarith [hα.2]
    · exact Set.empty_subset _
  rw [hempty]
  simp

/-- Far to the right, the distribution function is one. -/
lemma distFn_eq_one_of_gt (n : ℕ) (hn : 2 ≤ n) {c : ℝ}
    (hc : (1 / Real.log n) * ((n : ℝ) / 2) < c) : distFn n c = 1 := by
  have hlog : 0 < Real.log n := log_pos_of_two_le n hn
  have hpos : (0 : ℝ) ≤ 1 / Real.log n := le_of_lt (one_div_pos.mpr hlog)
  unfold distFn
  have hfull : { α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n,
        (1 / 2 - Int.fract (α * k)) ≤ c } = Set.Ioo (0 : ℝ) 1 := by
    apply Set.eq_of_subset_of_subset
    · intro α hα
      exact hα.1
    · intro α hα
      refine ⟨hα, ?_⟩
      have h := mul_le_mul_of_nonneg_left (sum_half_sub_fract_upper α n) hpos
      linarith
  rw [hfull, Real.volume_Ioo]
  simp

end Erdos1002Salvo

theorem OMA.solution : type_of% @Erdos1002.erdos_1002 := by
  -- The whole content is Kesten's limit theorem for `distFn`:
  --
  --   ∃ g, Monotone g ∧ Tendsto g atBot (𝓝 0) ∧ Tendsto g atTop (𝓝 1) ∧
  --     ∀ c, Tendsto (fun n => Erdos1002Salvo.distFn n c) atTop (𝓝 (g c))
  --
  -- The distribution of `(1 / log n) * ∑ (1/2 - {k α})` converges to a
  -- stable (Cauchy-type) law; the proof goes through the continued-fraction
  -- expansion of `α`, where the Gauss map makes the partial quotients behave
  -- like a heavy-tailed sequence.  None of this is in Mathlib, and the
  -- one-parameter problem is open upstream, so the candidate stops here.
