import FormalConjectures.ErdosProblems.«1002»

open Real Set Filter Finset MeasureTheory Topology

/-!
# Erdős Problem 1002 -- Phase 9 salvo candidate (unverified)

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

Mathlib has no limit theorem for Birkhoff sums of `1/2 - {k α}` over the
irrational rotation, so this candidate stops at the exact missing statement.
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
