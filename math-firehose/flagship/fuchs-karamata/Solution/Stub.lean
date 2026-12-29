import Mathlib

/-- **Fuchs's weighted Karamata inequality (1947):** for any convex function `f` on a set
    `s ⊆ ℝ`, any antitone vectors `p, q : Fin n → ℝ` with entries in `s`, and any
    *arbitrary real* weights `w : Fin n → ℝ` (positive, zero, or negative) such that all
    weighted prefix sums satisfy `∑_{i < k} wᵢ qᵢ ≤ ∑_{i < k} wᵢ pᵢ` with total equality
    `∑ wᵢ qᵢ = ∑ wᵢ pᵢ`, we have `∑ wᵢ f(qᵢ) ≤ ∑ wᵢ f(pᵢ)`. -/
theorem fuchs_karamata {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (p q w : Fin n → ℝ)
    (hp_mem : ∀ i : Fin n, p i ∈ s) (hq_mem : ∀ i : Fin n, q i ∈ s)
    (hp_anti : Antitone p) (hq_anti : Antitone q)
    (hpref : ∀ k : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i * q i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i * p i)
    (htot : ∑ i : Fin n, w i * q i = ∑ i : Fin n, w i * p i) :
    ∑ i : Fin n, w i * f (q i) ≤ ∑ i : Fin n, w i * f (p i) := by
  sorry
