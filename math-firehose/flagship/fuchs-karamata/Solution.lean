import Solution.Fuchs.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem fuchs_karamata {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (p q w : Fin n → ℝ)
    (hp_mem : ∀ i : Fin n, p i ∈ s) (hq_mem : ∀ i : Fin n, q i ∈ s)
    (hp_anti : Antitone p) (hq_anti : Antitone q)
    (hpref : ∀ k : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i * q i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i * p i)
    (htot : ∑ i : Fin n, w i * q i = ∑ i : Fin n, w i * p i) :
    ∑ i : Fin n, w i * f (q i) ≤ ∑ i : Fin n, w i * f (p i) := by
  exact Fuchs.fuchs_karamata hf p q w hp_mem hq_mem hp_anti hq_anti hpref htot
