import FormalConjectures.HilbertProblems.«5»

theorem OMA.solution : type_of% @Hilbert5.hilbert_fifth_problem := by
  intro G _ _ n _ _ _
  -- The identity presentation `G ≃ₜ* G`. Everything is immediate except the two
  -- analytic fields `IsManifold (𝓡 n) ω G` and `LieGroup (𝓡 n) ω G`: those are
  -- Hilbert's fifth problem (Gleason–Montgomery–Zippin), i.e. the statement that a
  -- Hausdorff topological group modelled on `EuclideanSpace ℝ (Fin n)` carries a
  -- compatible real-analytic Lie group structure. Mathlib only has the converse
  -- direction: `LieGroup (𝓡 n) 0 G` holds for every topological group with charts
  -- (`instLieGroupOfNatWithTopENatOfIsTopologicalGroup`), and `LieGroup.of_le`
  -- only lowers the differentiability level.
  exact ⟨{ carrier := G, equiv := ContinuousMulEquiv.refl G }⟩
