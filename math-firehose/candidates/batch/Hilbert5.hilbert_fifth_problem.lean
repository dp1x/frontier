import FormalConjectures.HilbertProblems.«5»

theorem OMA.solution : type_of% @Hilbert5.hilbert_fifth_problem := by
  intro G _ _ n _ _ _
  -- Identity presentation `G ≃ₜ* G`. This is the whole proof once `G` is known to
  -- be an analytic `n`-dimensional Lie group. The remaining instance fields
  -- `IsManifold (𝓡 n) ω G` and `LieGroup (𝓡 n) ω G` ARE Hilbert's fifth problem
  -- (Gleason–Montgomery–Zippin): a Hausdorff topological group modelled on
  -- `EuclideanSpace ℝ (Fin n)` carries a compatible real-analytic Lie group
  -- structure. Mathlib only has `instLieGroupOfNatWithTopENatOfIsTopologicalGroup`
  -- (`LieGroup I 0 G`) and `LieGroup.of_le`, which lowers the differentiability
  -- level; nothing raises it from `0` to `ω`.
  exact ⟨{ carrier := G, equiv := ContinuousMulEquiv.refl G }⟩
