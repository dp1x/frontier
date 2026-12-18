import FormalConjectures.HilbertProblems.«5»

/-
# Hilbert–Smith in dimension three (Pardon's theorem)

Target: `Hilbert5.hilbert_smith_conjecture.variants.dimension_three`: a locally compact
topological group `G` acting continuously and faithfully on a connected 3-manifold `X`
admits a Lie group structure.

This is Pardon's theorem (J. Amer. Math. Soc. 26 (2013), 879–899). It is not formalized in
Mathlib v4.33.1 nor in FormalConjecturesForMathlib: Loogle has no declaration mentioning
Gleason, Yamabe, Montgomery, Zippin, Newman or Pardon, and no theorem concluding
`LieGroup _ _ _` from `LocallyCompactSpace`.

The candidate proves what is available today: the action forces `G` to be Hausdorff
(the `t2Space` field of `LieGroupPresentation`), and the discrete case is closed by
`admitsLieGroupStructure_of_discreteTopology`. The non-discrete case is exactly the
Hilbert–Smith input and is left open below; the goal is simply not closed.
-/

theorem OMA.solution : type_of% @Hilbert5.hilbert_smith_conjecture.variants.dimension_three := by
  intro G _ _ X _ _ _ _ _ _ _ _ _
  -- The action embeds `G` into the (Hausdorff) space of self-maps of `X`, so `G` is Hausdorff.
  have hT2 : T2Space G :=
    T2Space.of_injective_continuous
      (f := fun g : G => (fun x : X => g • x))
      (fun g₁ g₂ h => FaithfulSMul.eq_of_smul_eq_smul (fun x => congrFun h x))
      (continuous_pi (fun x => continuous_id.fun_smul continuous_const))
  haveI : T2Space G := hT2
  by_cases hdisc : DiscreteTopology G
  · haveI : DiscreteTopology G := hdisc
    exact admitsLieGroupStructure_of_discreteTopology
  · -- Pardon's theorem: `G` is a Lie group.
    -- What a `LieGroupPresentation` needs is a chart `ChartedSpace (EuclideanSpace ℝ (Fin n)) G`
    -- plus a real-analytic Lie group structure. Gleason–Yamabe produces the chart from local
    -- compactness, and Newman's theorem rules out the p-adic integers acting faithfully; the
    -- target file itself carries both inputs as upstream statements
    -- (`hilbert_fifth_problem`, `hilbert_smith_padic_formulation`), neither of which is proved.
    show ∃ n, Nonempty (LieGroupPresentation G n)
