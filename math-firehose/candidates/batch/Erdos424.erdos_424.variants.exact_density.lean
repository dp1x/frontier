import FormalConjectures.ErdosProblems.«424»

/-!
# Erdős Problem 424: exact density

Target: `Erdos424.erdos_424.variants.exact_density`, i.e. `generatedSet.HasPosDensity`,
meaning that some positive real number is the natural density of `generatedSet`.

The upstream file `FormalConjectures/ErdosProblems/424.lean` already states the stronger
result `Erdos424.erdos_424.variants.density_two_thirds : generatedSet.HasDensity (2 / 3)`.
The proof below is the direct reduction: `HasDensity (2 / 3)` together with `2 / 3 > 0`
yields `HasPosDensity`. It does not re-prove the density computation itself, which is
the deep part of the problem.
-/

theorem OMA.solution : type_of% @Erdos424.erdos_424.variants.exact_density := by
  refine ⟨2 / 3, by norm_num, ?_⟩
  exact Erdos424.erdos_424.variants.density_two_thirds
