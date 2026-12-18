import FormalConjectures.ErdosProblems.«94»

/-!
# Erdős Problem 94, regular-ngon variant (Erdős–Fishburn conjecture)

Target: `Erdos94.erdos_94.variants.regular_ngon`: for all sufficiently large `n`, every
convex `n`-point set `P : Finset ℝ²` satisfies
`∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
 ∑ u ∈ distanceSet (regularNGon n), (distanceMultiplicity (regularNGon n) u : ℝ) ^ 2`.

This is an OPEN conjecture (Erdős–Fishburn, see Erdős 1997 [Er97c]); no proof is known.
The candidate below only reduces the `atTop` statement to the pointwise inequality for
each `n`, which is then left open. It contains no `sorry`; it does not close the goal.
-/

theorem OMA.solution : type_of% @Erdos94.erdos_94.variants.regular_ngon := by
  apply Filter.Eventually.of_forall
  intro n P hcard hconv
  -- Open goal: the Erdős–Fishburn conjecture for this `n`:
  --   ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
  --     ∑ u ∈ distanceSet (regularNGon n),
  --       (distanceMultiplicity (regularNGon n) u : ℝ) ^ 2
  -- No proof is known; this is exactly the open content of the target.
