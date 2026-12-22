import Mathlib

/-!
# Frobenius classification of real division algebras

Shared setup.  The proof is split into

* `Solution.Frobenius.Quadratic`: every element of a finite-dimensional real
  division algebra satisfies a quadratic relation over `ℝ`;
* `Solution.Frobenius.Trace`: the `±1`-eigenspace decomposition for an element
  `j` with `j * j = -1`;
* `Solution.Frobenius.Geometry`: squares of purely imaginary elements are
  negative scalars and the `-1`-eigenspace has real dimension at most two;
* `Solution.Frobenius.Classification`: the three cases `ℝ`, `ℂ`, `ℍ`.
-/
