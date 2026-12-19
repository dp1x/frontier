import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture

-- Problem: Logarithmically Averaged Two-Point Chowla Theorem
-- Upstream: FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean (declaration ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point)
-- Strategy:
--   1. grind              -- fails: Filter.Tendsto of an infinite Liouville correlation sum is not a decidable fragment
--   2. aesop              -- fails: no rule can synthesize a limit of a number-theoretic average
--   3. omega              -- fails: the goal is not Presburger arithmetic
--   4. simp               -- fails: no simp lemma about sums of ArithmeticFunction.liouville
--   5. norm_num           -- fails: the goal is not a closed numeric proposition
--   6. simp_all           -- fails: same as simp; the context holds no limit facts
--   7. linarith           -- fails: the convergence is not linear arithmetic
--   8. nlinarith          -- fails: nonlinear arithmetic cannot produce the required cancellation
--   9. ring               -- fails: the goal is not a ring identity
--  10. positivity         -- fails: the goal is a limit, not an inequality
--  11. tauto              -- fails: the goal is not propositional
--  12. field_simp         -- fails: clearing denominators leaves the correlation sum untouched
--  13. grobner           -- fails: the goal is not polynomial algebra
--  14. linear_combination -- fails: no linear combination of pinned facts yields the limit
-- Stage 2 (manual, from definitions and nearby lemmas):
--   The pinned Mathlib only has elementary Liouville lemmas
--   (ArithmeticFunction.liouville_apply, ArithmeticFunction.liouville_apply_mul,
--   ArithmeticFunction.isMultiplicative_liouville, ArithmeticFunction.liouville_ne_zero);
--   a loogle search at the pin finds no average/two-point-correlation result for
--   ArithmeticFunction.liouville. The target is Tao, "The logarithmically averaged
--   Chowla and Elliott conjectures for two-point correlations" (Forum Math. Pi 4,
--   e8, 2016), a deep analytic theorem with no formalization at the pin
--   (formal-conjectures 9097e2f, Mathlib 0df444a). The only declaration at the pin
--   with this exact type is the upstream `sorry` itself, and using it would import
--   `sorryAx`, which the OMA audit rejects. No honest proof exists here.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI.

theorem OMA.solution : type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
  intro a ha
  -- Tao's logarithmically averaged two-point Chowla theorem (2016) is not
  -- formalized in Mathlib at the pin; no honest proof exists here.
  grind
