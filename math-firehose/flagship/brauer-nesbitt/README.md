# Brauer–Nesbitt theorem (`Q4958227`) — in progress

**Status: IN PROGRESS** (`reject-sorry` smoke-tested; proof core not yet complete).

If two finite-dimensional modules over a finite-dimensional `k`-algebra have the
same characteristic polynomials for every algebra element, they have the same
composition factors with multiplicities — over any field, any characteristic.

- `Challenge.lean`: audited statement via Mathlib's `CompositionSeries` and
  `Algebra.lsmul`; `bnFactor` = successive quotient.
- Proof route (see `PROOF_PLAN.md`): charpoly multiplicativity along a series;
  characteristic-free idempotent lifting mod the nilpotent Jacobson radical;
  Artin–Wedderburn blocks; block multiplicities from `rootMultiplicity 1`.

Verify: `gh workflow run flagship-brauer-nesbitt.yml --ref feat/math-firehose -f expect=reject-sorry`
(currently); flip to `expect=accept` when `Solution/` is sorry-free.
