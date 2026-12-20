# Phase 12 salvo (uncontested harvest)

Mandatory live Step 0 gate for every assignment: `triage.live_target_check`
(GitHub `search/issues` per target **and** every `R`/`H` ancestor, changed-file
inspection of each matched PR, `/api/problems/<id>`, parent reduction-PR state).
Gate output: `assignment-gate.json` (13/14 candidates clean; `Erdos207...R1.H2`
was contested mid-check and dropped).

The upstream open-PR count was ~59k while the old bulk cache held 1,000, so a
bulk-only dedup is never accepted in this phase.

## Assignments

| lane | target | output dir |
|---|---|---|
| proof | Green14.W_3_19.R3.H1 | `green-w319-r3-h1/` |
| proof | Green14.W_3_19.R3.H2 | `green-w319-r3-h2/` |
| proof | Green14.W_3_16.R3.H2 | `green-w316-r3-h2/` |
| proof | DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1.H1 | `dioph-H1/` |
| proof | DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1.H3 | `dioph-H3/` |
| proof | LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1 | `lovasz-dense-h1/` |
| proof | opg-d-urers-conjecture.R1.H2.R1.H2 | `opg-urers-h2/` |
| proof | wp-ryser-s-conjecture.R2.H2.R1.H2 | `wp-ryser-h2/` |
| proof | wp-journal-of-algebra.R1.H1 | `wp-jalgebra-h1/` |
| reduction | PartitionParity.subbarao.odd.R2.H1 | `reduce-partition-subbarao-h1/` |
| reduction | CarmichaelTotient.carchimaelTotient_bound.R1.H1 | `reduce-carmichael-h1/` |
| reduction | PerfectNumbers.odd_perfect_number.lower_bound.R2.H2 | `reduce-perfect-h2/` |
| reduction | Green14.W_3_20.R2.H2 | `reduce-green-w320-h2/` |

Every agent was told: no git push, no CI trigger, no PR search (the
orchestrator owns those), and to write only in its own directory.

## Analysis lanes (orchestrator)

* `oeis-a245595`: part (i) witness independently reproduced
  (`math-firehose/witnesses/phase12/oeis-a245595/`): 378309887 is the
  20,239,789th prime and the large Schröder number `S(20239789) ≡ 0` mod it.
  The platform statement is part (ii) (Bell numbers), untouched.
* `R_3(C_10)`: Rust cycle scanner
  (`math-firehose/witnesses/phase12/ramsey-c10/`) matches the Python counts
  exactly with 32-300x wall-clock speedups; the K_20 10-cycle scan drops from
  budget-exhausted (235 s) to ~1-2 s.
* `Erdos207.R1.H2` is false: Fano/PG(d,2) counterexample documented in
  `analysis/erdos207-h2-counterexample.md`.
