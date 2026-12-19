# cex-phase10 shortlist

Mined from the Phase 10 unformalized pool by `R:\firehose\mine_cex.py`
(read-only over `R:\firehose\api-cache\known-all.json` and
`R:\firehose\dedup-known-all.json`; pool written to
`R:\firehose\cex-phase10-pool.json`).

- 270 targets have `upstream_state == "unformalized"`; 131 match at least one
  finite-search keyword, 139 carry no such signal.
- Category counts: `finite_computation` 55, `discrete_structure` 29,
  `bound` 20, `falsifiable` 12, `weak_signal` 15.
- Score = keyword weights for finite/falsifiable/decidable language, minus
  weights for continuous/asymptotic framing, plus a short-excerpt bonus and a
  bonus for concrete numerals. It is a ranking aid, not a probability.

## Top 10

| # | id | verdict | why |
|---|----|---------|-----|
| 1 | `OeisA247824.conjecture_2` | genuine | The conjecture `a(n) < n(n-1)` is already disproved by an explicit counterexample `n = 1322164` (`a(1322164) = 2636932401176`). A finite computation of `a(n)` verifies it; this is a counterexample certificate, not an asymptotic statement. |
| 2 | `CarmichaelTotient.carchimaelTotient_bound` | not searchable | Ford's bound says a counterexample must be `>= 10^(10^10)`. Finite in principle, but no finite search can reach it; the content is analytic number theory, not a search gap. |
| 3 | `oeis-a237695` | genuine | Erdős discrepancy: `a(n)` = maximum length of a ±1 sequence with discrepancy `n`, and the conjecture is that `a(n)` is finite for all `n`. Each `a(n)` is a finite combinatorial/SAT search, so small cases are decidable by enumeration. |
| 4 | `Erdos11.erdos_11.variants.finite_bound2` | genuine | "Every odd `1 < n < 2^50` is a squarefree number plus a power of 2" is a finite universal check over a bounded range (large, but finite and modular-covering-attackable). |
| 5 | `SnakeInBox.coil_small_dimensions` | genuine | A concrete table: maximum coil-in-the-box length for dimensions 0–8 is `0,0,4,6,8,14,26,48,96`. Formalising it needs finite case analysis / exhaustive certificates per dimension. |
| 6 | `SnakeInBox.snake_small_dimensions` | genuine | Same shape for the snake-in-the-box values `0,1,2,4,7,13,26,50,98`; finite exhaustive search per dimension. |
| 7 | `oeis-a401365` | genuine | Sun's conjecture `S_-4(n) < 0 for all n >= 1` fails (Gallego 2026); the failure is an explicit finite counterexample found by computing a partial sum, verifiable by direct computation. |
| 8 | `mo-259173` | borderline | Chevalley–Warning over finite rings: the object space is finite and small rings can be enumerated, but the excerpt is an open-ended question rather than one falsifiable numeric claim. |
| 9 | `oeis-a245595` | genuine | Conjecture "`prime(n)` never divides the large Schroeder number" fails first at `n = 20239789`; certifying it is a finite modular computation (heavy, but bounded and exact). |
| 10 | `oeis-a389614` | not a search target | The excerpt describes a planar-graph picture behind a sequence formula. The only visible claim is a formula identity over all `n`, with no finite counterexample search or bounded case check. |

Genuine: 1, 3, 4, 5, 6, 7, 9. Borderline: 8. Not finite-search: 2, 10.

## Explicitly not in this pool (do not treat as cex gaps)

- **A186705** – continuous geometry, not a finite-search claim; it is also not
  in the unformalized set of this audit.
- **Erdős #64** – finite ranges were already cleared (n ≤ 23 per the salvo
  brief; `triage.py` `KNOWN_BOUNDS` records general n ≤ 19 and
  cubic-bipartite n ≤ 58). Policy excludes `Erdos64.` from the Phase 10 pool
  (`math-firehose/queues/ranked-phase10.json`); do not re-search cleared ranges.
- **Erdős #742** – excluded prefix; all its variants are `already_solved_upstream`
  in this audit.
- **Erdős #19** – excluded prefix; `triage.py` overrides it to formalization-only
  (no counterexample search). Its only unformalized fragment in this audit,
  `Erdos19.erdos_19.variants.large_n`, is an asymptotic "for sufficiently
  large n" statement, not a finite search.
- **Hilbert #5** – also an excluded prefix, and an analytic/continuous target.
