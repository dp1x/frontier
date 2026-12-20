# OEIS mining funnel (Phase 13)

Source: live `https://lefttosolve.com/api/problems` (source=OEIS), fetched
2026-12-20; details cached on `R:\firehose\api-cache` (not committed).

| stage | count |
|---|---|
| OEIS-sourced problems listed | 461 |
| `kind=open` and not solved | 353 |
| no solution and no existing reduction steps | 15 |
| rejected: `.answer` placeholder statements | 12 |
| genuine conjectures left | 3 |
| live Step-0 clean (0 conflicting PRs) | 2 |

The three genuine roots:

| id | statement | verdict |
|---|---|---|
| `OeisA71524.conjecture2` | `∃ N, ∀ n > N, generalDet m n ≠ 0` | live clean |
| `OeisA119563.conjecture` | `Set.Infinite {n | (a n).Prime}` | live clean |
| `OeisA110475.conjecture` | representation iff for `a m = 1` | premature: open reduction PR #6370 |

The 12 rejected placeholders define `conjecture.answer` (e.g.
`conjecture.answer = sInf {n | 4 < n ∧ (a n).Prime}`); per the brief they are
unreviewed answer placeholders, not statements to prove.

Conclusion: OEIS alone cannot supply 20 uncontested tractable targets; the
funnel is dominated by open research conjectures. No target was accepted
merely to fill the salvo.
