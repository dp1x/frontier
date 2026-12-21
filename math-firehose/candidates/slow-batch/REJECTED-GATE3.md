# Gate-3 rejection: `Green14.W_3_19.R3.H2.R1` (2026-12-21, Phase 17)

**Gate 1 (fresh dedup): PASS** - `live_target_check("Green14.W_3_19.R3.H2", for_reduction=True)`
returns `clean` (0 conflicting open PRs, fewer than 3 existing reductions on the parent,
no proof of the parent on upstream main).

**Gate 3 (substantive reduction): FAIL.** The candidate splits the parent conclusion
`x ∉ {8, 11} ∨ y ∉ ...` by the first residue:

* `H1` = the five forbidden pairs with `x = 8`;
* `H2` = the two forbidden pairs with `x = 11`.

These are the same exclusion schema on two disjoint pieces of one finite pair list.
Neither hypothesis isolates a distinct mathematical sub-theorem, a published proof step,
or a different argument: the proof of either would be the same case analysis with a
different literal list. This is a conjunction partition (the residue-set analogue of an
interior/boundary split), not a decomposition of the difficulty.

**Decision:** not submitted; no dedicated CI round was spent on the 502 KB parent.
The file stays here as a preserved negative result. A future substantive split of
`Green14.W_3_19.R3.H2` would need hypotheses that each capture a different mechanism
(e.g. a counting/density bound versus a structural periodicity statement), with a
two-sentence mathematical justification per hypothesis.
