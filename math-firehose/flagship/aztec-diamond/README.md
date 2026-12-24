# Aztec diamond theorem (`Q4832965`) — in progress

**Status: IN PROGRESS** (`reject-sorry` smoke-tested; Lean proof not yet written).

The number of domino tilings of the order-`n` Aztec diamond is `2^(n(n+1)/2)`
(Elkies–Kuperberg–Larsen–Propp). Tilings are encoded as fixed-point-free adjacent
involutions; the `Challenge.lean` statement is audited.

- Domino-shuffling conventions **verified by brute-force Python for n ≤ 3**
  (`R:\firehose\aztec_check2.py`): bad/good `2×2` blocks both on `isWhite n`
  parity, slide disjointness, `|bad| − |good| = n`, fiber counts `2^|bad|`.
- Remaining: the Lean formalization itself (`Grid.lean`, `Shuffle.lean`) — see
  `PROOF_PLAN.md`.

Verify: `gh workflow run flagship-aztec-diamond.yml --ref feat/math-firehose -f expect=reject-sorry`
(currently); flip to `expect=accept` when `Solution/` is sorry-free.
