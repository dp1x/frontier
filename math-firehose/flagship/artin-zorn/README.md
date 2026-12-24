# Artin–Zorn theorem (`Q2558669`) — in progress

**Status: IN PROGRESS** (`reject-sorry` smoke-tested green, run
https://github.com/dp1x/frontier/actions/runs/51577717108; proof core not yet
complete). **Exact blocker:** the Moufang derivation (Kleinfeld skew-symmetry of
`f(w,x,y,z) = [wx,y,z] − x[w,y,z] − [x,y,z]w` via Teichmüller) and Artin's
word-length induction are not yet formalized — `Assoc.lean` associator calculus
(skew-symmetry, flexibility in char 2, Teichmüller) IS compiled and green.

Finite alternative division rings are fields. `Challenge.lean` states: a finite
`NonAssocRing` with `NoZeroDivisors`, `[x,x,y] = [x,y,y] = 0`, is associative and
commutative — in every characteristic including 2.

- `Solution/ArtinZorn/Assoc.lean`: associator calculus over ℤ (skew-symmetry,
  flexibility in char 2, Teichmüller). Moufang identities stubbed — see
  `PROOF_PLAN.md` for the exact remaining derivation.
- Next: Artin's 2-generator theorem, then Zorn's maximal-subfield argument via
  Mathlib's `littleWedderburn`.

Verify: `gh workflow run flagship-artin-zorn.yml --ref feat/math-firehose -f expect=reject-sorry`
(currently); flip to `expect=accept` when `Solution/` is sorry-free.
