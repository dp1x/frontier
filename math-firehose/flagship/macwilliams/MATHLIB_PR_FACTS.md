# Mathlib upstream facts — MacWilliams identities

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-26/27 via `gh api` / `curl.exe` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` (checked at `v4.36.0`, commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and at `master`): no entry for
  MacWilliams, Mac Williams, or weight enumerator.
- `mathlib4` recursive tree API at `master` (`8c9d7de22f76…`, 9,594 blob paths)
  and at `v4.36.0` (9,498 blob paths): both `truncated: false`; no MacWilliams
  path.
- `mathlib4` code search (`search/code`, `incomplete_results: false`):
  - `MacWilliams`: 0 hits.
  - `weight enumerator`: 0 hits.
- `mathlib4` open PRs (`search/issues`, `is:pr is:open`):
  - `MacWilliams`: 0 results.
  - `weight enumerator`: 0 results.
- `mathlib4` issues:
  - `MacWilliams`: 0 results.
  - `weight enumerator`: 0 results.
- No complete Lean 4 proof of the MacWilliams identities was found in
  `mathlib4` or an open `mathlib4` PR.

## Live 4-check absence gate (2026-12-26/27)

Tree API results for the six repositories are recorded in the Cartan–Dieudonné
facts file (`truncated: true` for all except `mathlib4`). Because five of six
trees were truncated, targeted `search/code` queries were run per repository:

- `TauCetiProject/TauCeti`: code search `MacWilliams` 17 hits, `weight enumerator`
  26 hits. **External duplicate disclosed:** `TauCeti/InformationTheory/Coding/MacWilliams/Basic.lean`
  (229 lines, 0 banned tokens) proves `natCard_mul_weightEnumerator_euclideanDual`
  (the MacWilliams identity for linear codes over a finite field), together with
  `ZeroWhole.lean` (60 lines), `Elementary.lean` (122 lines), `Normalized.lean`
  (129 lines), and `Krawtchouk/MacWilliams.lean` (70 lines), all 0 banned tokens.
  It is not in Mathlib and has no Mathlib PR; tree truncated at 53,034 paths.
- `LeanPool/lean-pool`: code search `MacWilliams` 12 hits, `weight enumerator`
  47 hits. `LeanPool/ShortBinaryCodes/DualMacWilliams.lean` (232 lines, 0 banned
  tokens) proves `macWilliams` in coefficient form for binary codes (`Space n`);
  a partial binary-only external formalization, not the general finite-field
  weight-enumerator identity. Tree truncated at 54,262 paths.
- `math-proof/lemma`: tree path hit `Def/Geometry/LatticePointEnumerator.lean`
  (109 lines, 0 banned tokens; unrelated lattice-point enumerator); code search
  `MacWilliams` 0 hits; `weight enumerator` 24 hits are statistical-mechanics
  files, not coding theory. Tree truncated at 38,732 paths.
- `lefttosolve2/open-math-agents`: code search `MacWilliams` 5 hits, all in
  `Erdos723` / `type-ii-code-72` files; `proofs/Erdos723…R1.H2.R1.H1.lean` and
  `reductions/Erdos723…R1.H1.R1.lean` contain a proved binary self-dual
  `macWilliams_self_dual` special case (0 banned tokens), not the general
  MacWilliams identity. Tree truncated at 58,052 paths (0 path hits).
- `facebookresearch/atlas-lean`: code search `MacWilliams` 0, `weight enumerator`
  0; tree truncated at 67,277 paths.

## Formal declaration

The locked statement is in `Challenge.lean` (the root helper definitions
`hammingWt`, `weightEnum`, `dualCode` are replicated in `Solution/MacWilliams/Basic.lean`):

```lean
theorem macwilliams_identity
    {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (x y : ℂ) :
    weightEnum (dualCode C) x y =
      (Nat.card C : ℂ)⁻¹ *
        weightEnum C (x + ((Fintype.card F : ℂ) - 1) * y) (x - y)
```

Note on the prompt skeleton: the `dualCode` structure-literal fields in the
prompt omitted explicit binder names for the implicit `add_mem'`/`smul_mem'`
variables (`u`, `v`, `a`). `Challenge.lean` and `Solution/MacWilliams/Basic.lean`
use explicit lambda binders (`fun {u v} hu hv => ...`, `fun a {v} hv => ...`);
the carrier condition and the theorem statement are unchanged.

Scope: every finite field `F` of cardinality `q = p^r` (all characteristics,
including `𝔽₂`), every length `n : ℕ` (including `n = 0`), every linear code
`C : Submodule F (Fin n → F)`, and the exact literal identity over `ℂ`.

## Proof method (summary)

1. `exists_fieldChar` constructs a primitive additive character `ψ : F →+* ℂ`
   from a primitive `p`-th root of unity `exp (2πi/p)` via
   `AddChar.traceChar F` over `ZMod (ringChar F)`.
2. `sum_char_coord` evaluates the single-coordinate transform:
   `∑ a, ψ (u * a) * (if a = 0 then x else y)` equals
   `x + (q - 1) * y` if `u = 0` and `x - y` otherwise.
3. `sum_over_submodule_char` proves the Fourier orthogonality sum over a
   submodule `C` using a translation inside `C` by a word whose character value
   is nontrivial (no representation theory).
4. `sum_over_all_vectors` computes the `n`-fold product over `Fin n → F` via
   `Fintype.prod_sum`.
5. `Main.lean` expands the dual enumerator, applies orthogonality, swaps the two
   finite sums, rewrites each inner sum as the transformed weight monomial, and
   divides by the nonzero complex cardinality `(Nat.card C : ℂ)`.

## External-overlap / attribution caveat

- TauCeti contains an independent public Lean 4 formalization of the
  MacWilliams identity for linear codes over finite fields
  (`TauCeti/InformationTheory/Coding/MacWilliams/Basic.lean`, 229 lines,
  0 banned tokens), disclosed as an external duplicate; it is not in Mathlib
  and no Mathlib PR is open for it.
- LeanPool contains a binary coefficient-form MacWilliams theorem
  (`LeanPool/ShortBinaryCodes/DualMacWilliams.lean`, 232 lines, 0 banned tokens),
  and `lefttosolve2/open-math-agents` contains a binary self-dual special case
  inside `Erdos723` files; both are disclosed.
- No proof text from these external repositories was copied; this project
  proves the locked general finite-field weight-enumerator statement.

## CI facts

- Certified at commit `aa884c0e64c8e0a37aebca25f239cc39939d3fe7` by run
  <https://github.com/dp1x/frontier/actions/runs/52031501649> (`lake build`
  successful, 18,260 jobs).
- `lake comparator --config comparator.json --paranoid` exit 0; all six kernels
  accepted: Lean paranoid, `lean4lean` (36,452 declarations), `nanoda`,
  `con-leche` (36,451 declarations, `--verified`), `con-ron` (36,451
  declarations, `--verified`), Lean default.
- Comparator export lists only permitted axioms `propext`, `Classical.choice`,
  `Quot.sound`; zero `sorry` or introduced axioms in the Solution.
- Build/comparator log has 19 warning lines (Mathlib module-system notices,
  intentional `Challenge.lean` sorry, style/linter/deprecation notices); zero
  proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
- The public TauCeti MacWilliams proof and binary LeanPool/lefttosolve2
  specialisations were disclosed as external overlaps; no proof text was
  copied and no Mathlib PR has been opened.
