# MacWilliams identities (1963) — weight enumerators of dual codes

Flagship Lean project for the MacWilliams identities: for any linear code
`C : Submodule F (Fin n → F)` over any finite field `F` of size `q = p^r`
(all characteristics, including `𝔽₂`), and all `x y : ℂ`,

```lean
theorem macwilliams_identity
    {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (x y : ℂ) :
    weightEnum (dualCode C) x y =
      (Nat.card C : ℂ)⁻¹ *
        weightEnum C (x + ((Fintype.card F : ℂ) - 1) * y) (x - y)
```

where `hammingWt c` counts nonzero coordinates, `weightEnum C x y` is
`∑ c : C, x^(n - hammingWt c) * y^(hammingWt c)`, and `dualCode C` is the
Euclidean dual `{v | ∀ c ∈ C, ∑ i, v i * c i = 0}`.

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/MacWilliams/Basic.lean` (84 lines): locked definitions `hammingWt`,
  `weightEnum`, `dualCode`; `hammingWt_eq_card`; the coordinate-product identity
  `prod_ite_eq_pow : (∏ i, if c i = 0 then x else y) = x^(n - wt c) * y^(wt c)`;
  and `char_map_sum_univ`, turning an additive character of a finite sum into a
  product.
- `Solution/MacWilliams/CharSum.lean` (172 lines): `exists_fieldChar`
  constructs a primitive additive character `ψ : F →+* ℂ` from a primitive `p`-th
  root of unity via `AddChar.traceChar` over `ZMod (ringChar F)`;
  `sum_char_coord` evaluates the single-coordinate transform;
  `sum_over_submodule_char` proves orthogonality over any submodule `C`
  (translation inside `C` by a word with nontrivial character value);
  `sum_over_all_vectors` evaluates the product over `Fin n → F` using
  `Fintype.prod_sum`.
- `Solution/MacWilliams/Main.lean` (87 lines): expands the dual enumerator,
  uses submodule orthogonality, swaps the two finite sums, applies the
  coordinate transform to turn each inner sum into the transformed weight
  monomial, and divides by `(Nat.card C : ℂ) ≠ 0`.
- `Solution.lean` (10 lines): root-namespace wrapper matching `Challenge.lean`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52031501649> certifies commit
`aa884c0e64c8e0a37aebca25f239cc39939d3fe7` on `feat/math-firehose`:

- `lake build` successful (18,260 jobs);
- `lake comparator --config comparator.json --paranoid` exit 0;
- all six kernels accept: Lean paranoid, `lean4lean` (36,452 declarations),
  `nanoda`, `con-leche` (36,451 declarations, `--verified`), `con-ron`
  (36,451 declarations, `--verified`), and Lean default;
- exported constants contain only the permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`; no `sorry` or introduced axiom in the
  Solution;
- 19 warning lines in the build/comparator log: module-system notices for
  umbrella `Mathlib` imports, the intentional `Challenge.lean` sorry, style
  suggestions, unused-simp-argument notices, unused-variable notices, and
  deprecation notices for `if_pos`/`if_neg`; zero proof-logic warnings.

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-macwilliams.yml --ref feat/math-firehose -f expect=accept
```

## Step 0 live absence findings (2026-12-26/27)

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: no MacWilliams or
  weight-enumerator entry.
- `mathlib4` tree API at `master` (9,594 blob paths) and `v4.36.0` (9,498
  paths): `truncated: false`; no MacWilliams path; code search `MacWilliams` 0,
  `weight enumerator` 0; open PRs/issues 0.
- Live gate: `TauCetiProject/TauCeti` (tree truncated at 53,034 paths; code
  search MacWilliams 17, weight enumerator 26) contains an external Lean 4
  proof in `TauCeti/InformationTheory/Coding/MacWilliams/Basic.lean` (229 lines,
  0 banned tokens, `natCard_mul_weightEnumerator_euclideanDual`) plus
  `ZeroWhole.lean`, `Elementary.lean`, `Normalized.lean`, and
  `Krawtchouk/MacWilliams.lean`; disclosed as an external duplicate.
  `LeanPool/lean-pool` (54,262 paths, truncated) has a binary coefficient-form
  proof `LeanPool/ShortBinaryCodes/DualMacWilliams.lean` (232 lines, 0 banned
  tokens). `math-proof/lemma` (38,732, truncated), `facebookresearch/atlas-lean`
  (67,277, truncated), and `lefttosolve2/open-math-agents` (58,052, truncated;
  a binary self-dual special case in `Erdos723` files) were queried with
  targeted code search; no general proof besides the disclosed ones was
  identified.

## References

- F. J. MacWilliams, *A theorem on the distribution of weights in a systematic
  code*, Bell System Technical Journal 42 (1963), 79–94.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland (1977).
