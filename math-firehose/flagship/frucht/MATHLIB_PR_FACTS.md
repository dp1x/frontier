# Mathlib upstream facts — Frucht's theorem

**Facts only. This is not PR text.** A human must write any Mathlib PR,
review, or Zulip prose and make any attribution or placement decision.

Collected 2026-12-25 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `docs/1000.yaml` at `v4.36.0`: `Q1424481: title: Frucht's theorem` only,
  with no `decl`, `decls`, or `url` field.
- `mathlib4` GitHub code search `Frucht`: 1 hit, `docs/1000.yaml` only.
- `mathlib4` search/issues `Frucht`: PR count 0; issue count 1, issue #6091
  (`My 100 theorems`, the target list).
- LTS proofs index (`lefttosolve2/open-math-agents` recursive tree at `main`,
  truncated at 62,892 paths, 60,285 under `proofs/`): 0 `Frucht` hits.
- `LeanPool/lean-pool` recursive tree (truncated at 58,577 paths): 0 hits.

## External Lean 4 proofs found during the live gate (disclosed)

- **TauCeti (genuine external duplicate).**
  `TauCetiProject/TauCeti` `TauCeti/Combinatorics/SimpleGraph/Frucht.lean`
  (2,196 lines, 0 `sorry`/`admit`/`axiom`/`native_decide`) proves both
  `exists_cubic_aut_mulEquiv` (every finite group is the automorphism group
  of a finite cubic graph) and `exists_aut_mulEquiv` (every finite group is
  the automorphism group of a finite simple graph). The latter is the same
  theorem as the locked statement (modulo symmetry of `MulEquiv`). It is
  **not** in Mathlib and no Mathlib PR exists for it; it is disclosed here
  as an external duplicate, not claimed as absent upstream work.
- **math-proof/lemma (11 Frucht paths).** Recursive tree query (truncated at
  64,417 paths) found 11 Frucht-related paths under
  `Def/Combinatorics/SimpleGraph/`, `Instance/Combinatorics/SimpleGraph/`,
  and `Lemma/Finset/SimpleGraph/`. The construction file
  `Def/Combinatorics/SimpleGraph/Frucht.lean` (49 lines, 0 banned tokens)
  contains the same `fruchtAdj` / `fruchtGraph` definition used here:
  `G ⊕ (G × Fin N)`, complete left copy, right-fibre cliques, and
  `(g, j) ~ inl x ↔ e (g⁻¹ * x) ≤ j`. Its header cites
  `facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Frucht.lean`
  and lists authors `Adam Kiezun, Muse Spark 1.3`.
- **atlas-lean.** Recursive tree query at `main` (truncated at 67,486
  paths) returned 0 Frucht hits; the Frucht path cited above is past the
  truncation, so absence in the retrieved tree is not evidence of absence in
  that repository.

## Formal declaration

The locked statement is in `Challenge.lean`:

```lean
theorem frucht_theorem.{u} (G : Type u) [Group G] [Finite G] :
    ∃ (V : Type u) (_ : Fintype V) (Γ : SimpleGraph V),
      Nonempty (G ≃* (Γ ≃g Γ))
```

Scope: this is the 1939 unrestricted finite simple-graph theorem, not the
1949 3-regular (cubic) strengthening.

## Proof method

1. For finite `G` with `N = Fintype.card G`, choose `e : G ≃ Fin N` and
   build `fruchtGraph N e` on `G ⊕ (G × Fin N)`: the left part is a complete
   graph, each right fibre `{g} × Fin N` is a clique, and left vertex `x` is
   adjacent to `(g, j)` iff `e (g⁻¹ * x) ≤ j`.
2. A right vertex `(g, j)` has degree `N + j.val` (initial-segment colour
   count `j.val + 1` plus `N - 1` clique neighbours). For `N ≥ 2`, each left
   vertex has degree at least `2 * N`. Hence graph automorphisms preserve the
   left/right partition and the fibre index `j`.
3. Inside a fibre, `j0 = 0` is adjacent to every other `j`; preserving the
   clique adjacency forces the same image `h` for all `j`. Cross adjacency
   to all `j` then implies
   `g⁻¹ * x = (H g)⁻¹ * τ x`. Evaluating at `g = 1` and at `g = x` yields
   `τ x = H 1 * x` and `H g = H 1 * g`, so every automorphism is the left
   translation by `H 1`.
4. Left translations are automorphisms (`fruchtShiftIso`), forming a monoid
   homomorphism `fruchtHom`. Injectivity (via evaluation on `.inl 1`) and
   surjectivity (step 3) give
   `fruchtMulEquiv : G ≃* (fruchtGraph N e ≃g fruchtGraph N e)`.
5. The case `N = 1` is handled separately: `G` is a subsingleton, `⊥` on `G`
   has subsingleton automorphism group, and the unique homomorphism is
   bijective. The two cases assemble `frucht_theorem`.

The construction and proof organization were adapted from `math-proof/lemma`
(derived from `facebookresearch/atlas-lean`); the `N = 1` case and
single-universe packaging are added in this project.

## CI facts

- Certified at commit `7ead17ba6b48534a8287cded557e78624e604531` by
  <https://github.com/dp1x/frontier/actions/runs/51789430008>.
- `lake build` succeeded (18,257 jobs).
- `lake comparator --config comparator.json --paranoid` exit 0; all six
  kernels accepted (Lean paranoid, `lean4lean` 5,415 declarations,
  `nanoda`, `con-leche` 5,414 declarations `--verified`, `con-ron`
  5,414 declarations `--verified`, Lean default).
- Comparator export lists only permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`.
- 9 build-log warnings: 8 module-system notices for umbrella `Mathlib`
  imports plus the intentional `Challenge.lean` sorry.
- Verification was CI-only; no local Lean build is evidence.
