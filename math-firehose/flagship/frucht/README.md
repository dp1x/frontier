# Frucht's theorem (`Q1424481`, 1939) — every finite group is a graph automorphism group

Flagship Lean project for Frucht's theorem: every finite group `G` is
isomorphic to the automorphism group of some finite simple graph in the same
universe.

```lean
theorem frucht_theorem.{u} (G : Type u) [Group G] [Finite G] :
    ∃ (V : Type u) (_ : Fintype V) (Γ : SimpleGraph V),
      Nonempty (G ≃* (Γ ≃g Γ))
```

**Scope.** This is the 1939 unrestricted simple-graph theorem. It is **not**
the 1949 strengthening to 3-regular (cubic) graphs.

## Proof architecture

All Solution modules are below 300 lines:

- `Solution/Frucht/Graph.lean` (283 lines): defines the graph on
  `G ⊕ (G × Fin N)` for an equivalence `e : G ≃ Fin N` (`N = Fintype.card G`).
  The left copy of `G` is a complete graph, each right fibre `{g} × Fin N` is
  a clique, and `(g, j)` is adjacent to the left vertex `x` iff
  `e (g⁻¹ * x) ≤ j`. Proves the degree formulas: each right vertex
  `(g, j)` has degree `N + j.val`, and every left vertex `x` has degree at
  least `2 * N` when `2 ≤ N`. Also proves graph-isomorphism invariance of
  degree.
- `Solution/Frucht/Aut.lean` (209 lines): defines the left-translation
  automorphism `fruchtShiftIso N e a` and the homomorphism
  `fruchtHom N e : G →* (fruchtGraph N e ≃g fruchtGraph N e)`. Using the
  degree separation, every graph automorphism `σ` preserves the left part,
  preserves the fibre index `j`, and acts uniformly on each right fibre.
  Cross-adjacency for all `j` gives `g⁻¹ * x = (H g)⁻¹ * τ x`; specialising
  at `g = 1` and `g = x` shows `τ x = H 1 * x` and `H g = H 1 * g`, so every
  automorphism is a left translation. Hence `fruchtHom` is bijective and gives
  `fruchtMulEquiv N e hN : G ≃* (fruchtGraph N e ≃g fruchtGraph N e)` for
  `2 ≤ N`.
- `Solution/Frucht/Main.lean` (39 lines): handles `N = 1` separately (then
  `G` is a subsingleton, the graph `⊥` on `G` has subsingleton automorphism
  group, and the unique map is a bijective monoid homomorphism) and `2 ≤ N`
  via `Fintype.equivFin G` and `fruchtMulEquiv`.
- `Solution.lean`: root wrapper matching the locked `Challenge.lean` name.

No lemma in `Solution/` uses `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `partial`, `implemented_by`, `extern`, or `decide := true`.

The `fruchtAdj` / `fruchtGraph` construction and proof organization were
adapted from the public `math-proof/lemma` formalization, whose module header
cites `facebookresearch/atlas-lean` (see `MATHLIB_PR_FACTS.md` for full
attribution and external-overlap disclosure). This repository's version adds
the `N = 1` trivial-group branch, works in one universe with `Fin N`, and
packages the result as `G ≃* (Γ ≃g Γ)`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/51789430008> certifies
commit `7ead17ba6b48534a8287cded557e78624e604531` on `feat/math-firehose`:

- `lake build` successful (18257 jobs);
- `lake comparator --config comparator.json --paranoid` exit 0;
- all six kernels accept: Lean paranoid, `lean4lean` (5,415 declarations),
  `nanoda`, `con-leche` (5,414 declarations, `--verified`), `con-ron`
  (5,414 declarations, `--verified`), and Lean default;
- exported constants contain only the permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`; no `sorry` or introduced axiom in the
  Solution;
- 9 warning lines: 8 module-system notices for umbrella `Mathlib` imports
  (two each across `Challenge.lean` and the three Solution modules) and the
  intentional `Challenge.lean` sorry; zero proof-logic warnings.

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-frucht.yml --ref feat/math-firehose -f expect=accept
```

## Step 0 live absence findings (2026-12-25)

- `mathlib4` `docs/1000.yaml` at `v4.36.0`: `Q1424481: title: Frucht's
  theorem` only, no `decl`, `decls`, or `url`.
- `mathlib4` code search `Frucht`: 1 hit (`docs/1000.yaml`); open PR search:
  0; issue search: 1, issue #6091 `My 100 theorems` (list only).
- LTS `lefttosolve2/open-math-agents` recursive tree query (truncated at
  62,892 paths; 60,285 under `proofs/`): 0 `Frucht` hits.
- `TauCetiProject/TauCeti` tree query (truncated at 61,791 paths): 1 path,
  `TauCeti/Combinatorics/SimpleGraph/Frucht.lean` (2,196 lines, 0
  `sorry`/`admit`/`axiom`/`native_decide`). It proves both
  `exists_cubic_aut_mulEquiv` (finite cubic graph) and
  `exists_aut_mulEquiv` (finite simple graph); this is a genuine external
  duplicate of Frucht's theorem, disclosed in `MATHLIB_PR_FACTS.md`.
- `LeanPool/lean-pool` tree query (truncated at 58,577 paths): 0 hits.
- `math-proof/lemma` tree query (truncated at 64,417 paths): 11 Frucht paths.
  Its `Def/Combinatorics/SimpleGraph/Frucht.lean` (49 lines, 0 banned
  tokens) defines the same `fruchtAdj`/`fruchtGraph` construction adapted
  here, and its header cites
  `facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Frucht.lean`
  with authors `Adam Kiezun, Muse Spark 1.3`. The `atlas-lean` tree query
  (truncated at 67,486 paths) had 0 Frucht hits because the cited path is
  past the truncation; the citation is taken from the `math-proof/lemma`
  header.
- No `mathlib4` PR exists for Frucht's theorem; this project certifies the
  exact locked statement with six kernels.

## References

- R. Frucht, *Herstellung von Graphen mit vorgegebener abstrakter Gruppe*,
  Compositio Mathematica 6 (1939), 239–250.
- R. Frucht, *Graphs of degree three with a given abstract group*, Canadian
  Journal of Mathematics 1 (1949), 365–378.
- Public proof references: `math-proof/lemma` and `TauCetiProject/TauCeti`
  (see `MATHLIB_PR_FACTS.md`).
