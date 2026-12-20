# Notes - `LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1`

Decl: `OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1.H1`
Source: `math-firehose/salvo/phase12/sources/LovaszConjecture.lovasz_conjecture.variants.dense.R1.lean`
(vendored at `math-firehose/lean/oma/reductions/`), pin formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

## Back-translation

`H1` says: for every real `ε > 0` there is `n₀ : ℕ` such that for every finite
vertex type `V` (with decidable equality and a decidable adjacency relation) and
every simple graph `G` on `V`, if `n₀ ≤ |V|`, `G` is connected, `G` is
vertex-transitive and `ε * |V| ≤ G.minDegree`, then there are a vertex `v` and a
closed walk `c : G.Walk v v` that is a Hamiltonian cycle.

In graph-theory words: *every connected vertex-transitive graph on `n` vertices
with minimum degree at least `ε n` has a Hamiltonian cycle, for `n` large
enough*. This is exactly Theorem 2 of Christofides, Hladký and Máthé,
"Hamilton cycles in dense vertex-transitive graphs", J. Combin. Theory Ser. B
109 (2014), 34-72 (arXiv:1008.2193).

The parent `LovaszConjecture.lovasz_conjecture.variants.dense` is the
Hamiltonian-path corollary (`H2` here converts a Hamiltonian cycle into a
Hamiltonian path; `main` in the reduction file composes `H1` and `H2`). At the
pin the parent is tagged `@[category research solved, AMS 5]` but its proof is
`sorry`, and `H1` is the genuinely deep half.

## Definitions read at the pin

- `LovaszConjecture.IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v` (vertex-transitivity as transitivity of the
  automorphism group). This definition exists only in formal-conjectures, not
  in Mathlib.
- `LovaszConjecture.HasHamiltonianPath [DecidableEq V] (G) : Prop :=
  ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian`.
- Mathlib `SimpleGraph.Walk.IsHamiltonian (p : G.Walk a b) : Prop :=
  ∀ a, p.support.count a = 1` (`Mathlib.Combinatorics.SimpleGraph.Hamiltonian`).
- Mathlib `SimpleGraph.Walk.IsHamiltonianCycle (p : G.Walk a a) : Prop` is a
  structure extending `p.IsCycle` with `isHamiltonian_tail : p.tail.IsHamiltonian`.
- Mathlib `SimpleGraph.IsHamiltonian (G) : Prop :=
  Fintype.card α ≠ 1 → ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle`.

## Graph-theory lemmas found at the pin (Loogle evidence)

Queries run with `python math-firehose/premise_search.py ... --source loogle`:

- `SimpleGraph.IsVertexTransitive` -> nothing. Mathlib has no
  vertex-transitive-graph notion at the pin.
- `SimpleGraph.IsHamiltonian` -> only the basic API in
  `Mathlib.Combinatorics.SimpleGraph.Hamiltonian`: `IsHamiltonian.mono`,
  `isHamiltonian_top`, `isHamiltonian_cycleGraph`, `IsHamiltonian.connected`,
  `IsHamiltonian.exists_isHamiltonianCycle`, `IsBridge.not_isHamiltonian`,
  `isHamiltonian_iff_cycleGraph_isContained`, ... . There is **no**
  min-degree -> Hamiltonian theorem (no Dirac, no Ore, nothing).
- `SimpleGraph.minDegree` -> `minDegree_lt_card`, `minDegree_le_degree`,
  `minDegree_top`, `exists_minimal_degree_vertex`, `Iso.minDegree_eq`,
  `IsRegularOfDegree.minDegree_eq`, `Hom.minDegree_mono`, ...
- `SimpleGraph.Iso` -> includes `Iso.degree_eq`, `Iso.minDegree_eq`,
  `Iso.connected_iff`, `Iso.card_eq`, ...
- `Fintype.one_lt_card`, `SimpleGraph.Connected.nonempty` exist.
- `Dirac` -> nothing; `IsHamiltonian minDegree` -> nothing.

Conclusion: nothing at the pin connects vertex-transitivity, minimum degree and
Hamiltonicity. The target is a 2014 research theorem, not a library lemma.

## Tactics tried

Local Lean is disabled on this host, so no tactic could be executed. Stage 1
reasoning, one by one:

- `grind`, `aesop`: the goal quantifies over all finite types, all graphs, all
  reals `ε`, and concludes with an existential over walks; there is no
  Hamiltonian/vertex-transitive lemma in the pinned library for them to chain.
- `simp`, `simp_all`, `norm_num`, `omega`, `linarith`, `nlinarith`, `ring`,
  `positivity`, `field_simp`, `grobner`: arithmetic/simplification closers; the
  goal is not an arithmetic goal and contains no expression they can normalize.
- `tauto`: the goal is not propositional; it needs the graph structure.
- `decide`/kernel computation is impossible: `V` is an arbitrary finite type
  and `ε` an arbitrary real.

Expected outcome of any sweep: failure at the CHM step (there is nothing to
close with).

## What `attempt.lean` contains

Because `sorry`/`admit` are forbidden and no complete proof exists, the file
does not declare the exact target; it records the provable fragments:

1. `OMA.degree_eq_of_isVertexTransitive`: vertex-transitive graphs are
   regular, `G.degree u = G.degree v` for all `u v`, via
   `SimpleGraph.Iso.degree_eq (f : G ≃g G') (x : V) : G'.degree (f x) = G.degree x`
   (Loogle: `Mathlib.Combinatorics.SimpleGraph.Finite`).
2. `OMA.h1_vacuous`: for `1 ≤ ε` the statement holds with `n₀ = 0`, since
   `G.minDegree < Fintype.card V` for a connected (nonempty) graph.
3. `OMA.solution_of_isHamiltonian`: `H1` follows from the
   `SimpleGraph.IsHamiltonian` formulation of the same CHM theorem.

None of these fragments closes the target. `OMA.solution` itself is not
claimed: with no `sorry` allowed there is no way to state it without a
complete proof.

## Confidence and remaining goal

- That no automated tactic can close this at the pin: very high.
- That no short manual proof exists at the pin: very high. Dense
  vertex-transitive Hamiltonicity is CHM 2014 (a long paper using deep dense
  graph embedding machinery); a full formalization would be a multi-month
  project even with a working Lean toolchain.
- Remaining goal: exactly the CHM theorem for `0 < ε < 1`,
  `∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀, ...` (the `ε ≥ 1` regime is vacuous).

Recommendation: treat this target as `blocked-by-missing-evidence`
(unformalized heavy theory) / `inconclusive-after-budget` and do not burn
further CI rounds on it. The Step 0 gate (`assignment-gate.json`) being CLEAN
only means the target is not already solved or claimed elsewhere; it says
nothing about provability at the pin.
