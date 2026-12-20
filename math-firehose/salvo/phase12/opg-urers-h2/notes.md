# opg-d-urers-conjecture.R1.H2.R1.H2

- Target: `OMA.R_opg_d_urers_conjecture_R1_H2_R1.H2`
- Source: `math-firehose/salvo/phase12/sources/opg-d-urers-conjecture.R1.H2.R1.lean`
  (vendored at `math-firehose/lean/oma/reductions/`)
- Status: **no proof produced**; the target is the open Dürer–Shephard core.
  `attempt.lean` records only the complete, unconditional facts about where the
  target sits in the reduction tree.

## Back-translation

The Lean statement, read literally:

> For every finite set `S` of points of `E3 = ℝ³` with `8 ≤ S.card`, if
> `(0 : E3)` lies in the topological interior of `convexHull ℝ S`, and no point
> `x ∈ S` lies in `convexHull ℝ (S \ {x})`, then `convexHull ℝ S` has a
> non-overlapping edge unfolding.

The two side conditions say exactly: the origin is an interior point of the
polytope and every point of `S` is a genuine vertex (convex irreducibility).
`convexHull ℝ S` is then a 3-dimensional convex polytope whose vertex set is
`S`, and `8 ≤ S.card` says it has at least 8 vertices.

`HasNonOverlappingEdgeUnfolding` is defined in
`OMA.S_opg_d_urers_conjecture` (upstream `statements/opg-d-urers-conjecture.lean`,
fetched to `R:\firehose\api-cache\upstream\statements\opg-d-urers-conjecture.lean`):

```lean
def HasNonOverlappingEdgeUnfolding (P : Set E3) : Prop :=
  ∃ (U : Set (Set E3)) (φ : Set E3 → E3 → E2),
    U ⊆ faces P 1 ∧
    (SimpleGraph.fromRel (fun F G : faces P 2 => (F : Set E3) ∩ G ∈ U)).IsTree ∧
    (∀ F ∈ faces P 2, ∀ x ∈ F, ∀ y ∈ F, dist (φ F x) (φ F y) = dist x y) ∧
    (∀ F ∈ faces P 2, ∀ G ∈ faces P 2, F ∩ G ∈ U → ∀ x ∈ F ∩ G, φ F x = φ G x) ∧
    (∀ F ∈ faces P 2, ∀ G ∈ faces P 2, F ≠ G →
      Disjoint (φ F '' intrinsicInterior ℝ F) (φ G '' intrinsicInterior ℝ G))
```

i.e. there is a set `U` of uncut edges forming a spanning tree of the dual
graph (facets adjacent when they share an edge), and a per-facet planar map `φ`
that is isometric on each facet, agrees on shared uncut edges, and whose images
of the relative interiors of distinct facets are pairwise disjoint. This is
exactly a (combinatorial) net of `P`.

## Where the target sits

Reduction chain (all upstream files are in
`R:\firehose\api-cache\upstream\reductions\`):

1. `opg-d-urers-conjecture` (statement file): every finite `S` with
   `interior (convexHull ℝ S)` nonempty has a non-overlapping edge unfolding.
   The upstream statement's `main` is `sorry` (open).
2. `opg-d-urers-conjecture.R1`: strips redundant points, proves `4 ≤ S.card`,
   splits into `H1` (`4–5` vertices) and `H2` (`6+` vertices). Its own
   docstring calls `H2` the *open Dürer–Shephard core*.
3. `opg-d-urers-conjecture.R1.H2.R1` (our source): proves translation
   invariance (`x ↦ x - c` for `c` an interior point), centering the polytope at
   `0`, and splits the `6+` core into `H1` (`6–7` vertices) and `H2`
   (`8+` vertices) — our target.
4. Our target `opg-d-urers-conjecture.R1.H2.R1.H2`: the `8+` vertex case.

Independent status evidence (all read-only):
- the pinned upstream statement has `sorry` at `main`;
- the OMA problem record has `"solved": false`, `"solution": null`
  (`R:\firehose\api-cache\live\problems\opg-d-urers-conjecture.R1.H2.R1.H2.json`);
- the queue entry has no proof or reduction PRs for this node or its ancestors;
- Wikipedia, *Net (polyhedron)* (retrieved 2026-12-20): Shephard's 1975
  question, also known as Dürer's conjecture, "remains unanswered".

## Why the target cannot be closed here

The non-overlap condition is the crux. Even for a convex polytope:

- a spanning tree of the dual graph exists (dual graphs of 3-polytopes are
  connected), so the tree component is not the obstruction;
- each facet is a convex polygon, so an isometry into `E2` exists per facet,
  and gluing along the tree determines the relative placement (up to the
  binary choice of side at each gluing);
- proving that *some* tree/side choices give pairwise disjoint interior images
  is precisely Dürer's conjecture for polytopes with at least 8 vertices, which
  is open. Known non-overlapping unfoldings (source/star unfoldings,
  Miller–Pak; affine unfoldings, Ghomi 2014) are not edge unfoldings.

No Mathlib theory of polyhedral nets or edge unfoldings exists: a premise
search over the local OMA/Mathlib cache finds `HasNonOverlappingEdgeUnfolding`
only in the Dürer statement/reduction sources themselves.

## Geometry lemmas a proof would need

1. For `P = convexHull ℝ S` with `S` finite and nonempty interior in `ℝ³`:
   `faces P 1` is the edge set, `faces P 2` is the facet set, both finite;
   every edge lies in exactly two facets.
2. The dual graph (facets adjacent when they share an edge) is connected, hence
   has a spanning tree.
3. For each facet, an isometry from its affine span to `E2`, compatible under
   gluing along a chosen dual spanning tree.
4. **The missing theorem:** some spanning tree and some side choices make the
   images of the facet relative interiors pairwise disjoint.

## Tactics tried

Local Lean is disabled on this host, so the deterministic sweep could not be
run and no tactic output exists. By inspection of the goal (an existential
over `U` and `φ` with geometric side conditions), the stage-1 tactics
(`grind`, `aesop`, `simp`, `omega`, `norm_num`, `linarith`, `nlinarith`, `ring`,
`positivity`, `tauto`, `grobner`, …) cannot produce the witness: there is no
finite arithmetic content and no library lemma to discharge the non-overlap
condition. The only Lean that exists in the target directory is the fully
proved reduction bookkeeping in `attempt.lean`.

## What `attempt.lean` contains

`H2_of_parent : OMA.R_opg_d_urers_conjecture_R1.H2 → H2` (the `8+` case is a
sub-case of the parent `6+` core) and, using `main` from the reduction file,
`H2_iff_parent (h1 : H1) : H2 ↔ OMA.R_opg_d_urers_conjecture_R1.H2` (given the
`6–7` vertex case, the `8+` case is *equivalent* to the parent core). No
`OMA.solution` theorem is claimed: it would need the missing geometric
construction, and a `sorry`-based placeholder would fail the axiom gate.

## Confidence

No proof exists to be found here: **very high confidence** that the target is
not provable from current mathematics (it is a special case of Dürer's
conjecture, open since 1525 and explicitly described as the open core by the
reduction author). The two theorems in `attempt.lean` are elementary and were
written in term mode to minimize elaboration risk without a compiler.

## Remaining goal

Construct, for an arbitrary convex 3-polytope with at least 8 vertices, a dual
spanning tree and a compatible non-overlapping planar unfolding, and formalize
it. Equivalently: prove Dürer's conjecture for `8+` vertices.

## References

- Open Problem Garden, *Dürer's conjecture*: https://www.openproblemgarden.org/op/d_urers_conjecture
- Wikipedia, *Net (polyhedron)*: https://en.wikipedia.org/wiki/Net_(polyhedron)
- E. D. Demaine, J. O'Rourke, *Geometric Folding Algorithms*, Chapter 22 (Edge Unfolding of Polyhedra), CUP 2007.
- M. Ghomi, *Dürer's Unfolding Problem for Convex Polyhedra*, Notices AMS 65(1), 2018.
- G. C. Shephard, *Convex polytopes with convex nets*, Math. Proc. Cambridge Philos. Soc. 78 (1975).
- E. Miller, I. Pak, *Metric combinatorics of convex polyhedra: cut loci and nonoverlapping unfoldings*, Discrete Comput. Geom. 39 (2008).
