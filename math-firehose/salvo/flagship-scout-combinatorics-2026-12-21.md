# Combinatorics flagship scout

Read-only scout, 2026-12-21. Pins used for every check:

- Mathlib **v4.33.1**, rev `0df444a360eaa60ab8c11dca51a86af692955474`
  (from `math-firehose/lean/lake-manifest.json`).
- google-deepmind/formal-conjectures, rev `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
  (from `math-firehose/lean/lakefile.toml`).

**Evidence labels** used below:

- **[V]** verified against a fetched source or a local file at the pin;
- **[I]** inferred from the module/file tree at the pin (absence is *not* an exhaustive
  declaration-level check);
- **[M]** from memory, **UNVERIFIED** in this session.

## Ranked shortlist

| Rank | Theorem | Area | Est. Lean lines | Main risk |
|---|---|---|---|---|
| 1 | Ellenberg–Gijswijt cap-set bound | additive combinatorics / finite geometry | 900–1400 | medium–high |
| 2 | Brooks' theorem | graph colouring | 450–800 | low–medium |
| 3 | Matrix-tree theorem (Kirchhoff) | algebraic combinatorics | 400–700 | medium |
| 4 | Bollobás set-pairs inequality | extremal set theory | 220–400 | low |

Rationale for the order: cap set has the highest prestige and an exact finite statement, but
the largest formalisation; Brooks and matrix-tree are named textbook theorems with most of
the supporting Mathlib API already present; Bollobás is the cheapest solid win and can be
extended with EKR/skew-EKR corollaries to make a real portfolio.

---

## 1. Ellenberg–Gijswijt cap-set bound

| Field | Value |
|---|---|
| **Theorem** | Ellenberg–Gijswijt cap-set bound (2016). |
| **Source** | J. S. Ellenberg, D. Gijswijt, *On large subsets of F_q^n with no three-term arithmetic progression*, **arXiv:1605.09223** (2016); Ann. of Math. 185 (2017) 339–343. Abstract fetched **[V]**: the paper bounds AP-free subsets of `F_q^n` by `c^n` with `c < q`, and calls the `q = 3` case the cap problem. |
| **Exact statement sketch** | For `q = 3`: if `A ⊆ (ZMod 3)^n` has no non-trivial solution of `x + y + z = 0` (equivalently no three distinct elements in arithmetic progression), then `|A| ≤ 3 * M n`, where `M n` is the number of monomials in `n` variables with each exponent in `{0,1,2}` and total degree `≤ 2n/3`. Lean sketch:<br>`def M (n : ℕ) : ℕ :=`<br>`  ∑ d ∈ Finset.range (2*n/3 + 1),`<br>`    ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin 3 => ∑ i, (a i : ℕ) = d),`<br>`      Nat.multinomial Finset.univ (fun i => (a i : ℕ))`<br>`theorem cap_set_bound (n : ℕ) (A : Finset (Fin n → ZMod 3))`<br>`    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :`<br>`    A.card ≤ 3 * M n`<br>**The exact factor/degree form is [M]** — the abstract only confirms the `c^n`, `c < q` shape. The paper is 4 pages; the exact inequality must be copied from it before starting. |
| **Why tractable in Mathlib** | The proof is the polynomial method (Croot–Lev–Pach / slice rank), i.e. finite-dimensional linear algebra plus finite counting. Mathlib has `MvPolynomial (Fin n) (ZMod 3)` with `coeff`, `Finset` sums, `Nat.multinomial`, `Matrix.rank`, `LinearMap`, `Module.finrank`, and `ZMod p` is a field for `p = 3`. No deep external theorem is needed. The slice-rank argument can be phrased as a rank bound for the unfolding matrix of the trilinear form, avoiding a new tensor API. No cap-set module exists in the Mathlib tree at the pin **[I]** (checked `Mathlib/Combinatorics` and `Mathlib/Combinatorics/Additive`). |
| **Estimated Lean lines** | 900–1400: `M n` and its basic properties (~80), reduced monomial basis of functions on `(ZMod 3)^n` (~200), the rank/slice argument (~200), unfolding and diagonal rank (~150), final counting and statement (~100), optional asymptotic corollary (~100). |
| **Why portfolio-worthy** | This is the headline result of 2016 additive combinatorics (Annals), with an exact finite statement and a self-contained proof. A standalone `dp1x/cap-set-lean` would plausibly be the first full formalisation of the cap-set bound and would be a recognisable flagship. It naturally extends to general `q` and to the `2.756^n` corollary. |

**Risks.** The exact bound is from memory and must be checked against the 4-page paper. The
main cost is polynomial-coefficient bookkeeping; `MvPolynomial` proofs can be verbose. If
the tensor/slice-rank layer is built from scratch the estimate may exceed 1500 lines.
Mitigation: state the exact finite bound with `M n` abstract, formalise only `q = 3`, and
defer asymptotic optimisation.

---

## 2. Brooks' theorem

| Field | Value |
|---|---|
| **Theorem** | Brooks' theorem (1941): a connected graph of maximum degree `Δ ≥ 3` is `Δ`-colourable unless it is complete or an odd cycle. |
| **Source** | R. L. Brooks, *On colouring the nodes of a network*, Proc. Cambridge Philos. Soc. 37 (1941) 194–197. DOI `10.1017/S030500410002168X` **[M]** (classic textbook theorem; no arXiv version). |
| **Exact statement sketch** | Contrapositive form, which avoids the `ℕ∞` chromatic-number API:<br>`theorem brooks {V : Type*} [Fintype V] [DecidableEq V]`<br>`    (G : SimpleGraph V) [DecidableRel G.Adj]`<br>`    (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree)`<br>`    (hbad : ¬ G.Colorable G.maxDegree) :`<br>`    (∃ n, G ≃g completeGraph (Fin n)) ∨ (∃ n, Odd n ∧ G ≃g cycleGraph (Fin n))`<br>Equivalently `χ(G) ≤ Δ` unless `G` is complete or an odd cycle. **[M]** for the exact Lean encoding; the mathematical statement is standard. |
| **Why tractable in Mathlib** | Mathlib at the pin has `SimpleGraph.Colorable`, `chromaticNumber`, `Connected`, `degree`/`maxDegree`, walks/paths, subgraphs and `Finset` greedy-colouring infrastructure (`Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean` and siblings) **[V]** module names; no Brooks module exists in the Coloring directory listing **[V]**. The proof is the standard greedy order plus a Kempe-chain exchange; no external theorem. |
| **Estimated Lean lines** | 450–800: greedy-colouring order lemma (~100), reduction to 2-connected graphs / cut vertices (~200), existence of `v` with two non-adjacent neighbours and connected remainder (~100), greedy colouring of the ordered graph (~150), exceptions and final statement (~50). |
| **Why portfolio-worthy** | Brooks is a named theorem every graph theorist knows and a visible gap in Mathlib's colouring development. A clean standalone repo would be widely useful and is small enough to finish. |

**Risks.** Declaration-level absence is unverified: `Coloring/Vertex.lean` was not read, so
Brooks could in principle live inside it (low probability given the module organisation).
The proof is case-heavy around 2-connected components and Kempe chains; Mathlib's
connectivity API for cut vertices should be checked early. Stating the result with
`G.Colorable G.maxDegree` avoids `chromaticNumber : ℕ∞` friction.

---

## 3. Matrix-tree theorem (Kirchhoff)

| Field | Value |
|---|---|
| **Theorem** | Matrix-tree theorem: every cofactor of the graph Laplacian equals the number of spanning trees. |
| **Source** | G. Kirchhoff, *Über die Auflösung der Gleichungen, auf welche man bei der Untersuchung der linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. Chem. 72 (1847) 497–508 **[M]** (classic textbook theorem). |
| **Exact statement sketch** | `spanningTrees G` is the finset of edge subsets `S ⊆ G.edgeSet` such that the spanning subgraph with edge set `S` is a tree and spans all vertices. Then, for any vertex `v`:<br>`theorem matrix_tree {V : Type*} [Fintype V] [DecidableEq V]`<br>`    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :`<br>`    ((G.lapMatrix ℤ).submatrix (fun i : {x // x ≠ v} => i) (fun i => i)).det`<br>`      = ((spanningTrees G).card : ℤ)`<br>Equivalently, over `ℝ` with `↑(spanningTrees G).card`. **[M]** for the exact encoding; the theorem is standard. |
| **Why tractable in Mathlib** | Mathlib at the pin already has `SimpleGraph.lapMatrix`, `degMatrix`, `adjMatrix` and `IncMatrix`; I read `Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean` in full and it contains Laplacian basics, positive semidefiniteness and the kernel/component theorem, **but not** the matrix-tree theorem **[V]**. `Matrix.det`, `Matrix.submatrix`, `Subgraph`, `IsTree` and `Finset.powerset` are available. The clean proof is `L = B * Bᵀ`, delete one row, then Cauchy–Binet; each `(n-1)×(n-1)` incidence minor is `±1` exactly for spanning trees and `0` otherwise. |
| **Estimated Lean lines** | 400–700: spanning-tree finset and basic equivalences (~120), incidence matrix and `L = B * Bᵀ` (~100), Cauchy–Binet (~100–150 if it is not already in Mathlib), determinant of a tree minor (~150), zero for non-trees (~100). |
| **Why portfolio-worthy** | A fundamental identity linking graph theory, linear algebra and electrical networks, with many downstream uses. It would turn Mathlib's existing Laplacian development into a complete story and is a natural `matrix-tree-lean` repo. |

**Risks.** Cauchy–Binet availability at the pin is unverified; if absent, it must be proved
for rectangular matrices, which is the main extra cost. The spanning-tree API may need to
be built (`SimpleGraph/Tutte.lean` was not read and could already contain related
material) **[I]**. Sign conventions for the incidence matrix need care over `ℤ`.

---

## 4. Bollobás set-pairs inequality

| Field | Value |
|---|---|
| **Theorem** | Bollobás set-pairs inequality ("two families theorem", 1965). |
| **Source** | B. Bollobás, *On generalized graphs*, Acta Math. Acad. Sci. Hungar. 16 (1965) 447–452. DOI `10.1007/BF01904851` **[M]** (classic textbook lemma; no arXiv version). |
| **Exact statement sketch** | For finite sets `A i`, `B i` with `A i ∩ B j = ∅` exactly when `i = j`:<br>`theorem bollobas_set_pairs {ι U : Type*} [Fintype ι] [Fintype U]`<br>`    [DecidableEq U] [LinearOrder U]`<br>`    (A B : ι → Finset U) (h : ∀ i j, Disjoint (A i) (B j) ↔ i = j) :`<br>`    ∑ i, ((Nat.choose ((A i).card + (B i).card) (A i).card : ℚ))⁻¹ ≤ 1`<br>`[LinearOrder U]` is used only to order a permutation in the proof and can be obtained from `Fintype.equivFin`. **[M]** for the exact statement; the inequality is standard. |
| **Why tractable in Mathlib** | The Katona permutation proof is elementary: count permutations `σ` of `X = ⋃ i, A i ∪ B i` with every element of `A i` before every element of `B i`. Such permutations number `|X|! / C(|A i|+|B i|, |A i|)`; the events are pairwise disjoint (for `i ≠ j`, `A i ∩ B j` and `A j ∩ B i` are nonempty, and both order conditions contradict each other); sum and divide. Mathlib has `Equiv.Perm`, `Fintype.card_perm`, `Finset` cardinality, `Nat.choose` and `Rat` sums. `Mathlib/Combinatorics/SetFamily/Intersecting.lean` was read in full and contains no set-pairs inequality **[V]**. |
| **Estimated Lean lines** | 220–400: setup and `X` (~30), permutation-extension counting lemma (~120), disjointness of the events (~60), summation and conclusion (~50). |
| **Why portfolio-worthy** | A small master lemma with high leverage: it implies EKR, the skew EKR theorem, and many extremal set theory bounds. A repo can ship the inequality plus corollaries (EKR, skew EKR, Lovász's version) and still stay small. It is the ideal first flagship while the cap-set project is scoped. |

**Risks.** The statement is small and the proof is well understood, so the main risk is low.
Absence was checked only in the SetFamily module tree and `Intersecting.lean`; it could
live in a compression or order-theory file **[I]**. Prestige is lower than the other three;
the corollary bundle is what makes the repo portfolio-worthy.

---

## Verification log

**Checked [V] in this session**

- Local pins: `math-firehose/lean/lake-manifest.json` (Mathlib v4.33.1, formal-conjectures SHA).
- Mathlib module trees at the pin, via the GitHub contents API:
  `Mathlib/Combinatorics`, `.../Additive`, `.../Extremal`, `.../SetFamily`,
  `.../SimpleGraph`, `.../SimpleGraph/Coloring`.
- `Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean` (full raw file): Laplacian, PSD,
  kernel/components; **no matrix-tree theorem**.
- `Mathlib/Combinatorics/SetFamily/Intersecting.lean` (full raw file): basic intersecting
  families and the `L`-intersecting predicate; **no Bollobás set-pairs inequality and no EKR**.
- formal-conjectures file tree at the pin: 2287 blob paths, `truncated: false`. No path
  matches cap set, Brooks, matrix-tree or Bollobás set-pairs. The tree does contain
  `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/SpanningTree.lean` (infrastructure,
  not the matrix-tree theorem), `Wikipedia/VizingConjecture.lean` and
  `Paper/BollobasEldridgeCatlinConjecture.lean` (different theorems).
- arXiv:1605.09223 abstract: title, authors, and the `c^n`, `c < q` claim.

**NOT checked (honest gaps)**

- No declaration-level search of Mathlib was possible: there is no local Mathlib checkout
  in this workspace, and search engines were out of scope. Absence is therefore inferred
  from module trees and two full files.
- File contents of `SimpleGraph/Coloring/Vertex.lean`, `SimpleGraph/Tutte.lean`,
  `SetFamily/AhlswedeZhang.lean`, `Additive/SubsetSum.lean`, `Young/*` were not read.
- formal-conjectures was checked at path level only.

## Already present at the pin (excluded during the scan)

Found in the Mathlib tree at the pin and therefore rejected as candidates **[V]**:
Kruskal–Katona (`SetFamily/KruskalKatona.lean`), Erdős–Ginzburg–Ziv
(`Additive/ErdosGinzburgZiv.lean`), Cauchy–Davenport (`Additive/CauchyDavenport.lean`),
Combinatorial Nullstellensatz (`Combinatorics/Nullstellensatz.lean`), Sperner/LYM
(`SetFamily/LYM.lean`), Kleitman/Harris–Kleitman/Four Functions/Ahlswede–Zhang/Sauer–Shelah
(`SetFamily/*`), Hall's theorem (`SimpleGraph/Hall.lean`), matching and Hamiltonian-path
infrastructure (`SimpleGraph/Matching.lean`, `SimpleGraph/Hamiltonian.lean`), Katona's
circle method (`Combinatorics/KatonaCircle.lean`). EKR is very likely already covered by the
Katona-circle development **[I]** and was not proposed.
