import Mathlib.Data.Finset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Relation

/-!
# The number of forbidden minors for wye-delta-wye reducibility

MathOverflow 143331 asks for an upper bound on the number of forbidden
minors. We state the exact-count question at the end of Yu's paper, whose
Theorem 4.1 gives the matching lower bound.

Graphs have finite vertex sets and multisets of unordered edges, so that
loops and parallel edges can occur during a reduction. The six reduction
moves follow Yu's definitions. Ordinary minors use edge deletion,
contraction and deletion of isolated vertices. The count is up to graph
isomorphism, including edge multiplicities.

https://mathoverflow.net/questions/143331/upper-bound-on-size-of-obstruction-set-for-wye-delta-wye-reducible-graphs
https://doi.org/10.37236/1033
https://doi.org/10.1002/jgt.70028

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_143331

structure Graph where
  vertices : Finset ℕ
  edges : Multiset (Sym2 ℕ)

def Graph.Valid (G : Graph) : Prop :=
  ∀ e ∈ G.edges, ∀ v ∈ e, v ∈ G.vertices

noncomputable def Graph.incident (G : Graph) (v : ℕ) : Multiset (Sym2 ℕ) := by
  classical
  exact G.edges.filter (fun e => v ∈ e)

noncomputable def Graph.deleteVertex (G : Graph) (v : ℕ) : Graph :=
  ⟨G.vertices.erase v, G.edges - G.incident v⟩

noncomputable def Graph.contractEdge (G : Graph) (u v : ℕ) : Graph :=
  ⟨G.vertices.erase v, (G.edges.erase s(u, v)).map (Sym2.map fun w => if w = v then u else w)⟩

def wyeEdges (w x y z : ℕ) : Multiset (Sym2 ℕ) :=
  {s(w, x), s(w, y), s(w, z)}

def triangleEdges (x y z : ℕ) : Multiset (Sym2 ℕ) :=
  {s(x, y), s(y, z), s(x, z)}

inductive ReductionStep : Graph → Graph → Prop
  | deleteLoop (G : Graph) (v : ℕ) (h : s(v, v) ∈ G.edges) :
      ReductionStep G { G with edges := G.edges.erase s(v, v) }
  | deleteParallel (G : Graph) (e : Sym2 ℕ) (h : 2 ≤ G.edges.count e) :
      ReductionStep G { G with edges := G.edges.erase e }
  | deleteLeaf (G : Graph) (v u : ℕ) (hvu : v ≠ u)
      (h : G.incident v = {s(v, u)}) :
      ReductionStep G (G.deleteVertex v)
  | suppressDegreeTwo (G : Graph) (v u w : ℕ) (hvu : v ≠ u) (hvw : v ≠ w)
      (h : G.incident v = {s(v, u), s(v, w)}) :
      ReductionStep G ⟨G.vertices.erase v, s(u, w) ::ₘ (G.deleteVertex v).edges⟩
  | wyeToDelta (G : Graph) (w x y z : ℕ) (distinct : [w, x, y, z].Nodup)
      (h : G.incident w = wyeEdges w x y z) :
      ReductionStep G ⟨G.vertices.erase w, (G.deleteVertex w).edges + triangleEdges x y z⟩
  | deltaToWye (G : Graph) (w x y z : ℕ) (distinct : [w, x, y, z].Nodup)
      (fresh : w ∉ G.vertices) (h : triangleEdges x y z ≤ G.edges) :
      ReductionStep G ⟨insert w G.vertices, (G.edges - triangleEdges x y z) + wyeEdges w x y z⟩

inductive MinorStep : Graph → Graph → Prop
  | deleteEdge (G : Graph) (e : Sym2 ℕ) (h : e ∈ G.edges) :
      MinorStep G { G with edges := G.edges.erase e }
  | deleteIsolated (G : Graph) (v : ℕ) (present : v ∈ G.vertices) (h : G.incident v = 0) :
      MinorStep G (G.deleteVertex v)
  | contractEdge (G : Graph) (u v : ℕ) (distinct : u ≠ v) (h : s(u, v) ∈ G.edges) :
      MinorStep G (G.contractEdge u v)

def IsReducible (G : Graph) : Prop :=
  ∃ H : Graph, Relation.ReflTransGen ReductionStep G H ∧ H.edges = 0

def Isomorphic (G H : Graph) : Prop :=
  ∃ e : ↥G.vertices ≃ ↥H.vertices, ∀ u v : ↥G.vertices,
    G.edges.count s(u.val, v.val) = H.edges.count s((e u).val, (e v).val)

def IsForbiddenMinor (G : Graph) : Prop :=
  G.Valid ∧ ¬ IsReducible G ∧
    ∀ H : Graph, Relation.ReflTransGen MinorStep G H → ¬ Isomorphic G H → IsReducible H

theorem main :
    ∃ representatives : Fin 68897913659 → Graph,
      (∀ i, IsForbiddenMinor (representatives i)) ∧
      Pairwise (fun i j => ¬ Isomorphic (representatives i) (representatives j)) ∧
      ∀ G : Graph, IsForbiddenMinor G → ∃ i, Isomorphic G (representatives i) := by
  sorry

end OMA.S_mo_143331
