import Mathlib

/-!
# An open contractible manifold with trivial Čech fundamental group at infinity

Source: https://mathoverflow.net/questions/515046
Credit: @sturdy4days

A cofinal system of open neighborhoods of infinity expresses the intended
end invariant. Its bonding homomorphisms use the given proper ray.
-/

open scoped NNReal

namespace OMA.S_mo_515046

/-- Nested open connected neighborhoods of infinity and a proper base ray. -/
structure EndSystem (V : Type) [TopologicalSpace V] where
  U : ℕ → Set V
  isOpen : ∀ i, IsOpen (U i)
  isConnected : ∀ i, IsConnected (U i)
  decreasing : ∀ i, U (i+1) ⊂ U i
  compactComplement : ∀ i, IsCompact (U i)ᶜ
  cofinal : ∀ K : Set V, IsCompact K → ∃ i, Disjoint K (U i)
  ray : C(ℝ≥0, V)
  proper : IsProperMap ray
  tail : ∀ i : ℕ, ∀ t : ℝ≥0, i ≤ t → ray t ∈ U i

variable {V : Type} [TopologicalSpace V] (S : EndSystem V)

/-- The basepoint of the i-th neighborhood. -/
def basePoint (i : ℕ) : S.U i := ⟨S.ray i, S.tail i i le_rfl⟩

/-- Inclusion of the next neighborhood in its predecessor. -/
def incl (i : ℕ) : C(S.U (i+1), S.U i) :=
  ⟨Set.inclusion (S.decreasing i).le, continuous_inclusion _⟩

/-- The piece of the ray from time i to i+1 inside the larger neighborhood. -/
def raySegment (i : ℕ) : Path (basePoint S i) (incl S i (basePoint S (i+1))) where
  toFun t := ⟨S.ray ((i : ℝ≥0) + ⟨t.1, t.2.1⟩), S.tail i _ (le_self_add)⟩
  continuous_toFun := by fun_prop
  source' := by
    apply Subtype.ext
    change S.ray ((i : ℝ≥0) + 0) = S.ray i
    rw [add_zero]
  target' := by
    apply Subtype.ext
    change S.ray ((i : ℝ≥0) + 1) = S.ray (↑(i+1) : ℝ≥0)
    rw [Nat.cast_add, Nat.cast_one]

/-- The inclusion-induced map, followed by transport back along the ray. -/
noncomputable def bonding (i : ℕ) :
    FundamentalGroup (S.U (i+1)) (basePoint S (i+1)) →* FundamentalGroup (S.U i) (basePoint S i) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (raySegment S i)).symm.toMonoidHom.comp
    (FundamentalGroup.map (incl S i) (basePoint S (i+1)))

/-- Triviality of the ordinary inverse limit means every compatible family is the identity. -/
def TrivialLimit : Prop :=
  ∀ g : (i : ℕ) → FundamentalGroup (S.U i) (basePoint S i),
    (∀ i, bonding S i (g (i+1)) = g i) → ∀ i, g i = 1

/-- Does a non-Euclidean open contractible manifold of dimension at least four
have a proper base ray with trivial Čech fundamental group at infinity? -/
theorem main :
    ∃ (n : ℕ) (_ : 4 ≤ n) (V : TopCat),
      T2Space V ∧ SecondCountableTopology V ∧ NoncompactSpace V ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) V) ∧ ContractibleSpace V ∧
      ¬ (Nonempty (V ≃ₜ EuclideanSpace ℝ (Fin n))) ∧
      ∃ S : EndSystem V, TrivialLimit S := by
  sorry

end OMA.S_mo_515046
