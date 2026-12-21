import Mathlib

/-!
# A functor mapping to both KO^n and KO^(-n)

Source: https://mathoverflow.net/questions/62654 (André Henriques)
Credit: @Eloitor

We state a homotopy-theoretic answer at the level of representing spaces.
The two Cayley spaces have the same fixed locus under inversion. Its points
are precisely the reflections in finite-dimensional graded Clifford modules.
The two inclusions are the zero-operator constructions in the question.
For any space X a classifying map X → modules a describes a finite-dimensional
graded module bundle. Postcompose it with each inclusion and homotopy
equivalence below, then take the homotopy class. These two operations commute
with pullback along every map Y → X. We use the usual classifying-space
convention for bundles (numerable bundles on general spaces).

For another cohomology theory take symplectic K-theory, KSp^j = KO^(j+4).
The same construction works since 4 and -4 agree modulo 8. The question
suggests TMF as a possible example without specifying a TMF cocycle model.

References for the operator models and signs:
Hohnhold, Stolz and Teichner, From minimal geodesics to super symmetric
field theories, §§3, 8.
Berwick-Evans, The families Clifford index and differential KO-theory,
arXiv:2303.09091, Remark 4.1 and §4.2 (his Cl_n is the source's Cliff(-n)).
-/

namespace OMA.S_mo_62654

open scoped lp

abbrev H := ℓ²(ℕ, ℝ)
abbrev Op := H →L[ℝ] H

/-- Graded real star representation, specified on the generators. -/
structure Action (n : ℤ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] where
  grade : V →L[ℝ] V
  gen : Fin n.natAbs → (V →L[ℝ] V)
  grade_star : star grade = grade
  grade_sq : grade * grade = 1
  odd : ∀ i, grade * gen i = -(gen i * grade)
  gen_star : ∀ i, star (gen i) = if 0 ≤ n then gen i else -(gen i)
  gen_sq : ∀ i, gen i * gen i = if 0 ≤ n then 1 else -1
  anticommute : ∀ i j, i ≠ j → gen i * gen j = -(gen j * gen i)

/-- A complete universe contains every finite graded module, including
arbitrarily many copies of each irreducible. -/
def Stable {n : ℤ} (a : Action n H) : Prop :=
  ∀ (k : ℕ) (b : Action n (EuclideanSpace ℝ (Fin k))),
    ∃ f : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] H,
      (∀ v, f (b.grade v) = a.grade (f v)) ∧
      ∀ i v, f (b.gen i v) = a.gen i (f v)

/-- The disjoint union of the graded Clifford Grassmannians, using the
operator norm topology on orthogonal projections. -/
def modules {n : ℤ} (a : Action n H) : Set Op :=
  {P | IsStarProjection P ∧ FiniteDimensional ℝ P.range ∧
    Commute P a.grade ∧ ∀ i, Commute P (a.gen i)}

/-- U = (D - 1)(D + 1)⁻¹ for an odd skew-adjoint D with compact resolvent,
extended by 1 off the closure of its domain. For a skew-adjoint cycle F
take D = F, which anticommutes with the odd generators. For a self-adjoint
cycle take D = grade * F, which commutes with them. Equivalently, replacing
each generator e by grade * e reverses its square and swaps the two models. -/
def cayley {n : ℤ} (a : Action n H) (skew : Bool) : Set Op :=
  {U | U ∈ unitary Op ∧ IsCompactOperator (U - 1 : Op) ∧
    a.grade * U = star U * a.grade ∧
    ∀ i, a.gen i * U = (if skew then star U else U) * a.gen i}

/-- The real Fredholm model for KO^0. -/
def fred : Set Op := {F | F.IsFredholm}

/-- Bott periodicity models KO^j by the (-j mod 8)-fold loop space. -/
abbrev KO (base : fred) (j : ℤ) :=
  GenLoop (Fin ((-j) % 8).toNat) fred base

/-- Sending a module to the operator zero on it and infinity elsewhere
gives U = 1 - 2P. This identifies the source with the entire fixed space
of inversion U ↦ U* in a model of the specified degree. -/
def Represents {m : ℤ} (a : Action m H) (skew : Bool) (base : fred) (j : ℤ) : Prop :=
  Nonempty (ContinuousMap.HomotopyEquiv (cayley a skew) (KO base j)) ∧
  ∃ inclusion : C(modules a, cayley a skew),
    Topology.IsEmbedding inclusion ∧
    (∀ P, (inclusion P).val = 1 - (2 : ℝ) • P.val) ∧
    Set.range inclusion = {U | star U.val = U.val}

/-- The two maps have the very same domain. The shift d = 0 gives KO,
and d = 4 gives KSp in both target degrees. -/
theorem main :
    ∃ base : fred, base.val = 1 ∧
      ∀ n d : ℤ, (d = 0 ∨ d = 4) →
        ∃ a : Action (n + d) H, Stable a ∧
          Represents a true base (n + d) ∧ Represents a false base (-n + d) := by
  sorry

end OMA.S_mo_62654
