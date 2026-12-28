import OMAStatements.S_oeis_a066812

/-!
# Reduction of oeis-a066812 into infinitude and asymptotic exponent

Separates the qualitative and quantitative halves of the OEIS A066812 conjecture
on integers k >= 1 with phi(k + 1) = phi(k - 1):
* H1: infinitely many such k exist;
* H2: given infinitude, the increasing enumeration a(n) satisfies a(n) / (n + 1)^c -> 1
  for some exponent c with 2 < c < 21 / 10.
-/

namespace OMA.R_oeis_a066812_R1

open OMA.S_oeis_a066812

/-- Infinitely many k >= 1 satisfy phi(k + 1) = phi(k - 1). -/
def H1 : Prop :=
  {k : ℕ | IsPhiEqualNeighbor k}.Infinite

/-- Given infinitude, the increasing enumeration satisfies a(n) ~ (n + 1)^c
for some constant 2 < c < 21 / 10. -/
def H2 : Prop :=
  {k : ℕ | IsPhiEqualNeighbor k}.Infinite →
    ∃ c : ℝ, (2 : ℝ) < c ∧ c < (21 : ℝ) / 10 ∧
      Filter.Tendsto
        (fun n : ℕ => (Nat.nth IsPhiEqualNeighbor n : ℝ) / ((n + 1 : ℝ) ^ c))
        Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066812.main := by
  intro h1 h2
  exact ⟨h1, h2 h1⟩

end OMA.R_oeis_a066812_R1
