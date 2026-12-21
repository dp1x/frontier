import Mathlib

/-!
# The cyclotomic polynomial is monic of degree phi(n)

Source: https://mathoverflow.net/questions/370589
Credit: @vince-gonzalez

The post asks for a clarification of the definition of the Euler system of cyclotomic units in
$\mathbb{Q}(\mu_m)$, and which norm relations it is required to satisfy.

Formalized here are the two facts about the polynomial that defines the field in question: the
$n$-th cyclotomic polynomial over the integers is monic, and its degree is Euler's totient of $n$.
Monicity is what makes the roots of unity algebraic integers, hence units in the ring the Euler
system is built from, and the degree gives the rank that the norm relations are stated over.

NOT captured: the Euler system itself, the norm compatibility relations, the units, and the
clarification of the definition the post is asking for.
-/

namespace OMA.S_mo_370589

theorem main : ∀ (n : ℕ), (Polynomial.cyclotomic n ℤ).Monic ∧
    (Polynomial.cyclotomic n ℤ).natDegree = Nat.totient n := by
  sorry

end OMA.S_mo_370589
