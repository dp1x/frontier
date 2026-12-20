import OMAReductions.R_wp_journal_of_algebra_R1

/-!
# wp-journal-of-algebra.R1.H1 - attempt (partial)

Target: `OMA.R_wp_journal_of_algebra_R1.H1`, the genus-0 case of the
Guralnick-Thompson theorem on composition factors of monodromy groups of genus
systems. A proof needs the classification of finite simple groups; the pinned
Mathlib does not contain it. See `notes.md` for the full analysis.

What this file proves is the part that does follow from the definitions: a
composition factor of a subgroup of `Equiv.Perm (Fin n)` has order at most
`n!`, hence so does every finite composition factor of the monodromy group of
a genus system. This does **not** prove `H1`: the axioms of `IsGenusSystem`
do not bound the degree `n`.

The two auxiliary lemmas are the same proof as the private helpers
`card_dvd_of_isCompositionFactor` and
`card_le_factorial_of_isCompositionFactor` of the imported reduction.
-/

namespace OMA.wp_jalgebra_h1

open OMA.S_wp_journal_of_algebra

/-- If `S` is a composition factor of a subgroup `H` of a group `G`, then
`Nat.card S` divides `Nat.card H`. -/
theorem card_dvd_of_isCompositionFactor {G : Type} [Group G] {H : Subgroup G}
    {S : Type} [Group S] (hcf : IsCompositionFactor S H) :
    Nat.card S ∣ Nat.card H := by
  rcases hcf with ⟨K, L, _, hKH, _, _, ⟨e⟩⟩
  have hS_eq : Nat.card S = Nat.card (K ⧸ L) :=
    (Nat.card_congr e.toEquiv).symm
  have hKL_dvd : Nat.card (K ⧸ L) ∣ Nat.card K :=
    ⟨Nat.card L, by rw [← L.index_eq_card, L.index_mul_card]⟩
  let eK : K ≃ K.subgroupOf H :=
    { toFun := fun y => ⟨⟨y.1, hKH y.2⟩, y.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hK_eq : Nat.card K = Nat.card (K.subgroupOf H) := Nat.card_congr eK
  have hKH_dvd : Nat.card (K.subgroupOf H) ∣ Nat.card H :=
    ⟨(K.subgroupOf H).index, by rw [mul_comm, (K.subgroupOf H).index_mul_card]⟩
  rw [hS_eq]
  exact dvd_trans hKL_dvd (hK_eq ▸ hKH_dvd)

/-- A composition factor of a subgroup of `Equiv.Perm (Fin n)` has order at
most `n!`. -/
theorem card_le_factorial_of_isCompositionFactor {n : ℕ}
    {H : Subgroup (Equiv.Perm (Fin n))} {S : Type} [Group S]
    (hcf : IsCompositionFactor S H) :
    Nat.card S ≤ n.factorial := by
  have hdvd_H : Nat.card S ∣ Nat.card H := card_dvd_of_isCompositionFactor hcf
  have hdvd_perm : Nat.card H ∣ Nat.card (Equiv.Perm (Fin n)) :=
    ⟨H.index, by rw [mul_comm, H.index_mul_card]⟩
  have hcard_perm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hdvd_fact : Nat.card S ∣ n.factorial := hcard_perm ▸ dvd_trans hdvd_H hdvd_perm
  exact Nat.le_of_dvd (Nat.factorial_pos n) hdvd_fact

/-- The part of `H1` that the pin supports: for a genus system of degree `n`
and any finite composition factor `S` of its monodromy group,
`Nat.card S <= n!`. The uniform bound in `n` is the missing theorem. -/
theorem card_le_factorial_of_genusSystem {g n r : ℕ}
    {x : Fin r → Equiv.Perm (Fin n)} (hgen : IsGenusSystem g n r x)
    {S : Type} [Group S] [Finite S]
    (hcf : IsCompositionFactor S (Subgroup.closure (Set.range x))) :
    Nat.card S ≤ n.factorial :=
  card_le_factorial_of_isCompositionFactor hcf

end OMA.wp_jalgebra_h1
