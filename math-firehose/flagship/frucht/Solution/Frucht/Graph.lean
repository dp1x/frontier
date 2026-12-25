import Mathlib

open scoped BigOperators

universe u

namespace Frucht

noncomputable instance neighborSetFintype {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Fintype (G.neighborSet v) :=
  Fintype.ofFinite _

/-- Adjacency of the 1939 Frucht graph on `G ⊕ (G × Fin N)`: the left copy of `G`
    is a complete graph; each right fibre `{g} × Fin N` is a clique; and `(g, j)`
    is adjacent to the left vertex `x` iff `e (g⁻¹ * x) ≤ j`. -/
def fruchtAdj (N : ℕ) {G : Type u} [Group G] [DecidableEq G] (e : G ≃ Fin N) :
    (G ⊕ (G × Fin N)) → (G ⊕ (G × Fin N)) → Prop
  | .inl x, .inl y => x ≠ y
  | .inl x, .inr (g, j) => e (g⁻¹ * x) ≤ j
  | .inr (g, j), .inl x => e (g⁻¹ * x) ≤ j
  | .inr (g, i), .inr (h, j) => g = h ∧ i ≠ j

noncomputable def fruchtGraph (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) : SimpleGraph (G ⊕ (G × Fin N)) where
  Adj := fruchtAdj N e
  symm := Std.Symm.mk (fun a b h => by
    cases a with
    | inl x =>
      cases b with
      | inl y => exact Ne.symm h
      | inr p => obtain ⟨g, j⟩ := p; exact h
    | inr p =>
      obtain ⟨g, i⟩ := p
      cases b with
      | inl y => exact h
      | inr q => obtain ⟨h2, j⟩ := q; exact ⟨Eq.symm h.1, Ne.symm h.2⟩)
  loopless := Std.Irrefl.mk (fun a h => by
    cases a with
    | inl x => exact absurd rfl h
    | inr p => obtain ⟨g, j⟩ := p; exact absurd rfl h.2)

lemma fruchtGraph_adj_inl_inl (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (x y : G) :
    (fruchtGraph N e).Adj (.inl x) (.inl y) ↔ x ≠ y := Iff.rfl

lemma fruchtGraph_adj_inl_inr (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (x g : G) (j : Fin N) :
    (fruchtGraph N e).Adj (.inl x) (.inr (g, j)) ↔ e (g⁻¹ * x) ≤ j := Iff.rfl

lemma fruchtGraph_adj_inr_inl (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (g x : G) (j : Fin N) :
    (fruchtGraph N e).Adj (.inr (g, j)) (.inl x) ↔ e (g⁻¹ * x) ≤ j := Iff.rfl

lemma fruchtGraph_adj_inr_inr (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (g h : G) (i j : Fin N) :
    (fruchtGraph N e).Adj (.inr (g, i)) (.inr (h, j)) ↔ g = h ∧ i ≠ j := Iff.rfl

lemma fruchtIso_degree_eq {W : Type*} [Fintype W] (Γ : SimpleGraph W)
    [DecidableRel Γ.Adj] (ι : Γ ≃g Γ) (v : W) :
    Γ.degree (ι v) = Γ.degree v :=
  SimpleGraph.Iso.degree_eq ι v

lemma card_filter_colour_le (N : ℕ) {G : Type u} [Group G] [Fintype G]
    (e : G ≃ Fin N) (g : G) (j : Fin N) :
    (Finset.univ.filter (fun x => e (g⁻¹ * x) ≤ j)).card = (j.val + 1) := by
  have h := Finset.card_bij'
    (s := Finset.univ.filter (fun x => e (g⁻¹ * x) ≤ j))
    (t := Finset.Iic j)
    (fun x _ => e (g⁻¹ * x)) (fun k _ => g * e.symm k)
    (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_Iic]
      exact hx)
    (by
      intro k hk
      simp only [Finset.mem_Iic] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgk : g⁻¹ * (g * e.symm k) = e.symm k :=
        inv_mul_cancel_left g (e.symm k)
      rw [hgk, Equiv.apply_symm_apply]
      exact hk)
    (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      show g * e.symm (e (g⁻¹ * x)) = x
      rw [Equiv.symm_apply_apply, mul_inv_cancel_left])
    (by
      intro k hk
      simp only [Finset.mem_Iic] at hk
      show e (g⁻¹ * (g * e.symm k)) = k
      have hgk : g⁻¹ * (g * e.symm k) = e.symm k :=
        inv_mul_cancel_left g (e.symm k)
      rw [hgk, Equiv.apply_symm_apply])
  rw [h, Fin.card_Iic]

lemma fruchtGraph_degree_inr_aux (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (g : G) (j : Fin N) :
    (fruchtGraph N e).neighborFinset (.inr (g, j)) =
      (Finset.univ.filter (fun x => e (g⁻¹ * x) ≤ j)).image Sum.inl ∪
      (Finset.univ.erase j).image (fun i => (Sum.inr (g, i) : G ⊕ (G × Fin N))) := by
  classical
  apply Finset.ext
  intro w
  cases w with
  | inl x =>
    rw [SimpleGraph.mem_neighborFinset]
    show (fruchtGraph N e).Adj (.inr (g, j)) (.inl x) ↔ _
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · intro hwx
      exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx⟩, rfl⟩
    · intro hwx
      cases hwx with
      | inl hleft =>
        obtain ⟨y, hy, hyeq⟩ := hleft
        have hyf : e (g⁻¹ * y) ≤ j := (Finset.mem_filter.mp hy).2
        have hye : y = x := Sum.inl_injective hyeq
        rw [hye] at hyf
        exact hyf
      | inr hright =>
        obtain ⟨_, _, heq⟩ := hright
        exact absurd heq (by simp)
  | inr p =>
    obtain ⟨h2, i⟩ := p
    rw [SimpleGraph.mem_neighborFinset]
    show (fruchtGraph N e).Adj (.inr (g, j)) (.inr (h2, i)) ↔ _
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · intro hwx
      have hgh1 : g = h2 := hwx.1
      have hgh2 : j ≠ i := hwx.2
      exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨Ne.symm hgh2, Finset.mem_univ i⟩,
        by rw [hgh1]⟩
    · intro hwx
      cases hwx with
      | inl hleft =>
        obtain ⟨_, _, heq⟩ := hleft
        exact absurd heq (by simp)
      | inr hright =>
        obtain ⟨i', hi', heq⟩ := hright
        have hmem : i' ≠ j := (Finset.mem_erase.mp hi').1
        have heq2 : (g, i') = (h2, i) := Sum.inr_injective heq
        have hprod : g = h2 ∧ i' = i := Prod.mk.inj heq2
        change g = h2 ∧ j ≠ i
        exact ⟨hprod.1, by rw [← hprod.2]; exact Ne.symm hmem⟩

lemma fruchtGraph_degree_inr (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (g : G) (j : Fin N) :
    (fruchtGraph N e).degree (.inr (g, j)) = N + j.val := by
  classical
  have hcard : (fruchtGraph N e).degree (.inr (g, j)) =
      ((fruchtGraph N e).neighborFinset (.inr (g, j))).card :=
    (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
  rw [hcard, fruchtGraph_degree_inr_aux]
  have hdisj : Disjoint
      ((Finset.univ.filter (fun x => e (g⁻¹ * x) ≤ j)).image (Sum.inl : G → G ⊕ (G × Fin N)))
      ((Finset.univ.erase j).image (fun i => (Sum.inr (g, i) : G ⊕ (G × Fin N)))) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ha1
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha2
    rw [← hx] at hi
    exact absurd hi (by simp)
  rw [Finset.card_union_of_disjoint hdisj]
  have hP : ((Finset.univ.filter (fun x => e (g⁻¹ * x) ≤ j)).image
      (Sum.inl : G → G ⊕ (G × Fin N))).card = j.val + 1 := by
    rw [Finset.card_image_of_injective (s := Finset.univ.filter (fun x => e (g⁻¹ * x) ≤ j))
      (f := (Sum.inl : G → G ⊕ (G × Fin N))) Sum.inl_injective, card_filter_colour_le]
  have hQ : ((Finset.univ.erase j).image
      (fun i => (Sum.inr (g, i) : G ⊕ (G × Fin N)))).card = N - 1 := by
    have hinj : Function.Injective (fun i => (Sum.inr (g, i) : G ⊕ (G × Fin N))) := by
      intro a b hab
      have h2 : (g, a) = (g, b) := Sum.inr_injective hab
      exact (Prod.mk.inj h2).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [hP, hQ]
  have hj : j.val < N := Fin.is_lt j
  omega

lemma fruchtGraph_degree_inl_ge (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (x : G) :
    2 * N ≤ (fruchtGraph N e).degree (.inl x) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hcardG : Fintype.card G = N := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hz_lt : 0 < N := by omega
  have ht_lt : N - 1 < N := by omega
  let z : Fin N := ⟨0, hz_lt⟩
  let t : Fin N := ⟨N - 1, ht_lt⟩
  have hzt : z ≠ t := by
    apply Fin.ne_of_val_ne
    change (0 : ℕ) ≠ N - 1
    omega
  have ht_val : t.val = N - 1 := rfl
  let A : Finset (G ⊕ (G × Fin N)) :=
    (Finset.univ.erase x).image (Sum.inl : G → G ⊕ (G × Fin N))
  let B : Finset (G ⊕ (G × Fin N)) :=
    (Finset.univ.image (fun h : G => (Sum.inr (h, t) : G ⊕ (G × Fin N))))
  let c : G ⊕ (G × Fin N) := Sum.inr (x * (e.symm z)⁻¹, z)
  have hA_sub : A ⊆ (fruchtGraph N e).neighborFinset (.inl x) := by
    intro a ha
    obtain ⟨y, hy, hay⟩ := Finset.mem_image.mp ha
    have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
    rw [SimpleGraph.mem_neighborFinset]
    show (fruchtGraph N e).Adj (.inl x) a
    rw [← hay]
    show (fruchtGraph N e).Adj (.inl x) (.inl y)
    exact Ne.symm hyne
  have hB_sub : B ⊆ (fruchtGraph N e).neighborFinset (.inl x) := by
    intro b hb
    obtain ⟨h, _, hbh⟩ := Finset.mem_image.mp hb
    rw [SimpleGraph.mem_neighborFinset]
    show (fruchtGraph N e).Adj (.inl x) b
    rw [← hbh]
    show (fruchtGraph N e).Adj (.inl x) (.inr (h, t))
    change e (h⁻¹ * x) ≤ t
    rw [Fin.le_iff_val_le_val, ht_val]
    have hlt : (e (h⁻¹ * x)).val < N := Fin.is_lt _
    omega
  have hc_mem : c ∈ (fruchtGraph N e).neighborFinset (.inl x) := by
    rw [SimpleGraph.mem_neighborFinset]
    show (fruchtGraph N e).Adj (.inl x) c
    change e ((x * (e.symm z)⁻¹)⁻¹ * x) ≤ z
    have heq : (x * (e.symm z)⁻¹)⁻¹ * x = e.symm z := by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [heq, Equiv.apply_symm_apply]
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨y, _, hay⟩ := Finset.mem_image.mp ha1
    obtain ⟨h, _, hbh⟩ := Finset.mem_image.mp ha2
    rw [← hay] at hbh
    exact absurd hbh (by simp)
  have hc_not : c ∉ A ∪ B := by
    rw [Finset.mem_union]
    push Not
    constructor
    · intro hcA
      obtain ⟨y, _, hay⟩ := Finset.mem_image.mp hcA
      exact absurd hay (by simp)
    · intro hcB
      obtain ⟨h, _, hbh⟩ := Finset.mem_image.mp hcB
      have heq : (h, t) = (x * (e.symm z)⁻¹, z) := Sum.inr_injective hbh
      have hprod : h = x * (e.symm z)⁻¹ ∧ t = z := Prod.mk.inj heq
      exact hzt hprod.2.symm
  have hsub : insert c (A ∪ B) ⊆ (fruchtGraph N e).neighborFinset (.inl x) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_union] at ha
    cases ha with
    | inl heq => rw [heq]; exact hc_mem
    | inr hun =>
      cases hun with
      | inl haA => exact hA_sub haA
      | inr haB => exact hB_sub haB
  have hcard_le := Finset.card_le_card hsub
  have hdeg : ((fruchtGraph N e).neighborFinset (.inl x)).card =
      (fruchtGraph N e).degree (.inl x) :=
    SimpleGraph.card_neighborFinset_eq_degree _ _
  rw [← hdeg]
  have hcardA : A.card = N - 1 := by
    change ((Finset.univ.erase x).image _).card = _
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcardG]
  have hcardB : B.card = N := by
    change (Finset.univ.image _).card = _
    have hinj : Function.Injective (fun h : G => (Sum.inr (h, t) : G ⊕ (G × Fin N))) := by
      intro a b hab
      have h2 : (a, t) = (b, t) := Sum.inr_injective hab
      exact (Prod.mk.inj h2).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcardG]
  have hcardU : (A ∪ B).card = (N - 1) + N := by
    rw [Finset.card_union_of_disjoint hAB_disj, hcardA, hcardB]
  have hcardI : (insert c (A ∪ B)).card = (N - 1) + N + 1 := by
    rw [Finset.card_insert_of_notMem hc_not, hcardU]
  have h2N : (N - 1) + N + 1 = 2 * N := by omega
  rw [hcardI, h2N] at hcard_le
  rw [hdeg] at hcard_le
  exact hcard_le

end Frucht
