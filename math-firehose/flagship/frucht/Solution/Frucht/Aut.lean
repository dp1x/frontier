import Mathlib
import Solution.Frucht.Graph

open scoped BigOperators

universe u

namespace Frucht

def fruchtShift (N : ℕ) {G : Type u} [Group G] (a : G) :
    Equiv.Perm (G ⊕ (G × Fin N)) :=
  Equiv.sumCongr (Equiv.mulLeft a)
    (Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl (Fin N)))

lemma fruchtShift_inl (N : ℕ) {G : Type u} [Group G] (a x : G) :
    fruchtShift N a (.inl x : G ⊕ (G × Fin N)) = .inl (a * x) := rfl

lemma fruchtShift_inr (N : ℕ) {G : Type u} [Group G] (a g : G) (j : Fin N) :
    fruchtShift N a (.inr (g, j) : G ⊕ (G × Fin N)) = .inr (a * g, j) := rfl

lemma fruchtShift_mul (N : ℕ) {G : Type u} [Group G] (a b : G) :
    fruchtShift N (a * b) = fruchtShift N a * fruchtShift N b := by
  apply Equiv.Perm.ext
  intro v
  cases v with
  | inl x =>
    change (.inl ((a * b) * x) : G ⊕ (G × Fin N)) =
      (fruchtShift N a * fruchtShift N b) _
    rw [Equiv.Perm.mul_apply, fruchtShift_inl, fruchtShift_inl, mul_assoc]
  | inr p =>
    obtain ⟨g, j⟩ := p
    change (.inr ((a * b) * g, j) : G ⊕ (G × Fin N)) =
      (fruchtShift N a * fruchtShift N b) _
    rw [Equiv.Perm.mul_apply, fruchtShift_inr, fruchtShift_inr, mul_assoc]

lemma fruchtShift_adj (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (a : G) (v w : G ⊕ (G × Fin N)) :
    (fruchtGraph N e).Adj v w ↔
      (fruchtGraph N e).Adj (fruchtShift N a v) (fruchtShift N a w) := by
  cases v with
  | inl x =>
    cases w with
    | inl y =>
      rw [fruchtShift_inl, fruchtShift_inl, fruchtGraph_adj_inl_inl,
        fruchtGraph_adj_inl_inl]
      exact (not_congr (mul_right_inj a)).symm
    | inr p =>
      obtain ⟨g, j⟩ := p
      rw [fruchtShift_inl, fruchtShift_inr, fruchtGraph_adj_inl_inr,
        fruchtGraph_adj_inl_inr]
      have h : (a * g)⁻¹ * (a * x) = g⁻¹ * x := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [h]
  | inr p =>
    obtain ⟨g, i⟩ := p
    cases w with
    | inl y =>
      rw [fruchtShift_inr, fruchtShift_inl, fruchtGraph_adj_inr_inl,
        fruchtGraph_adj_inr_inl]
      have h : (a * g)⁻¹ * (a * y) = g⁻¹ * y := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [h]
    | inr q =>
      obtain ⟨h2, j⟩ := q
      rw [fruchtShift_inr, fruchtShift_inr, fruchtGraph_adj_inr_inr,
        fruchtGraph_adj_inr_inr]
      constructor
      · intro hh
        exact ⟨(mul_right_inj a).mpr hh.1, hh.2⟩
      · intro hh
        exact ⟨(mul_right_inj a).mp hh.1, hh.2⟩

noncomputable def fruchtShiftIso (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (a : G) :
    fruchtGraph N e ≃g fruchtGraph N e :=
  RelIso.mk (fruchtShift N a) (fun {v w} => (fruchtShift_adj N e a v w).symm)

noncomputable def fruchtHom (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) : G →* (fruchtGraph N e ≃g fruchtGraph N e) where
  toFun a := fruchtShiftIso N e a
  map_one' := by
    apply RelIso.ext
    intro v
    cases v <;> simp [fruchtShiftIso, fruchtShift]
  map_mul' a b := by
    apply RelIso.ext
    intro v
    have h := congrArg (fun p : Equiv.Perm (G ⊕ (G × Fin N)) => p v)
      (fruchtShift_mul N a b)
    simpa [fruchtShiftIso] using h

lemma fruchtAut_maps_inl (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (σ : fruchtGraph N e ≃g fruchtGraph N e) (x : G) :
    ∃ y : G, σ (.inl x) = .inl y := by
  classical
  cases hσ : σ (.inl x : G ⊕ (G × Fin N)) with
  | inl y => exact ⟨y, rfl⟩
  | inr p =>
    obtain ⟨h, j'⟩ := p
    exfalso
    have hdeg := fruchtIso_degree_eq (fruchtGraph N e) σ (.inl x)
    rw [hσ, fruchtGraph_degree_inr N e h j'] at hdeg
    have hle := fruchtGraph_degree_inl_ge N e hN x
    have hj : j'.val < N := Fin.is_lt j'
    omega

lemma fruchtAut_maps_inr (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (σ : fruchtGraph N e ≃g fruchtGraph N e)
    (g : G) (j : Fin N) :
    ∃ h : G, σ (.inr (g, j)) = .inr (h, j) := by
  classical
  cases hσ : σ (.inr (g, j) : G ⊕ (G × Fin N)) with
  | inl y =>
    exfalso
    have hdeg := fruchtIso_degree_eq (fruchtGraph N e) σ (.inr (g, j))
    rw [hσ, fruchtGraph_degree_inr N e g j] at hdeg
    have hle := fruchtGraph_degree_inl_ge N e hN y
    have hj : j.val < N := Fin.is_lt j
    omega
  | inr p =>
    obtain ⟨h, j'⟩ := p
    have hdeg := fruchtIso_degree_eq (fruchtGraph N e) σ (.inr (g, j))
    rw [hσ, fruchtGraph_degree_inr N e g j, fruchtGraph_degree_inr N e h j'] at hdeg
    have hjj : j' = j := by
      apply Fin.ext
      omega
    exact ⟨h, by rw [hjj]⟩

lemma fruchtAut_inr_uniform (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (σ : fruchtGraph N e ≃g fruchtGraph N e) (g : G) :
    ∃ h : G, ∀ j : Fin N, σ (.inr (g, j)) = .inr (h, j) := by
  have hN1 : 1 ≤ N := by omega
  let j0 : Fin N := ⟨0, by omega⟩
  obtain ⟨h, hh0⟩ := fruchtAut_maps_inr N e hN σ g j0
  refine ⟨h, fun j => ?_⟩
  obtain ⟨h', hhj⟩ := fruchtAut_maps_inr N e hN σ g j
  by_cases hjj : j = j0
  · subst hjj
    have heq : (Sum.inr (h, j0) : G ⊕ (G × Fin N)) = Sum.inr (h', j0) := by
      rw [← hh0, hhj]
    have hpair : (h, j0) = (h', j0) := Sum.inr_injective heq
    have hhh2 : h = h' := (Prod.mk.inj hpair).1
    rw [hhj, hhh2]
  · have hadj : (fruchtGraph N e).Adj (.inr (g, j0)) (.inr (g, j)) :=
      ⟨rfl, Ne.symm hjj⟩
    have himg := (σ.map_adj_iff (v := (.inr (g, j0) : G ⊕ (G × Fin N)))
      (w := (.inr (g, j) : G ⊕ (G × Fin N)))).symm.mp hadj
    rw [hh0, hhj] at himg
    have hhh : h = h' := himg.1
    rw [hhj, hhh]

lemma fruchtAut_eq_shift (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (σ : fruchtGraph N e ≃g fruchtGraph N e) :
    ∃ a : G, σ = fruchtShiftIso N e a := by
  have hτ_ex : ∀ x : G, ∃ y : G, σ (.inl x : G ⊕ (G × Fin N)) = .inl y :=
    fun x => fruchtAut_maps_inl N e hN σ x
  choose τ hτ using hτ_ex
  have hH_ex : ∀ g : G, ∃ h : G, ∀ j : Fin N,
      σ (.inr (g, j) : G ⊕ (G × Fin N)) = .inr (h, j) :=
    fun g => fruchtAut_inr_uniform N e hN σ g
  choose H hH using hH_ex
  have key : ∀ g x : G, g⁻¹ * x = (H g)⁻¹ * τ x := by
    intro g x
    apply e.injective
    apply eq_of_forall_ge_iff
    intro j
    have hiff := (σ.map_adj_iff (v := (.inl x : G ⊕ (G × Fin N)))
      (w := (.inr (g, j) : G ⊕ (G × Fin N)))).symm
    rw [hτ x, hH g j] at hiff
    exact hiff
  have hτ_eq : ∀ x : G, τ x = H 1 * x := by
    intro x
    have h1 := key 1 x
    rw [inv_one, one_mul] at h1
    have h2 : (H 1)⁻¹ * τ x = x := h1.symm
    exact eq_mul_of_inv_mul_eq h2
  have hH_eq : ∀ g : G, H g = H 1 * g := by
    intro g
    have hg := key g g
    rw [inv_mul_cancel] at hg
    have h1 : (H g)⁻¹ * τ g = 1 := hg.symm
    have hHT : H g = τ g := inv_mul_eq_one.mp h1
    rw [hHT, hτ_eq]
  refine ⟨H 1, ?_⟩
  apply RelIso.ext
  intro v
  cases v with
  | inl x =>
    rw [hτ x, hτ_eq x]
    rfl
  | inr p =>
    obtain ⟨g, j⟩ := p
    rw [hH g j, hH_eq g]
    rfl

noncomputable def fruchtMulEquiv (N : ℕ) {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) : G ≃* (fruchtGraph N e ≃g fruchtGraph N e) := by
  refine MulEquiv.ofBijective (fruchtHom N e) ?_
  constructor
  · intro a b hab
    have hval2 : fruchtShift N a = fruchtShift N b := congrArg RelIso.toEquiv hab
    have h1 := congrArg (fun p : Equiv.Perm (G ⊕ (G × Fin N)) => p (.inl 1)) hval2
    simp only [fruchtShift_inl, mul_one] at h1
    exact Sum.inl_injective h1
  · intro σ
    obtain ⟨a, ha⟩ := fruchtAut_eq_shift N e hN σ
    exact ⟨a, ha.symm⟩

end Frucht
