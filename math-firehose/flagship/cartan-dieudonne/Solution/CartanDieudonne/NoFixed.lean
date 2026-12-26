import Solution.CartanDieudonne.Decomp

/-!
# Exceptional no-fixed-vector case

Polarized isotropic-difference lemma, unipotent determinant, and evenness of the
dimension when an isometry has no anisotropic fixed vector and isotropic
displacement on every anisotropic vector.
-/

namespace CartanDieudonne

open LinearMap

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Polarized isotropic-difference lemma, valid for all fields with `2 ≠ 0`. -/
theorem diff_isotropic_of_anisotropic_zero [FiniteDimensional K V] [NeZero (2 : K)]
    {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    {g : V →ₗ[K] V} (hn : 3 ≤ Module.finrank K V)
    (hBzero : ∀ v : V, B v v ≠ 0 → B (g v - v) (g v - v) = 0) :
    ∀ x : V, B (g x - x) (g x - x) = 0 := by
  have hmain : ∀ x : V, x ≠ 0 → B x x = 0 → B (g x - x) (g x - x) = 0 := by
    intro x hx0 hxx
    obtain ⟨y, hxy, hyy⟩ := exists_hyperbolic_partner hSymm hND hx0 hxx
    have hyx : B y x = 1 := by rw [hSymm.eq y x, hxy]
    let W : Submodule K V := Submodule.span K {x, y}
    let U2 : Submodule K V := B.orthogonal W
    have hli : LinearIndependent K ![x, y] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hxst : B x (s • x + t • y) = 0 := by rw [hst, map_zero]
      have hval : B x (s • x + t • y) = t := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hxx, hxy]
        ring
      have ht : t = 0 := by rw [← hval]; exact hxst
      have hsx : s • x = 0 := by
        rw [ht, zero_smul, add_zero] at hst
        exact hst
      have hs : s = 0 := by
        rcases smul_eq_zero.mp hsx with h | h
        · exact h
        · exact absurd h hx0
      exact ⟨hs, ht⟩
    have hWrank : Module.finrank K W = 2 := by
      have hrange : Set.range ![x, y] = ({x, y} : Set V) := by
        ext v
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      have hW : W = Submodule.span K (Set.range ![x, y]) := by
        simp [W, hrange]
      rw [hW, finrank_span_eq_card hli]
      simp
    have hU2rank : Module.finrank K U2 = Module.finrank K V - 2 := by
      have h := LinearMap.BilinForm.finrank_orthogonal (B := B) hND W
      rw [hWrank] at h
      exact h
    have hxW : x ∈ W := Submodule.subset_span (by simp)
    have hyW : y ∈ W := Submodule.subset_span (by simp)
    have hdisj : Disjoint W U2 := by
      rw [disjoint_iff_inf_le]
      intro v hv
      obtain ⟨hvW, hvU2⟩ := Submodule.mem_inf.mp hv
      have hset : ({x, y} : Set V) = insert y {x} := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hvW' : v ∈ Submodule.span K ({x, y} : Set V) := by
        simpa [W] using hvW
      rw [hset, Submodule.mem_span_insert] at hvW'
      obtain ⟨a, z, hz, hvz⟩ := hvW'
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨b, rfl⟩ := hz
      subst v
      have hxv : B x (a • y + b • x) = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hvU2) x hxW
      have hyv : B y (a • y + b • x) = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hvU2) y hyW
      have ha : a = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, hxy, hxx, mul_zero, add_zero] at hxv
        rwa [mul_one] at hxv
      have hb : b = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, hyx, hyy, mul_zero, zero_add] at hyv
        rwa [mul_one] at hyv
      rw [ha, hb]
      simp
    have hU2ND : (B.restrict U2).Nondegenerate := by
      have horth : B.orthogonal U2 = W :=
        LinearMap.BilinForm.orthogonal_orthogonal hND hSymm.isRefl W
      apply LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal (B := B) hSymm.isRefl
      rw [horth]
      exact hdisj.symm
    have hposU2 : 0 < Module.finrank K U2 := by omega
    obtain ⟨z, hz⟩ := exists_anisotropic (B := B.restrict U2) (hSymm.restrict U2) hU2ND hposU2
    let zV : V := (z : V)
    have hzV : B zV zV ≠ 0 := by
      simpa only [zV, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using hz
    have hzW : ∀ w ∈ W, B w zV = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp z.2
    have hBxz : B x zV = 0 := hzW x hxW
    have hByz : B y zV = 0 := hzW y hyW
    have hBzx : B zV x = 0 := by rw [hSymm.eq zV x]; exact hBxz
    have hBzy : B zV y = 0 := by rw [hSymm.eq zV y]; exact hByz
    have hplus_val : B (x + zV) (x + zV) = B zV zV := by
      simp only [map_add, LinearMap.add_apply, hxx, hBxz, hBzx]
      ring
    have hminus_val : B (x - zV) (x - zV) = B zV zV := by
      simp only [map_sub, LinearMap.sub_apply, hxx, hBxz, hBzx]
      ring
    have hplus : B (x + zV) (x + zV) ≠ 0 := by rw [hplus_val]; exact hzV
    have hminus : B (x - zV) (x - zV) ≠ 0 := by rw [hminus_val]; exact hzV
    have h1 := hBzero (x + zV) hplus
    have h2 := hBzero (x - zV) hminus
    have h3 := hBzero zV hzV
    let A : V := g x - x
    let C : V := g zV - zV
    have h1' : B (A + C) (A + C) = 0 := by
      have heq : g (x + zV) - (x + zV) = A + C := by
        simp only [A, C, map_add]
        abel
      rw [← heq]
      exact h1
    have h2' : B (A - C) (A - C) = 0 := by
      have heq : g (x - zV) - (x - zV) = A - C := by
        simp only [A, C, map_sub]
        abel
      rw [← heq]
      exact h2
    have hsum : B (A + C) (A + C) + B (A - C) (A - C) =
        2 * B A A + 2 * B C C := by
      have hsym : B C A = B A C := hSymm.eq C A
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsym]
      ring
    have h2AA : (2 : K) * B A A = 0 := by
      have h0 : (2 : K) * B A A + (2 : K) * B C C = 0 := by
        rw [← hsum, h1', h2', add_zero]
      rw [h3, mul_zero, add_zero] at h0
      exact h0
    have hAA : B A A = 0 := (mul_eq_zero.mp h2AA).resolve_left two_ne_zero
    simpa [A] using hAA
  intro x
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hxx : B x x = 0
    · exact hmain x hx0 hxx
    · exact hBzero x hxx

/-- If an isometry has no anisotropic fixed vector and isotropic displacement on every
anisotropic vector, then its determinant is `1` and the dimension is even. -/
theorem det_eq_one_of_no_anisotropic_cases [FiniteDimensional K V] [NeZero (2 : K)]
    {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (g : V ≃ₗ[K] V) (hIso : ∀ x y : V, B (g x) (g y) = B x y)
    (hn : 3 ≤ Module.finrank K V)
    (hnoA : ∀ v : V, B v v ≠ 0 → g v ≠ v)
    (hnoB : ∀ v : V, B v v ≠ 0 → B (g v - v) (g v - v) = 0) :
    LinearMap.det g.toLinearMap = 1 ∧ Even (Module.finrank K V) := by
  have hiso_all : ∀ x : V, B (g x - x) (g x - x) = 0 :=
    diff_isotropic_of_anisotropic_zero hSymm hND hn hnoB
  have him_iso : ∀ x y : V, B (g x - x) (g y - y) = 0 := by
    intro x y
    let A : V := g x - x
    let C : V := g y - y
    have hxy : B (A + C) (A + C) = 0 := by
      have h := hiso_all (x + y)
      have heq : g (x + y) - (x + y) = A + C := by
        simp only [A, C, map_add]
        abel
      rw [← heq]
      exact h
    have hAA : B A A = 0 := hiso_all x
    have hCC : B C C = 0 := hiso_all y
    have hsym : B C A = B A C := hSymm.eq C A
    have hsum : B (A + C) (A + C) = B A A + B A C + B C A + B C C := by
      simp only [map_add, LinearMap.add_apply]
      ring
    have hzero : B A C + B A C = 0 := by
      calc B A C + B A C = B A A + B A C + B C A + B C C := by
            rw [hsym, hAA, hCC]
            ring
        _ = B (A + C) (A + C) := hsum.symm
        _ = 0 := hxy
    have h2 : (2 : K) * B A C = 0 := by
      rw [two_mul]
      exact hzero
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  let Nlin : V →ₗ[K] V := g.toLinearMap - LinearMap.id
  have hN_apply : ∀ x : V, Nlin x = g x - x := fun x => rfl
  let Fix : Submodule K V := LinearMap.ker Nlin
  have hFix_mem : ∀ x : V, x ∈ Fix ↔ g x = x := by
    intro x
    constructor
    · intro hx
      have h0 : g x - x = 0 := hx
      exact sub_eq_zero.mp h0
    · intro hx
      change g x - x = 0
      exact sub_eq_zero.mpr hx
  have hIm_le_orth : LinearMap.range Nlin ≤ B.orthogonal Fix := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    have hgx : g x = x := (hFix_mem x).mp hx
    change B x (g y - y) = 0
    have h : B x (g y) = B x y := by
      have h1 := hIso x y
      rw [hgx] at h1
      exact h1
    rw [map_sub, h, sub_self]
  have hIm_rank : Module.finrank K (LinearMap.range Nlin) =
      Module.finrank K V - Module.finrank K Fix := by
    have h := LinearMap.finrank_range_add_finrank_ker Nlin
    have hker : Module.finrank K (LinearMap.ker Nlin) = Module.finrank K Fix := rfl
    omega
  have hOrth_rank : Module.finrank K (B.orthogonal Fix) =
      Module.finrank K V - Module.finrank K Fix :=
    LinearMap.BilinForm.finrank_orthogonal hND Fix
  have hIm_eq : LinearMap.range Nlin = B.orthogonal Fix := by
    apply Submodule.eq_of_le_of_finrank_eq hIm_le_orth
    rw [hIm_rank, hOrth_rank]
  have hIm_selfOrth : LinearMap.range Nlin ≤ B.orthogonal (LinearMap.range Nlin) := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨y, rfl⟩
    exact him_iso y x
  have horth_eq : B.orthogonal (LinearMap.range Nlin) = Fix := by
    rw [hIm_eq]
    exact LinearMap.BilinForm.orthogonal_orthogonal hND hSymm.isRefl Fix
  have hIm_le_Fix : LinearMap.range Nlin ≤ Fix := by
    have hle := hIm_selfOrth
    rwa [horth_eq] at hle
  have hFix_diag : ∀ x ∈ Fix, B x x = 0 := by
    intro x hx
    by_contra h
    exact hnoA x h ((hFix_mem x).mp hx)
  have hFix_pair : ∀ x ∈ Fix, ∀ y ∈ Fix, B x y = 0 := by
    intro x hx y hy
    have hxy : x + y ∈ Fix := Fix.add_mem hx hy
    have h0 : B (x + y) (x + y) = 0 := hFix_diag (x + y) hxy
    have hxx := hFix_diag x hx
    have hyy := hFix_diag y hy
    have hsym : B y x = B x y := hSymm.eq y x
    have hexp : B (x + y) (x + y) = 2 * B x y := by
      simp only [map_add, LinearMap.add_apply, hxx, hyy, hsym]
      ring
    have h2 : (2 : K) * B x y = 0 := by
      rw [← hexp]
      exact h0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hFix_le_orth : Fix ≤ B.orthogonal Fix := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    rw [hSymm.eq y x]
    exact hFix_pair x hx y hy
  have hle1 : Module.finrank K Fix ≤ Module.finrank K V - Module.finrank K Fix := by
    have := Submodule.finrank_mono hFix_le_orth
    rwa [hOrth_rank] at this
  have hle2 : Module.finrank K V - Module.finrank K Fix ≤ Module.finrank K Fix := by
    have := Submodule.finrank_mono hIm_le_Fix
    rwa [hIm_rank] at this
  have hFix_eq : Module.finrank K Fix = Module.finrank K V - Module.finrank K Fix :=
    le_antisymm hle1 hle2
  have hn_even : Even (Module.finrank K V) := by
    refine ⟨Module.finrank K Fix, ?_⟩
    omega
  have hg2 : ∀ x : V,
      (g.toLinearMap - (LinearMap.id : V →ₗ[K] V))
        ((g.toLinearMap - (LinearMap.id : V →ₗ[K] V)) x) = 0 := by
    intro x
    have hx : Nlin x ∈ Fix := hIm_le_Fix ⟨x, rfl⟩
    simpa [Nlin, Fix] using hx
  have hdetg : LinearMap.det g.toLinearMap = 1 :=
    det_eq_one_of_isNilpotent_sub g.toLinearMap hg2
  exact ⟨hdetg, hn_even⟩

end
