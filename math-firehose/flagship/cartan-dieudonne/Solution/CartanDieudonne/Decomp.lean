import Solution.CartanDieudonne.Reflection

/-!
# Decomposition and determinant tools

Products of orthogonal reflections, determinants of such products, reduction to an
orthogonal complement of an anisotropic vector, and determinant identities for a
unipotent endomorphism whose square-minus-identity vanishes.
-/

namespace CartanDieudonne

open LinearMap

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Product of orthogonal reflections attached to a list of vectors. -/
noncomputable def reflProd (B : LinearMap.BilinForm K V) (l : List V) : V →ₗ[K] V :=
  l.foldr (fun u f => (orthRefl B u).comp f) LinearMap.id

@[simp] theorem reflProd_nil (B : LinearMap.BilinForm K V) :
    reflProd B [] = LinearMap.id := rfl

@[simp] theorem reflProd_cons (B : LinearMap.BilinForm K V) (u : V) (l : List V) :
    reflProd B (u :: l) = (orthRefl B u).comp (reflProd B l) := rfl

theorem reflProd_apply (B : LinearMap.BilinForm K V) (l : List V) (x : V) :
    reflProd B l x = l.foldr (fun u y => orthRefl B u y) x := by
  induction l with
  | nil => rfl
  | cons u l ih =>
      simp only [reflProd_cons, List.foldr_cons, LinearMap.comp_apply]
      rw [ih]

theorem reflProd_fixes_of_forall {B : LinearMap.BilinForm K V} {l : List V} {v : V}
    (hl : ∀ u ∈ l, orthRefl B u v = v) : reflProd B l v = v := by
  induction l with
  | nil => rfl
  | cons u l ih =>
      rw [reflProd_cons, LinearMap.comp_apply]
      rw [ih (fun x hx => hl x (by simp [hx]))]
      exact hl u (by simp)

theorem orthRefl_restrict_apply (B : LinearMap.BilinForm K V) (U : Submodule K V)
    (u y : U) :
    (orthRefl (B.restrict U) u y : V) = orthRefl B (u : V) (y : V) := by
  rw [orthRefl_apply, orthRefl_apply]
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul,
    smul_eq_mul]

theorem reflProd_map_restrict_apply (B : LinearMap.BilinForm K V) (U : Submodule K V)
    (l : List U) (y : U) :
    reflProd B (l.map (fun x : U => (x : V))) (y : V) =
      (reflProd (B.restrict U) l y : V) := by
  induction l generalizing y with
  | nil => rfl
  | cons u l ih =>
      simp only [List.map_cons, reflProd_cons, LinearMap.comp_apply]
      rw [ih y]
      exact (orthRefl_restrict_apply B U u (reflProd (B.restrict U) l y)).symm

/-- Two linear maps agreeing on an anisotropic vector and on its orthogonal complement agree. -/
theorem eq_of_fixes_orthogonal {B : LinearMap.BilinForm K V} {v : V} (hv : B v v ≠ 0)
    {f g : V →ₗ[K] V} (hfv : f v = v) (hgv : g v = v)
    (hfix : ∀ y : B.orthogonal (K ∙ v), f (y : V) = g (y : V)) : f = g := by
  ext x
  have hx : x ∈ (K ∙ v) ⊔ B.orthogonal (K ∙ v) := by
    rw [(LinearMap.BilinForm.isCompl_span_singleton_orthogonal (B := B) hv).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨p1, hp1, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hp1
  simp only [map_add, map_smul, hfv, hgv]
  rw [hfix ⟨y, hy⟩]

/-- Lifting a factorization on the orthogonal complement, when the map fixes `v`. -/
theorem reflProd_lift_eq {B : LinearMap.BilinForm K V} {v : V} (hv : B v v ≠ 0)
    (f : V →ₗ[K] V) (hfv : f v = v) (l : List (B.orthogonal (K ∙ v)))
    (hl : ∀ y : B.orthogonal (K ∙ v),
      f (y : V) = (reflProd (B.restrict (B.orthogonal (K ∙ v))) l y : V)) :
    f = reflProd B (l.map (fun x : B.orthogonal (K ∙ v) => (x : V))) := by
  let U : Submodule K V := B.orthogonal (K ∙ v)
  have hUv : ∀ u ∈ l.map (fun x : U => (x : V)), orthRefl B u v = v := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    apply orthRefl_of_orth
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp x.2) v
      (Submodule.subset_span (Set.mem_singleton v))
  have hprodv : reflProd B (l.map (fun x : U => (x : V))) v = v :=
    reflProd_fixes_of_forall hUv
  apply eq_of_fixes_orthogonal hv hfv hprodv
  intro y
  have hy := reflProd_map_restrict_apply B U l y
  have hly := hl y
  rw [hly, hy]

theorem det_reflProd {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm) [FiniteDimensional K V]
    {l : List V} (hl : ∀ u ∈ l, B u u ≠ 0) :
    LinearMap.det (reflProd B l) = (-1 : K) ^ l.length := by
  induction l with
  | nil => simp
  | cons u l ih =>
      have hu : B u u ≠ 0 := hl u (by simp)
      have hl' : ∀ v ∈ l, B v v ≠ 0 := fun v hv => hl v (by simp [hv])
      rw [reflProd_cons, LinearMap.det_comp, det_orthRefl hSymm hu, ih hl']
      rw [List.length_cons, pow_succ]
      ring

/-- A list of length at most one is empty or a singleton. -/
theorem list_length_le_one {α : Type*} {l : List α} (h : l.length ≤ 1) :
    l = [] ∨ ∃ a, l = [a] := by
  cases l with
  | nil => left; rfl
  | cons a l =>
      cases l with
      | nil => right; exact ⟨a, rfl⟩
      | cons b l => simp at h

/-- The restriction to the orthogonal complement of an anisotropic vector is symmetric,
nondegenerate, and has dimension one less. -/
theorem orthogonal_complement_data {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    (hND : B.Nondegenerate) [FiniteDimensional K V] {v : V} (hv : B v v ≠ 0) :
    (B.restrict (B.orthogonal (K ∙ v))).IsSymm ∧
      (B.restrict (B.orthogonal (K ∙ v))).Nondegenerate ∧
      Module.finrank K (B.orthogonal (K ∙ v)) = Module.finrank K V - 1 := by
  have hv0 : v ≠ 0 := fun h => hv (by simp [h])
  refine ⟨hSymm.restrict _, ?_, ?_⟩
  · exact LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hND hSymm.isRefl hv
  · have h := LinearMap.BilinForm.finrank_orthogonal (B := B) hND (K ∙ v)
    rwa [finrank_span_singleton hv0] at h

/-- The restriction of an isometry fixing an anisotropic vector to its orthogonal complement. -/
theorem exists_restrict_isometry {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    (g : V ≃ₗ[K] V) (hIso : ∀ x y : V, B (g x) (g y) = B x y) {v : V} (hgv : g v = v) :
    ∃ gU : (B.orthogonal (K ∙ v)) ≃ₗ[K] (B.orthogonal (K ∙ v)),
      (∀ y : B.orthogonal (K ∙ v), (gU y : V) = g (y : V)) ∧
      ∀ x y : B.orthogonal (K ∙ v),
        (B.restrict (B.orthogonal (K ∙ v))) (gU x) (gU y) =
          (B.restrict (B.orthogonal (K ∙ v))) x y := by
  let U : Submodule K V := B.orthogonal (K ∙ v)
  have hv_mem : v ∈ K ∙ v := Submodule.subset_span (Set.mem_singleton v)
  have hmem : ∀ x : V, x ∈ U → g x ∈ U := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
    intro n hn
    rw [Submodule.mem_span_singleton] at hn
    obtain ⟨a, rfl⟩ := hn
    have hx0 : B v x = 0 := hx v hv_mem
    have hgx0 : B v (g x) = 0 := by
      have h := hIso v x
      rw [hgv] at h
      exact h.trans hx0
    simp [map_smul, hgx0]
  have hmem_inv : ∀ y : V, y ∈ U → g.symm y ∈ U := by
    intro y hy
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hy ⊢
    intro n hn
    rw [Submodule.mem_span_singleton] at hn
    obtain ⟨a, rfl⟩ := hn
    have hy0 : B v y = 0 := hy v hv_mem
    have hyv : B y v = 0 := by rw [hSymm.eq y v]; exact hy0
    have h1 : B (g.symm y) v = 0 := by
      have h := hIso (g.symm y) v
      rw [hgv, g.apply_symm_apply] at h
      exact h.symm.trans hyv
    have h2 : B v (g.symm y) = 0 := by rw [hSymm.eq v (g.symm y)]; exact h1
    simp [map_smul, h2]
  let gUlin : U →ₗ[K] U :=
    { toFun := fun x => ⟨g x, hmem x x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun a x => by ext; simp }
  have hinj : Function.Injective gUlin := by
    intro x y hxy
    apply Subtype.ext
    apply g.injective
    exact congrArg Subtype.val hxy
  have hsurj : Function.Surjective gUlin := by
    intro y
    refine ⟨⟨g.symm (y : V), hmem_inv y y.2⟩, ?_⟩
    ext
    simp [gUlin]
  let gU : U ≃ₗ[K] U := LinearEquiv.ofBijective gUlin ⟨hinj, hsurj⟩
  refine ⟨gU, ?_, ?_⟩
  · intro y
    rfl
  · intro x y
    simp only [LinearMap.BilinForm.restrict_apply]
    exact hIso x y

/-- Determinant of a map fixing an anisotropic vector equals the determinant of its
restriction to the orthogonal complement. -/
theorem det_eq_det_restrict_of_fixes {B : LinearMap.BilinForm K V} [FiniteDimensional K V]
    {v : V} (hv : B v v ≠ 0) (f : V ≃ₗ[K] V) (hfv : f v = v)
    (fU : (B.orthogonal (K ∙ v)) ≃ₗ[K] (B.orthogonal (K ∙ v)))
    (hfU : ∀ y : B.orthogonal (K ∙ v), (fU y : V) = f (y : V)) :
    LinearMap.det f.toLinearMap = LinearMap.det fU.toLinearMap := by
  classical
  let p : Submodule K V := K ∙ v
  let U : Submodule K V := B.orthogonal p
  have hcompl : IsCompl p U :=
    LinearMap.BilinForm.isCompl_span_singleton_orthogonal (B := B) hv
  let e : (p × U) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl p U hcompl
  let h : (p × U) →ₗ[K] (p × U) :=
    (e.symm : V →ₗ[K] p × U) ∘ₗ f.toLinearMap ∘ₗ (e : p × U →ₗ[K] V)
  have hfixp : ∀ x : p, f (x : V) = (x : V) := by
    intro x
    have hxmem : (x : V) ∈ K ∙ v := x.2
    rw [Submodule.mem_span_singleton] at hxmem
    obtain ⟨a, ha⟩ := hxmem
    rw [← ha, map_smul, hfv]
  have hval : ∀ (x : p) (y : U), h (x, y) = (x, fU y) := by
    intro x y
    apply e.injective
    change e (e.symm (f (e (x, y)))) = e (x, fU y)
    rw [e.apply_symm_apply]
    rw [show e (x, y) = (x : V) + (y : V) from
      Submodule.coe_prodEquivOfIsCompl' p U hcompl (x, y)]
    rw [show e (x, fU y) = (x : V) + ((fU y : U) : V) from
      Submodule.coe_prodEquivOfIsCompl' p U hcompl (x, fU y)]
    rw [map_add, hfixp x, hfU y]
  have hprod : h = LinearMap.prodMap (LinearMap.id : p →ₗ[K] p) fU.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rw [hval x y]
    simp
  have hconj : LinearMap.det f.toLinearMap = LinearMap.det h := by
    simpa [h] using (LinearMap.det_conj f.toLinearMap e.symm).symm
  rw [hconj, hprod, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- If `(g - id)^2 = 0`, then `det g = 1`. -/
theorem det_eq_one_of_isNilpotent_sub [FiniteDimensional K V] (g : V →ₗ[K] V)
    (hg2 : ∀ x : V,
      (g - (LinearMap.id : V →ₗ[K] V))
        ((g - (LinearMap.id : V →ₗ[K] V)) x) = 0) :
    LinearMap.det g = 1 := by
  classical
  let N : V →ₗ[K] V := g - LinearMap.id
  let F : Submodule K V := LinearMap.ker N
  obtain ⟨Q, hcompl⟩ := F.exists_isCompl
  let e : (F × Q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl F Q hcompl
  let f : Q →ₗ[K] F :=
    { toFun := fun y => ⟨N (y : V), by
        change N (N (y : V)) = 0
        exact hg2 (y : V)⟩
      map_add' := fun y₁ y₂ => by
        ext
        simp [N, map_add]
      map_smul' := fun a y => by
        ext
        simp [N, map_smul] }
  let h : (F × Q) →ₗ[K] (F × Q) :=
    (e.symm : V →ₗ[K] F × Q) ∘ₗ g ∘ₗ (e : F × Q →ₗ[K] V)
  have hval : ∀ (x : F) (y : Q), h (x, y) = (x + f y, y) := by
    intro x y
    apply e.injective
    change e (e.symm (g (e (x, y)))) = e (x + f y, y)
    rw [e.apply_symm_apply]
    have hx : g (x : V) = (x : V) := by
      have h0 : N (x : V) = 0 := x.2
      exact sub_eq_zero.mp h0
    rw [show e (x, y) = (x : V) + (y : V) from
      Submodule.coe_prodEquivOfIsCompl' F Q hcompl (x, y)]
    rw [show e (x + f y, y) = ((x + f y : F) : V) + (y : V) from
      Submodule.coe_prodEquivOfIsCompl' F Q hcompl (x + f y, y)]
    rw [map_add, hx]
    have hfy : ((f y : F) : V) = g (y : V) - (y : V) := rfl
    simp only [Submodule.coe_add, hfy]
    abel
  let b := (Module.finBasis K F).prod (Module.finBasis K Q)
  let C : Matrix (Fin (Module.finrank K F)) (Fin (Module.finrank K Q)) K :=
    LinearMap.toMatrix (Module.finBasis K Q) (Module.finBasis K F) f
  have hmat : LinearMap.toMatrix b b h =
      Matrix.fromBlocks (1 : Matrix (Fin (Module.finrank K F)) (Fin (Module.finrank K F)) K)
        C 0 (1 : Matrix (Fin (Module.finrank K Q)) (Fin (Module.finrank K Q)) K) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, b, hval, Matrix.one_apply, Finsupp.single_apply, C,
        eq_comm]
  have hconj : LinearMap.det g = LinearMap.det h := by
    simpa [h] using (LinearMap.det_conj g e.symm).symm
  rw [hconj, ← LinearMap.det_toMatrix b, hmat, Matrix.det_fromBlocks_zero₂₁]
  simp
