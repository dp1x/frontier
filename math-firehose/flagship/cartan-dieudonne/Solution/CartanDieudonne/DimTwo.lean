import Solution.CartanDieudonne.DimOne

/-!
# Two-dimensional case of Cartan–Dieudonné

Valid in every characteristic other than two, including all finite fields `F_q` with
`q = p^r` odd (in particular `F_3`).
-/

namespace CartanDieudonne

open LinearMap

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Every isometry in dimension two is a product of at most two orthogonal reflections. -/
theorem cartan_dieudonne_dim_two [FiniteDimensional K V] [NeZero (2 : K)]
    {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (hfin : Module.finrank K V = 2) (g : V ≃ₗ[K] V) (hIso : ∀ x y : V, B (g x) (g y) = B x y) :
    ∃ l : List V, l.length ≤ 2 ∧ (∀ u ∈ l, B u u ≠ 0) ∧
      ∀ x : V, g x = l.foldr (fun u y => orthRefl B u y) x := by
  have hpos : 0 < Module.finrank K V := by omega
  obtain ⟨v, hv⟩ := exists_anisotropic hSymm hND hpos
  have hv0 : v ≠ 0 := fun h => hv (by simp [h])
  let U : Submodule K V := B.orthogonal (K ∙ v)
  have hcompl : IsCompl (K ∙ v) U :=
    LinearMap.BilinForm.isCompl_span_singleton_orthogonal (B := B) hv
  have hSymmU : (B.restrict U).IsSymm := hSymm.restrict U
  have hNDU : (B.restrict U).Nondegenerate :=
    LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hND hSymm.isRefl hv
  have hUrank : Module.finrank K U = 1 := by
    have h := LinearMap.BilinForm.finrank_orthogonal (B := B) hND (K ∙ v)
    rw [finrank_span_singleton hv0, hfin] at h
    exact h
  have hfix_case : ∀ (h : V ≃ₗ[K] V), (∀ x y : V, B (h x) (h y) = B x y) → h v = v →
      ∃ l : List V, l.length ≤ 1 ∧ (∀ u ∈ l, u ∈ U) ∧ (∀ u ∈ l, B u u ≠ 0) ∧
        ∀ x : V, h x = l.foldr (fun u y => orthRefl B u y) x := by
    intro h hhIso hhv
    obtain ⟨hU, hUco, hUIso⟩ := exists_restrict_isometry hSymm h hhIso hhv
    obtain ⟨lU, hlenU, hanisoU, hreprU⟩ :=
      cartan_dieudonne_dim_one (B := B.restrict U) hSymmU hNDU hUrank hU hUIso
    let lV : List V := lU.map (fun x : U => (x : V))
    have hlenV : lV.length ≤ 1 := by simpa [lV] using hlenU
    have hmemV : ∀ u ∈ lV, u ∈ U := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      exact x.2
    have hanisoV : ∀ u ∈ lV, B u u ≠ 0 := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      have := hanisoU x hx
      rwa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at this
    have hfixed : h.toLinearMap = reflProd B lV := by
      apply reflProd_lift_eq (B := B) hv
      · exact hhv
      · intro y
        change h (y : V) = (reflProd (B.restrict U) lU y : V)
        have h1 : h (y : V) = (hU y : V) := (hUco y).symm
        have h2 : hU y = reflProd (B.restrict U) lU y := by
          rw [reflProd_apply]
          exact hreprU y
        rw [h1, h2]
    refine ⟨lV, hlenV, hmemV, hanisoV, ?_⟩
    intro x
    have hx' : h x = reflProd B lV x := by
      simpa using congrFun (congrArg (fun f : V →ₗ[K] V => ⇑f) hfixed) x
    rwa [reflProd_apply] at hx'
  by_cases hgv : g v = v
  · obtain ⟨l, hlen, hmem, haniso, hrepr⟩ := hfix_case g hIso hgv
    exact ⟨l, le_trans hlen (by norm_num), haniso, hrepr⟩
  · let w : V := g v - v
    by_cases hww : B w w = 0
    · -- exceptional branch: `g v - v` is isotropic
      have hgw : B (g v) (g v) = B v v := hIso v v
      have hcross : B (g v) v = B v v := by
        have hexp : B w w = 2 * (B v v - B (g v) v) := by
          have hsym : B v (g v) = B (g v) v := hSymm.eq v (g v)
          simp only [w, map_sub, LinearMap.sub_apply, hgw, hsym]
          ring
        have h0 : B v v - B (g v) v = 0 := by
          have h2 : (2 : K) * (B v v - B (g v) v) = 0 := by
            rw [← hexp]
            exact hww
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        exact (sub_eq_zero.mp h0).symm
      let u1 : V := g v + v
      have hu1exp : B u1 u1 = 4 * B v v := by
        have hsym : B v (g v) = B (g v) v := hSymm.eq v (g v)
        simp only [u1, map_add, LinearMap.add_apply, hgw, hcross, hsym]
        ring
      have h4 : (4 : K) ≠ 0 := by
        have h2 : (2 : K) ≠ 0 := two_ne_zero
        have hfour : (4 : K) = 2 * 2 := by norm_num
        rw [hfour]
        exact mul_ne_zero h2 h2
      have hu1 : B u1 u1 ≠ 0 := by
        rw [hu1exp]
        exact mul_ne_zero h4 hv
      have hu1_gv : orthRefl B u1 (g v) = -v := by
        rw [orthRefl_apply]
        have hnum : B (g v) u1 = 2 * B v v := by
          simp only [u1, map_add, LinearMap.add_apply, hgw, hcross]
          ring
        have hcoeff : (2 / B u1 u1) * B (g v) u1 = 1 := by
          rw [hu1exp, hnum, div_mul_eq_mul_div]
          have hq : B v v ≠ 0 := hv
          rw [show 2 * (2 * B v v) = 4 * B v v by ring]
          exact div_self (mul_ne_zero h4 hq)
        rw [hcoeff, one_smul]
        simp only [u1]
        abel
      let h : V ≃ₗ[K] V := g.trans (orthReflEquiv B u1 hu1)
      have h_apply : ∀ x : V, h x = orthRefl B u1 (g x) := fun x => rfl
      have hIso_h : ∀ x y : V, B (h x) (h y) = B x y := by
        intro x y
        rw [h_apply, h_apply, orthRefl_isometry hSymm hu1, hIso]
      have hv_eq : h v = -v := by
        rw [h_apply, hu1_gv]
      let k : V ≃ₗ[K] V := h.trans (orthReflEquiv B v hv)
      have k_apply : ∀ x : V, k x = orthRefl B v (h x) := fun x => rfl
      have hIso_k : ∀ x y : V, B (k x) (k y) = B x y := by
        intro x y
        rw [k_apply, k_apply, orthRefl_isometry hSymm hv, hIso_h]
      have kv : k v = v := by
        rw [k_apply, hv_eq, map_neg, orthRefl_self hv, neg_neg]
      obtain ⟨lK, hlenK, hmemK, hanisoK, hreprK⟩ := hfix_case k hIso_k kv
      rcases list_length_le_one hlenK with hnil | ⟨e, rfl⟩
      · -- `k = id`: `g = τ_{u1} ∘ τ_v`
        rw [hnil] at hreprK
        have hk_id : ∀ x : V, k x = x := by
          intro x
          simpa using hreprK x
        refine ⟨[u1, v], by simp, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hu1
          · exact hv
        · intro x
          simp only [List.foldr_cons, List.foldr_nil]
          have hkx : orthRefl B v (orthRefl B u1 (g x)) = x := by
            have := hk_id x
            rw [k_apply, h_apply] at this
            exact this
          have hinv1 : orthRefl B v (orthRefl B v (orthRefl B u1 (g x))) =
              orthRefl B u1 (g x) := orthRefl_involutive hv _
          have hinv2 : orthRefl B u1 (orthRefl B u1 (g x)) = g x :=
            orthRefl_involutive hu1 _
          calc g x = orthRefl B u1 (orthRefl B v (orthRefl B v (orthRefl B u1 (g x)))) := by
                rw [hinv1, hinv2]
            _ = orthRefl B u1 (orthRefl B v x) := by rw [hkx]
      · -- `k = τ_e` with `e ∈ U`: `τ_v ∘ τ_e = -id`, so `g = -τ_{u1} = τ_w`
        have hk_eq : ∀ x : V, k x = orthRefl B e x := by
          intro x
          have := hreprK x
          simpa using this
        have heU : e ∈ U := hmemK e (by simp)
        have he_aniso : B e e ≠ 0 := hanisoK e (by simp)
        have he0 : e ≠ 0 := fun h0 => he_aniso (by simp [h0])
        have hBve : B v e = 0 :=
          (LinearMap.BilinForm.mem_orthogonal_iff.mp heU) v
            (Submodule.subset_span (Set.mem_singleton v))
        have hBev : B e v = 0 := by rw [hSymm.eq e v]; exact hBve
        have hKe_eq : K ∙ e = U := by
          have hle : K ∙ e ≤ U := by
            intro x hx
            rw [Submodule.mem_span_singleton] at hx
            obtain ⟨a, rfl⟩ := hx
            exact U.smul_mem a heU
          apply Submodule.eq_of_le_of_finrank_eq hle
          rw [finrank_span_singleton he0, hUrank]
        have hspan : (K ∙ v) ⊔ (K ∙ e) = ⊤ := by
          rw [hKe_eq]
          exact hcompl.sup_eq_top
        have htau_ve : ∀ x : V, orthRefl B v (orthRefl B e x) = -x := by
          intro x
          have hxmem : x ∈ (K ∙ v) ⊔ (K ∙ e) := by
            rw [hspan]
            exact Submodule.mem_top
          obtain ⟨p1, hp1, p2, hp2, rfl⟩ := Submodule.mem_sup.mp hxmem
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hp1
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hp2
          calc orthRefl B v (orthRefl B e (a • v + b • e))
              = orthRefl B v (orthRefl B e (a • v) + orthRefl B e (b • e)) := by rw [map_add]
            _ = orthRefl B v (a • v + -(b • e)) := by
                  rw [map_smul, orthRefl_of_orth hBve, map_smul, orthRefl_self he_aniso, smul_neg]
            _ = orthRefl B v (a • v) + orthRefl B v (-(b • e)) := by rw [map_add]
            _ = -(a • v) + (-(b • e)) := by
                  rw [map_smul, orthRefl_self hv, smul_neg, map_neg]
                  have hbe : orthRefl B v (b • e) = b • e :=
                    orthRefl_of_orth (by simp [hBev])
                  rw [hbe]
            _ = -(a • v + b • e) := by abel
        have hg_eq : ∀ x : V, g x = orthRefl B u1 (orthRefl B v (orthRefl B e x)) := by
          intro x
          have hx : orthRefl B v (orthRefl B u1 (g x)) = orthRefl B e x := by
            have := hk_eq x
            rwa [k_apply, h_apply] at this
          have h1 : orthRefl B u1 (g x) = orthRefl B v (orthRefl B e x) := by
            calc orthRefl B u1 (g x)
                = orthRefl B v (orthRefl B v (orthRefl B u1 (g x))) :=
                    (orthRefl_involutive hv _).symm
              _ = orthRefl B v (orthRefl B e x) := congrArg (orthRefl B v) hx
          calc g x = orthRefl B u1 (orthRefl B u1 (g x)) := (orthRefl_involutive hu1 (g x)).symm
            _ = orthRefl B u1 (orthRefl B v (orthRefl B e x)) := by rw [h1]
        let U1 : Submodule K V := B.orthogonal (K ∙ u1)
        have hcompl1 : IsCompl (K ∙ u1) U1 :=
          LinearMap.BilinForm.isCompl_span_singleton_orthogonal (B := B) hu1
        have hU1rank : Module.finrank K U1 = 1 := by
          have h := LinearMap.BilinForm.finrank_orthogonal (B := B) hND (K ∙ u1)
          have hu10 : u1 ≠ 0 := fun h0 => hu1 (by simp [h0])
          rw [finrank_span_singleton hu10, hfin] at h
          exact h
        have hNDU1 : (B.restrict U1).Nondegenerate :=
          LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hND hSymm.isRefl hu1
        have hposU1 : 0 < Module.finrank K U1 := by omega
        obtain ⟨wU, hwU⟩ := exists_anisotropic (B := B.restrict U1)
          (hSymm.restrict U1) hNDU1 hposU1
        let w : V := (wU : V)
        have hw_aniso : B w w ≠ 0 := by
          simpa only [w, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using hwU
        have hwU1 : w ∈ U1 := wU.2
        have hBu1w : B u1 w = 0 :=
          (LinearMap.BilinForm.mem_orthogonal_iff.mp hwU1) u1
            (Submodule.subset_span (Set.mem_singleton u1))
        have hBwu1 : B w u1 = 0 := by rw [hSymm.eq w u1]; exact hBu1w
        have hw0 : w ≠ 0 := fun h0 => hw_aniso (by simp [h0])
        have hKw_eq : K ∙ w = U1 := by
          have hle : K ∙ w ≤ U1 := by
            intro x hx
            rw [Submodule.mem_span_singleton] at hx
            obtain ⟨a, rfl⟩ := hx
            exact U1.smul_mem a hwU1
          apply Submodule.eq_of_le_of_finrank_eq hle
          rw [finrank_span_singleton hw0, hU1rank]
        have hspan1 : (K ∙ u1) ⊔ (K ∙ w) = ⊤ := by
          rw [hKw_eq]
          exact hcompl1.sup_eq_top
        have htau_pair : ∀ x : V, orthRefl B w x = -(orthRefl B u1 x) := by
          intro x
          have hxmem : x ∈ (K ∙ u1) ⊔ (K ∙ w) := by
            rw [hspan1]
            exact Submodule.mem_top
          obtain ⟨p1, hp1, p2, hp2, rfl⟩ := Submodule.mem_sup.mp hxmem
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hp1
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hp2
          calc orthRefl B w (a • u1 + b • w)
              = orthRefl B w (a • u1) + orthRefl B w (b • w) := map_add _ _ _
            _ = a • u1 + -(b • w) := by
                  rw [map_smul, orthRefl_of_orth (by simp [hBu1w]),
                    map_smul, orthRefl_self hw_aniso, smul_neg]
            _ = -(-(a • u1) + b • w) := by abel
            _ = -(orthRefl B u1 (a • u1) + orthRefl B u1 (b • w)) := by
                  rw [map_smul, orthRefl_self hu1, smul_neg,
                    orthRefl_of_orth (by simp [hBwu1])]
            _ = -(orthRefl B u1 (a • u1 + b • w)) := by rw [map_add]
        have hfinal : ∀ x : V, g x = orthRefl B w x := by
          intro x
          have h2 := hg_eq x
          rw [htau_ve x] at h2
          rw [map_neg] at h2
          rw [h2, ← htau_pair x]
        refine ⟨[w], by simp, ?_, ?_⟩
        · intro u hu
          rw [List.mem_singleton.mp hu]
          exact hw_aniso
        · intro x
          rw [List.foldr_cons, List.foldr_nil]
          exact hfinal x
    · -- generic branch: `g v - v` is anisotropic
      let h : V ≃ₗ[K] V := g.trans (orthReflEquiv B w hww)
      have h_apply : ∀ x : V, h x = orthRefl B w (g x) := fun x => rfl
      have hIso_h : ∀ x y : V, B (h x) (h y) = B x y := by
        intro x y
        rw [h_apply, h_apply, orthRefl_isometry hSymm hww, hIso]
      have hv_eq : h v = v := by
        rw [h_apply]
        exact orthRefl_sub_apply (B := B) (v := v) (w := g v) hSymm (hIso v v).symm hww
      obtain ⟨lH, hlenH, hmemH, hanisoH, hreprH⟩ := hfix_case h hIso_h hv_eq
      have hg_eq : ∀ x : V, g x = orthRefl B w (h x) := by
        intro x
        calc g x = orthRefl B w (orthRefl B w (g x)) := (orthRefl_involutive hww (g x)).symm
          _ = orthRefl B w (h x) := by rw [h_apply]
      refine ⟨w :: lH, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hww
        · exact hanisoH u hu
      · intro x
        rw [List.foldr_cons]
        have hx := hreprH x
        rw [← hx]
        exact hg_eq x
