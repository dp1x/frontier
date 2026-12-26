import Solution.CartanDieudonne.DimTwo
import Solution.CartanDieudonne.NoFixed
universe u v
/-!
# Cartan–Dieudonné theorem
Strong induction on the dimension, combining the one- and two-dimensional
cases with orthogonal-complement restriction and the exceptional case.
-/
namespace CartanDieudonne
open LinearMap
theorem cartan_dieudonne_aux (N : ℕ) :
    ∀ {K : Type u} [Field K] [NeZero (2 : K)]
      {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = N →
      ∀ (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
        ∀ g : V ≃ₗ[K] V, (∀ x y : V, B (g x) (g y) = B x y) →
        ∃ l : List V, l.length ≤ Module.finrank K V ∧
          (∀ u ∈ l, B u u ≠ 0) ∧
          ∀ x : V, g x = l.foldr (fun u y => orthRefl B u y) x := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro K _ _ V _ _ _ hfin B hSymm hND g hIso
    have ihK : ∀ {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
        (B' : LinearMap.BilinForm K W), B'.IsSymm → B'.Nondegenerate →
        Module.finrank K W < N →
        ∀ g' : W ≃ₗ[K] W, (∀ x y : W, B' (g' x) (g' y) = B' x y) →
        ∃ l : List W, l.length ≤ Module.finrank K W ∧
          (∀ u ∈ l, B' u u ≠ 0) ∧
          ∀ x : W, g' x = l.foldr (fun u y => orthRefl B' u y) x := by
      intro W _ _ _ B' hS hN hlt g' hI
      exact @ih (Module.finrank K W) hlt K _ _ W _ _ _ rfl B' hS hN g' hI
    by_cases h0 : Module.finrank K V = 0
    · refine ⟨[], by simp, by simp, ?_⟩
      intro x
      have hx0 : x = 0 := (finrank_zero_iff_forall_zero.mp h0) x
      simp [hx0]
    · by_cases h1 : Module.finrank K V = 1
      · obtain ⟨l, hlen, haniso, hrepr⟩ :=
          cartan_dieudonne_dim_one hSymm hND h1 g hIso
        exact ⟨l, by rw [h1]; exact hlen, haniso, hrepr⟩
      · by_cases h2 : Module.finrank K V = 2
        · obtain ⟨l, hlen, haniso, hrepr⟩ :=
            cartan_dieudonne_dim_two hSymm hND h2 g hIso
          exact ⟨l, by rw [h2]; exact hlen, haniso, hrepr⟩
        · have hn3 : 3 ≤ Module.finrank K V := by omega
          by_cases hA : ∃ v : V, B v v ≠ 0 ∧ g v = v
          · obtain ⟨v, hv, hgv⟩ := hA
            let U : Submodule K V := B.orthogonal (K ∙ v)
            obtain ⟨hSymmU, hNDU, hUrank⟩ := orthogonal_complement_data hSymm hND hv
            have hUrankU : Module.finrank K U = Module.finrank K V - 1 := hUrank
            have hUlt : Module.finrank K U < N := by omega
            obtain ⟨gU, hUco, hUIso⟩ := exists_restrict_isometry hSymm g hIso hgv
            obtain ⟨lU, hlenU, hanisoU, hreprU⟩ :=
              ihK (B.restrict U) hSymmU hNDU hUlt gU hUIso
            let lV : List V := lU.map (fun x : U => (x : V))
            have hlenV : lV.length ≤ Module.finrank K V := by
              have : lV.length = lU.length := by simp [lV]
              omega
            have hanisoV : ∀ u ∈ lV, B u u ≠ 0 := by
              intro u hu
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
              have := hanisoU x hx
              rwa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at this
            have hprod : g.toLinearMap = reflProd B lV := by
              apply reflProd_lift_eq (B := B) hv
              · exact hgv
              · intro y
                change g (y : V) = (reflProd (B.restrict U) lU y : V)
                have h1 : g (y : V) = (gU y : V) := (hUco y).symm
                have h2 : gU y = reflProd (B.restrict U) lU y := by
                  rw [reflProd_apply]
                  exact hreprU y
                rw [h1, h2]
            refine ⟨lV, hlenV, hanisoV, ?_⟩
            intro x
            have hx' : g.toLinearMap x = reflProd B lV x :=
              congrFun (congrArg (fun f : V →ₗ[K] V => ⇑f) hprod) x
            rwa [reflProd_apply] at hx'
          · by_cases hB : ∃ v : V, B v v ≠ 0 ∧ B (g v - v) (g v - v) ≠ 0
            · obtain ⟨v, hv, hu⟩ := hB
              let u : V := g v - v
              have huu : B u u ≠ 0 := hu
              let τu : V ≃ₗ[K] V := orthReflEquiv B u huu
              let h : V ≃ₗ[K] V := g.trans τu
              have h_apply : ∀ x : V, h x = orthRefl B u (g x) := fun x => rfl
              have hIso_h : ∀ x y : V, B (h x) (h y) = B x y := by
                intro x y
                rw [h_apply, h_apply, orthRefl_isometry hSymm huu, hIso]
              have hv_h : h v = v := by
                rw [h_apply]
                exact orthRefl_sub_apply (B := B) (v := v) (w := g v) hSymm (hIso v v).symm hu
              let U : Submodule K V := B.orthogonal (K ∙ v)
              obtain ⟨hSymmU, hNDU, hUrank⟩ := orthogonal_complement_data hSymm hND hv
              have hUrankU : Module.finrank K U = Module.finrank K V - 1 := hUrank
              have hUlt : Module.finrank K U < N := by omega
              obtain ⟨hU, hUco, hUIso⟩ := exists_restrict_isometry hSymm h hIso_h hv_h
              obtain ⟨lU, hlenU, hanisoU, hreprU⟩ :=
                ihK (B.restrict U) hSymmU hNDU hUlt hU hUIso
              let lV : List V := lU.map (fun x : U => (x : V))
              have hlenV : lV.length ≤ Module.finrank K V - 1 := by
                have hl : lV.length = lU.length := by simp [lV]
                omega
              have hanisoV : ∀ w ∈ lV, B w w ≠ 0 := by
                intro w hw
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
                have := hanisoU x hx
                rwa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at this
              have hprod : h.toLinearMap = reflProd B lV := by
                apply reflProd_lift_eq (B := B) hv
                · exact hv_h
                · intro y
                  change h (y : V) = (reflProd (B.restrict U) lU y : V)
                  have h1 : h (y : V) = (hU y : V) := (hUco y).symm
                  have h2 : hU y = reflProd (B.restrict U) lU y := by
                    rw [reflProd_apply]
                    exact hreprU y
                  rw [h1, h2]
              refine ⟨u :: lV, ?_, ?_, ?_⟩
              · simp only [List.length_cons]
                omega
              · intro w hw
                rcases List.mem_cons.mp hw with rfl | hw
                · exact huu
                · exact hanisoV w hw
              · intro x
                have hPx : h x = lV.foldr (fun a y => orthRefl B a y) x := by
                  have := congrFun (congrArg (fun f : V →ₗ[K] V => ⇑f) hprod) x
                  rwa [reflProd_apply] at this
                rw [List.foldr_cons, ← hPx, h_apply]
                exact (orthRefl_involutive huu (g x)).symm
            · -- no anisotropic fixed vector and isotropic differences: the exceptional case
              have hnotA : ∀ v : V, B v v ≠ 0 → g v ≠ v := by
                intro v hv hgv
                exact hA ⟨v, hv, hgv⟩
              have hnotB : ∀ v : V, B v v ≠ 0 → B (g v - v) (g v - v) = 0 := by
                intro v hv
                by_contra hb
                exact hB ⟨v, hv, hb⟩
              obtain ⟨hdetg, hn_even⟩ :=
                det_eq_one_of_no_anisotropic_cases hSymm hND g hIso hn3 hnotA hnotB
              obtain ⟨u, hu⟩ := exists_anisotropic hSymm hND (by omega : 0 < Module.finrank K V)
              let τu : V ≃ₗ[K] V := orthReflEquiv B u hu
              let h : V ≃ₗ[K] V := g.trans τu
              have h_apply : ∀ x : V, h x = orthRefl B u (g x) := fun x => rfl
              have hIso_h : ∀ x y : V, B (h x) (h y) = B x y := by
                intro x y
                rw [h_apply, h_apply, orthRefl_isometry hSymm hu, hIso]
              have hdet_h : LinearMap.det h.toLinearMap = -1 := by
                have hcomp : h.toLinearMap = (orthRefl B u).comp g.toLinearMap := by
                  ext x
                  rfl
                rw [hcomp, LinearMap.det_comp, det_orthRefl hSymm hu, hdetg, mul_one]
              have hneg : (-1 : K) ≠ 1 := by
                intro hneg1
                apply two_ne_zero (α := K)
                calc (2 : K) = (1 : K) + 1 := by ring
                  _ = (-1 : K) + 1 := by rw [hneg1]
                  _ = 0 := by ring
              by_cases hA' : ∃ v : V, B v v ≠ 0 ∧ h v = v
              · obtain ⟨v, hv, hhv⟩ := hA'
                let U : Submodule K V := B.orthogonal (K ∙ v)
                obtain ⟨hSymmU, hNDU, hUrank⟩ := orthogonal_complement_data hSymm hND hv
                have hUrankU : Module.finrank K U = Module.finrank K V - 1 := hUrank
                have hUlt : Module.finrank K U < N := by omega
                obtain ⟨hU, hUco, hUIso⟩ := exists_restrict_isometry hSymm h hIso_h hhv
                obtain ⟨lU, hlenU, hanisoU, hreprU⟩ :=
                  ihK (B.restrict U) hSymmU hNDU hUlt hU hUIso
                let lV : List V := lU.map (fun x : U => (x : V))
                have hlenV : lV.length ≤ Module.finrank K V - 1 := by
                  have hl : lV.length = lU.length := by simp [lV]
                  omega
                have hanisoV : ∀ w ∈ lV, B w w ≠ 0 := by
                  intro w hw
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
                  have := hanisoU x hx
                  rwa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at this
                have hprod : h.toLinearMap = reflProd B lV := by
                  apply reflProd_lift_eq (B := B) hv
                  · exact hhv
                  · intro y
                    change h (y : V) = (reflProd (B.restrict U) lU y : V)
                    have h1 : h (y : V) = (hU y : V) := (hUco y).symm
                    have h2 : hU y = reflProd (B.restrict U) lU y := by
                      rw [reflProd_apply]
                      exact hreprU y
                    rw [h1, h2]
                refine ⟨u :: lV, ?_, ?_, ?_⟩
                · simp only [List.length_cons]
                  omega
                · intro w hw
                  rcases List.mem_cons.mp hw with rfl | hw
                  · exact hu
                  · exact hanisoV w hw
                · intro x
                  have hPx : h x = lV.foldr (fun a y => orthRefl B a y) x := by
                    have := congrFun (congrArg (fun f : V →ₗ[K] V => ⇑f) hprod) x
                    rwa [reflProd_apply] at this
                  rw [List.foldr_cons, ← hPx, h_apply]
                  exact (orthRefl_involutive hu (g x)).symm
              · have hB' : ∃ v : V, B v v ≠ 0 ∧ B (h v - v) (h v - v) ≠ 0 := by
                  by_contra hcontra
                  have hhA : ∀ v : V, B v v ≠ 0 → h v ≠ v := by
                    intro v hv hhv
                    exact hA' ⟨v, hv, hhv⟩
                  have hhB : ∀ v : V, B v v ≠ 0 → B (h v - v) (h v - v) = 0 := by
                    intro v hv
                    by_contra hb
                    exact hcontra ⟨v, hv, hb⟩
                  have hdet_h1 : LinearMap.det h.toLinearMap = 1 :=
                    (det_eq_one_of_no_anisotropic_cases hSymm hND h hIso_h hn3 hhA hhB).1
                  rw [hdet_h] at hdet_h1
                  exact hneg hdet_h1
                obtain ⟨v, hv, hu'ne⟩ := hB'
                let u' : V := h v - v
                have hu' : B u' u' ≠ 0 := hu'ne
                let τu' : V ≃ₗ[K] V := orthReflEquiv B u' hu'
                let h' : V ≃ₗ[K] V := h.trans τu'
                have h'_apply : ∀ x : V, h' x = orthRefl B u' (h x) := fun x => rfl
                have hIso_h' : ∀ x y : V, B (h' x) (h' y) = B x y := by
                  intro x y
                  rw [h'_apply, h'_apply, orthRefl_isometry hSymm hu', hIso_h]
                have h'_v : h' v = v := by
                  rw [h'_apply]
                  exact orthRefl_sub_apply (B := B) (v := v) (w := h v) hSymm (hIso_h v v).symm hu'ne
                have hdet_h' : LinearMap.det h'.toLinearMap = 1 := by
                  have hcomp : h'.toLinearMap = (orthRefl B u').comp h.toLinearMap := by
                    ext x
                    rfl
                  rw [hcomp, LinearMap.det_comp, det_orthRefl hSymm hu', hdet_h]
                  ring
                let U : Submodule K V := B.orthogonal (K ∙ v)
                obtain ⟨hSymmU, hNDU, hUrank⟩ := orthogonal_complement_data hSymm hND hv
                have hUrankU : Module.finrank K U = Module.finrank K V - 1 := hUrank
                have hUlt : Module.finrank K U < N := by omega
                obtain ⟨h'U, h'Uco, h'UIso⟩ := exists_restrict_isometry hSymm h' hIso_h' h'_v
                obtain ⟨lU, hlenU, hanisoU, hreprU⟩ :=
                  ihK (B.restrict U) hSymmU hNDU hUlt h'U h'UIso
                let lV : List V := lU.map (fun x : U => (x : V))
                have hlenU' : lU.length ≤ Module.finrank K V - 1 := by
                  rw [← hUrankU]
                  exact hlenU
                have hdet_restrict : LinearMap.det h'.toLinearMap =
                    LinearMap.det h'U.toLinearMap :=
                  det_eq_det_restrict_of_fixes hv h' h'_v h'U h'Uco
                have hdet_h'U : LinearMap.det h'U.toLinearMap = 1 := by
                  rw [← hdet_restrict]
                  exact hdet_h'
                have hprodU : h'U.toLinearMap = reflProd (B.restrict U) lU := by
                  apply LinearMap.ext; intro y
                  exact (hreprU y).trans (reflProd_apply (B.restrict U) lU y).symm
                have hdet_reflU : LinearMap.det (reflProd (B.restrict U) lU) = 1 := by
                  rw [← hprodU]
                  exact hdet_h'U
                have hneg_pow : (-1 : K) ^ lU.length = 1 := by
                  have h := det_reflProd (B := B.restrict U) hSymmU hanisoU
                  rw [hdet_reflU] at h
                  exact h.symm
                have hl_even : Even lU.length :=
                  (neg_one_pow_eq_one_iff_even hneg).mp hneg_pow
                have hlenV : lV.length ≤ Module.finrank K V - 2 := by
                  have hlen_eq : lV.length = lU.length := by simp [lV]
                  have hle : lU.length ≤ Module.finrank K V - 1 := hlenU'
                  obtain ⟨a, ha⟩ := hn_even
                  obtain ⟨b, hb⟩ := hl_even
                  omega
                have hanisoV : ∀ w ∈ lV, B w w ≠ 0 := by
                  intro w hw
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
                  have := hanisoU x hx
                  rwa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at this
                have hprod : h'.toLinearMap = reflProd B lV := by
                  apply reflProd_lift_eq (B := B) hv
                  · exact h'_v
                  · intro y
                    change h' (y : V) = (reflProd (B.restrict U) lU y : V)
                    have h1 : h' (y : V) = (h'U y : V) := (h'Uco y).symm
                    have h2 : h'U y = reflProd (B.restrict U) lU y := by
                      rw [reflProd_apply]
                      exact hreprU y
                    rw [h1, h2]
                refine ⟨u :: u' :: lV, ?_, ?_, ?_⟩
                · simp only [List.length_cons]
                  omega
                · intro w hw
                  rcases List.mem_cons.mp hw with rfl | hw
                  · exact hu
                  · rcases List.mem_cons.mp hw with rfl | hw
                    · exact hu'
                    · exact hanisoV w hw
                · intro x
                  have hPx : h' x = lV.foldr (fun a y => orthRefl B a y) x := by
                    have := congrFun (congrArg (fun f : V →ₗ[K] V => ⇑f) hprod) x
                    rwa [reflProd_apply] at this
                  have hhx : h x = orthRefl B u' (h' x) := by
                    rw [h'_apply]
                    exact (orthRefl_involutive hu' (h x)).symm
                  have hgx : g x = orthRefl B u (h x) := by
                    rw [h_apply]
                    exact (orthRefl_involutive hu (g x)).symm
                  rw [List.foldr_cons, List.foldr_cons, ← hPx, hgx, hhx]
