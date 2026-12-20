import OMAReductions.R_opg_d_urers_conjecture_R1
import Mathlib

/-!
# Dürer's Conjecture: Origin-Centering Translation Invariance and `6–7` vs `8+` Vertex Split

Refines `opg-d-urers-conjecture.R1.H2` (`6 ≤ S.card`, convexly irreducible finite sets in `ℝ³`
with nonempty polytope interior) by proving unconditionally:
1. **Translation invariance**: for any `c ∈ interior (convexHull ℝ S)`, translating `S` by `-c`
   via the isometric affine equivalence `x ↦ x - c` preserves cardinality, convex irreducibility,
   exposed faces of every dimension (`faces P k`), relative interiors (`intrinsicInterior`),
   dual-graph tree structure, facet isometries, gluing along uncut edges, and non-overlap,
   while centering the polytope so `0 ∈ interior (convexHull ℝ S')`.

We split the origin-centered convexly irreducible polytope problem into `H1` (`6 ≤ S.card ≤ 7`,
small polytopes such as octahedra and triangular prisms) and `H2` (`8 ≤ S.card`).
-/

namespace OMA.R_opg_d_urers_conjecture_R1_H2_R1

open OMA.S_opg_d_urers_conjecture Set

private lemma isExposed_translate (t : E3) {P F : Set E3} :
    IsExposed ℝ ((fun x : E3 => x + t) '' P) ((fun x : E3 => x + t) '' F) ↔
      IsExposed ℝ P F := by
  constructor
  · intro h hFne
    have hne' : ((fun x : E3 => x + t) '' F).Nonempty := hFne.image _
    obtain ⟨l, hl⟩ := h hne'
    refine ⟨l, ?_⟩
    ext x
    constructor
    · intro hxF
      have hx' : x + t ∈ (fun y => y + t) '' F := ⟨x, hxF, rfl⟩
      rw [hl] at hx'
      rcases hx' with ⟨⟨p, hpP, hpEq⟩, hmax⟩
      have hxp : x = p := add_right_cancel hpEq.symm
      subst hxp
      refine ⟨hpP, fun y hyP => ?_⟩
      have hle := hmax (y + t) ⟨y, hyP, rfl⟩
      simp only [map_add] at hle
      linarith
    · rintro ⟨hxP, hmax⟩
      have hx' : x + t ∈ {y ∈ (fun z => z + t) '' P | ∀ z ∈ (fun z => z + t) '' P, l z ≤ l y} := by
        refine ⟨⟨x, hxP, rfl⟩, fun z hz => ?_⟩
        rcases hz with ⟨y, hyP, rfl⟩
        simp only [map_add]
        linarith [hmax y hyP]
      rw [← hl] at hx'
      rcases hx' with ⟨y, hyF, hyEq⟩
      have hxy : y = x := add_right_cancel hyEq
      rwa [← hxy]
  · intro h hne'
    have hFne : F.Nonempty := by
      rcases hne' with ⟨_, x, hxF, rfl⟩
      exact ⟨x, hxF⟩
    obtain ⟨l, hl⟩ := h hFne
    refine ⟨l, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hxF, rfl⟩
      rw [hl] at hxF
      refine ⟨⟨x, hxF.1, rfl⟩, fun z hz => ?_⟩
      rcases hz with ⟨p, hpP, rfl⟩
      simp only [map_add]
      linarith [hxF.2 p hpP]
    · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
      refine ⟨x, ?_, rfl⟩
      rw [hl]
      refine ⟨hxP, fun p hpP => ?_⟩
      have hle := hmax (p + t) ⟨p, hpP, rfl⟩
      simp only [map_add] at hle
      linarith

private lemma vectorSpan_translate (t : E3) (F : Set E3) :
    vectorSpan ℝ ((fun x : E3 => x + t) '' F) = vectorSpan ℝ F := by
  have hvsub : ((fun x : E3 => x + t) '' F) -ᵥ ((fun x : E3 => x + t) '' F) = F -ᵥ F := by
    ext v
    simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by abel⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a + t, ⟨a, ha, rfl⟩, b + t, ⟨b, hb, rfl⟩, by abel⟩
  rw [vectorSpan_def, vectorSpan_def, hvsub]

private lemma faces_translate_mem (t : E3) (P F : Set E3) (k : ℕ) :
    (fun x : E3 => x + t) '' F ∈ faces ((fun x : E3 => x + t) '' P) k ↔ F ∈ faces P k := by
  change (IsExposed ℝ ((fun x : E3 => x + t) '' P) ((fun x : E3 => x + t) '' F) ∧
      ((fun x : E3 => x + t) '' F).Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ ((fun x : E3 => x + t) '' F)) = k) ↔
    (IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = k)
  rw [isExposed_translate, Set.image_nonempty, vectorSpan_translate]

private lemma intrinsicInterior_translate (t : E3) (F : Set E3) :
    intrinsicInterior ℝ ((fun x : E3 => x + t) '' F) =
      (fun x : E3 => x + t) '' intrinsicInterior ℝ F := by
  let f : E3 ≃ᵃ[ℝ] E3 := AffineEquiv.constVAdd ℝ E3 t
  have hf : ∀ x : E3, f x = x + t := fun x => by simp [f, add_comm]
  have hspan : (affineSpan ℝ ((fun x : E3 => x + t) '' F) : Set E3) =
      (fun x : E3 => x + t) '' (affineSpan ℝ F : Set E3) := by
    have h1 : (fun x : E3 => x + t) '' F = f '' F := by ext y; simp [hf]
    have h2 : (fun x : E3 => x + t) '' (affineSpan ℝ F : Set E3) =
        f '' (affineSpan ℝ F : Set E3) := by ext y; simp [hf]
    rw [h1, h2]
    change (affineSpan ℝ (f.toAffineMap '' F) : Set E3) =
      f.toAffineMap '' (affineSpan ℝ F : Set E3)
    rw [← AffineSubspace.map_span]
    rfl
  let hSub : (affineSpan ℝ F) ≃ₜ (affineSpan ℝ ((fun x : E3 => x + t) '' F)) :=
    { toFun := fun x => ⟨x.1 + t, SetLike.mem_coe.mp (by rw [hspan]; exact ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y => ⟨y.1 + (-t), by
        have hy : y.1 ∈ (fun x : E3 => x + t) '' (affineSpan ℝ F : Set E3) := by
          rw [← hspan]; exact y.2
        rcases hy with ⟨x, hx, hxt⟩
        dsimp only at hxt
        have heq : y.1 + -t = x := by rw [← hxt]; abel
        rwa [heq]⟩
      left_inv := fun x => Subtype.ext (by dsimp only; abel)
      right_inv := fun y => Subtype.ext (by dsimp only; abel)
      continuous_toFun := by
        exact (continuous_subtype_val.add continuous_const).subtype_mk _
      continuous_invFun := by
        exact (continuous_subtype_val.add continuous_const).subtype_mk _ }
  have hpre : hSub '' ((Subtype.val : affineSpan ℝ F → E3) ⁻¹' F) =
      (Subtype.val : affineSpan ℝ ((fun x : E3 => x + t) '' F) → E3) ⁻¹'
        ((fun x : E3 => x + t) '' F) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hxF, rfl⟩
      exact ⟨x.1, hxF, rfl⟩
    · rintro ⟨x, hxF, hxt⟩
      have hx_span : x ∈ affineSpan ℝ F := subset_affineSpan ℝ F hxF
      refine ⟨⟨x, hx_span⟩, hxF, Subtype.ext hxt⟩
  ext y
  simp only [intrinsicInterior, Set.mem_image]
  constructor
  · rintro ⟨z, hz_int, rfl⟩
    rw [← hpre, ← hSub.image_interior] at hz_int
    rcases hz_int with ⟨x, hx_int, rfl⟩
    exact ⟨x.1, ⟨x, hx_int, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx_int, rfl⟩, rfl⟩
    refine ⟨hSub x, ?_, rfl⟩
    rw [← hpre, ← hSub.image_interior]
    exact ⟨x, hx_int, rfl⟩

private lemma unfolding_of_translate (t : E3) (P : Set E3)
    (hU : HasNonOverlappingEdgeUnfolding ((fun x : E3 => x + t) '' P)) :
    HasNonOverlappingEdgeUnfolding P := by
  obtain ⟨U', φ', hU'sub, htree', hisom', hglue', hdisj'⟩ := hU
  let tr : Set E3 → Set E3 := fun A => (fun x : E3 => x + t) '' A
  let trInv : Set E3 → Set E3 := fun A => (fun x : E3 => x + (-t)) '' A
  have htr_inv : ∀ A : Set E3, trInv (tr A) = A := by
    intro A; ext x
    simp only [trInv, tr, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have : y + t + -t = y := by abel
      rwa [this]
    · intro hx
      exact ⟨x + t, ⟨x, hx, rfl⟩, by abel⟩
  have htr_inv2 : ∀ A : Set E3, tr (trInv A) = A := by
    intro A; ext x
    simp only [trInv, tr, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have : y + -t + t = y := by abel
      rwa [this]
    · intro hx
      exact ⟨x + -t, ⟨x, hx, rfl⟩, by abel⟩
  have htr_inter : ∀ A B : Set E3, tr (A ∩ B) = tr A ∩ tr B :=
    fun A B => Set.image_inter (add_left_injective t)
  let U : Set (Set E3) := trInv '' U'
  let φ : Set E3 → E3 → E2 := fun F x => φ' (tr F) (x + t)
  have hU_mem_iff : ∀ E : Set E3, E ∈ U ↔ tr E ∈ U' := by
    intro E
    constructor
    · rintro ⟨E', hE', rfl⟩
      rwa [htr_inv2]
    · intro hE
      exact ⟨tr E, hE, htr_inv E⟩
  refine ⟨U, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE
    have hE' : tr E ∈ faces (tr P) 1 := hU'sub ((hU_mem_iff E).mp hE)
    exact (faces_translate_mem t P E 1).mp hE'
  · let eFacets : faces P 2 ≃ faces (tr P) 2 :=
      { toFun := fun F => ⟨tr F.1, (faces_translate_mem t P F.1 2).mpr F.2⟩
        invFun := fun F' => ⟨trInv F'.1, (faces_translate_mem t P (trInv F'.1) 2).mp
          (by change tr (trInv F'.1) ∈ faces (tr P) 2; rw [htr_inv2]; exact F'.2)⟩
        left_inv := fun F => Subtype.ext (htr_inv F.1)
        right_inv := fun F' => Subtype.ext (htr_inv2 F'.1) }
    let G1 := SimpleGraph.fromRel (fun F G : faces P 2 => (F : Set E3) ∩ G ∈ U)
    let G2 := SimpleGraph.fromRel (fun F G : faces (tr P) 2 => (F : Set E3) ∩ G ∈ U')
    let iso : G1 ≃g G2 :=
      { toEquiv := eFacets
        map_rel_iff' := by
          intro F G
          simp only [G1, G2, SimpleGraph.fromRel_adj, eFacets, Equiv.coe_fn_mk, ne_eq,
            Subtype.ext_iff]
          have hne_iff : (tr F.1 ≠ tr G.1) ↔ (F.1 ≠ G.1) := by
            constructor
            · intro h hEq; exact h (congrArg tr hEq)
            · intro h hEq; apply h; rw [← htr_inv F.1, ← htr_inv G.1, hEq]
          have h1 : tr F.1 ∩ tr G.1 ∈ U' ↔ F.1 ∩ G.1 ∈ U := by
            rw [← htr_inter, hU_mem_iff]
          have h2 : tr G.1 ∩ tr F.1 ∈ U' ↔ G.1 ∩ F.1 ∈ U := by
            rw [← htr_inter, hU_mem_iff]
          tauto }
    exact iso.symm.isTree_iff.mp htree'
  · intro F hF x hx y hy
    have hF' : tr F ∈ faces (tr P) 2 := (faces_translate_mem t P F 2).mpr hF
    have hdist := hisom' (tr F) hF' (x + t) ⟨x, hx, rfl⟩ (y + t) ⟨y, hy, rfl⟩
    simpa [φ, dist_add_right] using hdist
  · intro F hF G hG hFG x hx
    have hF' : tr F ∈ faces (tr P) 2 := (faces_translate_mem t P F 2).mpr hF
    have hG' : tr G ∈ faces (tr P) 2 := (faces_translate_mem t P G 2).mpr hG
    have hFG' : tr F ∩ tr G ∈ U' := by
      rw [← htr_inter]
      exact (hU_mem_iff _).mp hFG
    exact hglue' (tr F) hF' (tr G) hG' hFG' (x + t) ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · intro F hF G hG hFG
    have hF' : tr F ∈ faces (tr P) 2 := (faces_translate_mem t P F 2).mpr hF
    have hG' : tr G ∈ faces (tr P) 2 := (faces_translate_mem t P G 2).mpr hG
    have hne' : tr F ≠ tr G := fun h => hFG (by rw [← htr_inv F, ← htr_inv G, h])
    have hdisj := hdisj' (tr F) hF' (tr G) hG' hne'
    rw [Set.disjoint_left] at hdisj ⊢
    rintro p ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hx' : x + t ∈ intrinsicInterior ℝ (tr F) := by
      rw [intrinsicInterior_translate]; exact ⟨x, hx, rfl⟩
    have hy' : y + t ∈ intrinsicInterior ℝ (tr G) := by
      rw [intrinsicInterior_translate]; exact ⟨y, hy, rfl⟩
    exact hdisj ⟨x + t, hx', rfl⟩ ⟨y + t, hy', hEq⟩

private lemma convexHull_translate (t : E3) (S : Finset E3) :
    convexHull ℝ ((S.image fun x => x + t : Finset E3) : Set E3) =
      (fun x : E3 => x + t) '' convexHull ℝ (S : Set E3) := by
  let f : E3 ≃ᵃ[ℝ] E3 := AffineEquiv.constVAdd ℝ E3 t
  have hf : ∀ x : E3, f x = x + t := fun x => by simp [f, add_comm]
  have h1 : ((S.image fun x => x + t : Finset E3) : Set E3) = f '' (S : Set E3) := by
    ext y; simp [hf]
  have h2 : (fun x : E3 => x + t) '' convexHull ℝ (S : Set E3) =
      f '' convexHull ℝ (S : Set E3) := by
    ext y; simp [hf]
  rw [h1, h2]
  exact (AffineMap.image_convexHull f.toAffineMap (S : Set E3)).symm

/-- Origin-centered convexly irreducible 3-polytopes with `6` or `7` vertices. -/
def H1 : Prop :=
  ∀ S : Finset E3, 6 ≤ S.card → S.card ≤ 7 →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

/-- Origin-centered convexly irreducible 3-polytopes with `8` or more vertices. -/
def H2 : Prop :=
  ∀ S : Finset E3, 8 ≤ S.card →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

theorem main : H1 → H2 → OMA.R_opg_d_urers_conjecture_R1.H2 := by
  classical
  intro h1 h2 S hS6 hint hirr
  obtain ⟨c, hc⟩ := hint
  let t : E3 := -c
  let S' : Finset E3 := S.image (fun x => x + t)
  have hS'_card : S'.card = S.card :=
    Finset.card_image_of_injective _ (add_left_injective t)
  have h0_int : (0 : E3) ∈ interior (convexHull ℝ (S' : Set E3)) := by
    rw [convexHull_translate]
    let hhomeo : E3 ≃ₜ E3 := Homeomorph.addRight t
    have himg : (fun x : E3 => x + t) '' convexHull ℝ (S : Set E3) =
        hhomeo '' convexHull ℝ (S : Set E3) := rfl
    rw [himg, ← hhomeo.image_interior]
    refine ⟨c, hc, ?_⟩
    change c + -c = 0
    abel
  have hS'_irr : ∀ y ∈ S', y ∉ convexHull ℝ ((S' : Set E3) \ {y}) := by
    intro y hy hmem
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
    have hdiff : ((S' : Set E3) \ {x + t}) = (fun z => z + t) '' ((S : Set E3) \ {x}) := by
      ext z
      simp only [S', Finset.coe_image, Set.mem_sdiff, Set.mem_image, Finset.mem_coe,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨w, hwS, rfl⟩, hne⟩
        exact ⟨w, ⟨hwS, fun h => hne (congrArg (· + t) h)⟩, rfl⟩
      · rintro ⟨w, ⟨hwS, hne⟩, rfl⟩
        exact ⟨⟨w, hwS, rfl⟩, fun h => hne (add_left_injective t h)⟩
    let f : E3 ≃ᵃ[ℝ] E3 := AffineEquiv.constVAdd ℝ E3 t
    have hf : ∀ z : E3, f z = z + t := fun z => by simp [f, add_comm]
    have hconv : convexHull ℝ ((fun z => z + t) '' ((S : Set E3) \ {x})) =
        (fun z => z + t) '' convexHull ℝ ((S : Set E3) \ {x}) := by
      have hA : (fun z => z + t) '' ((S : Set E3) \ {x}) = f '' ((S : Set E3) \ {x}) := by
        ext z; simp [hf]
      have hB : (fun z => z + t) '' convexHull ℝ ((S : Set E3) \ {x}) =
          f '' convexHull ℝ ((S : Set E3) \ {x}) := by
        ext z; simp [hf]
      rw [hA, hB]
      exact (AffineMap.image_convexHull f.toAffineMap _).symm
    rw [hdiff, hconv] at hmem
    rcases hmem with ⟨q, hq, hqt⟩
    have hqx : q = x := add_left_injective t hqt
    exact hirr x hxS (hqx ▸ hq)
  have hunf' : HasNonOverlappingEdgeUnfolding (convexHull ℝ (S' : Set E3)) := by
    by_cases h7 : S.card ≤ 7
    · exact h1 S' (by omega) (by omega) h0_int hS'_irr
    · exact h2 S' (by omega) h0_int hS'_irr
  rw [convexHull_translate] at hunf'
  exact unfolding_of_translate t (convexHull ℝ (S : Set E3)) hunf'

end OMA.R_opg_d_urers_conjecture_R1_H2_R1
