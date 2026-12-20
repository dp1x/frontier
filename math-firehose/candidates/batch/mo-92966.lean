import OMAStatements.S_mo_92966
import Mathlib

namespace OMA

theorem solution : type_of% @OMA.S_mo_92966.main := by
  constructor
  · intro n Q _ _ q S
    -- Negating a unit step gives a unit step.
    have steps_neg : ∀ (d : S_mo_92966.Point n),
        d ∈ S_mo_92966.steps n → -d ∈ S_mo_92966.steps n := by
      intro d hd
      simp only [S_mo_92966.steps, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with ⟨i, rfl | rfl⟩ <;> exact ⟨i, by simp⟩
    -- Adding one point adjacent to a connected set keeps it connected.
    have connected_insert :
        ∀ {B : Finset (S_mo_92966.Point n)} {x y d : S_mo_92966.Point n},
          S_mo_92966.connected B → x ∈ B → d ∈ S_mo_92966.steps n → y = x + d → y ∉ B →
            S_mo_92966.connected (insert y B) := by
      intro B x y d hB hxB hd hy hyB C hCne hCsub
      have hsplit : C ⊆ insert y B ∧ C ≠ insert y B :=
        Finset.ssubset_iff_subset_ne.mp hCsub
      rcases hsplit with ⟨hCsubB, hCneB⟩
      by_cases hyC : y ∈ C
      · have hC'sub : C.erase y ⊆ B := by
          intro z hz
          rw [Finset.mem_erase] at hz
          rcases hz with ⟨hzy, hzC⟩
          have hz' : z ∈ insert y B := hCsubB hzC
          rw [Finset.mem_insert] at hz'
          rcases hz' with hzy' | hzB
          · exact absurd hzy' hzy
          · exact hzB
        by_cases hC' : C.erase y = ∅
        · have hxnotC : x ∉ C := by
            intro hxC
            have hxy : x ≠ y := fun h => hyB (h ▸ hxB)
            have : x ∈ C.erase y := Finset.mem_erase.mpr ⟨hxy, hxC⟩
            rw [hC'] at this
            exact Finset.not_mem_empty x this
          have hyx : y + -d = x := by
            rw [hy]
            abel
          refine ⟨y, hyC, -d, steps_neg d hd, ?_, ?_⟩
          · rw [hyx]
            exact Finset.mem_insert_of_mem hxB
          · rwa [hyx]
        · have hC'ne' : (C.erase y).Nonempty := Finset.nonempty_iff_ne_empty.mpr hC'
          have hC'neB : C.erase y ≠ B := by
            intro h
            apply hCneB
            rw [← h, Finset.insert_erase hyC]
          have hC'subB : C.erase y ⊂ B :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hC'sub, hC'neB⟩
          rcases hB (C.erase y) hC'ne' hC'subB with ⟨a, ha, d', hd', had', hnot⟩
          refine ⟨a, Finset.mem_of_mem_erase ha, d', hd', Finset.mem_insert_of_mem had', ?_⟩
          intro h
          have hne : a + d' ≠ y := fun h' => hyB (h' ▸ had')
          exact hnot (Finset.mem_erase.mpr ⟨hne, h⟩)
      · have hCB : C ⊆ B := by
          intro z hz
          have hz' : z ∈ insert y B := hCsubB hz
          rw [Finset.mem_insert] at hz'
          rcases hz' with hzy | hzB
          · exact absurd (hzy ▸ hz) hyC
          · exact hzB
        by_cases hCeqB : C = B
        · refine ⟨x, ?_, d, hd, ?_, ?_⟩
          · rw [hCeqB]
            exact hxB
          · rw [hy]
            exact Finset.mem_insert_self (x + d) B
          · rw [hCeqB]
            rwa [← hy]
        · have hCB' : C ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hCB, hCeqB⟩
          rcases hB C hCne hCB' with ⟨a, ha, d', hd', had', hnot⟩
          exact ⟨a, ha, d', hd', Finset.mem_insert_of_mem had', hnot⟩
    -- Every set produced by grow has the four listed properties and the right size.
    have grow_props : ∀ (k : ℕ) (A : Finset (S_mo_92966.Point n)),
        A ∈ S_mo_92966.grow q k →
          0 ∈ A ∧ S_mo_92966.connected A ∧
            Set.InjOn q (A : Set (S_mo_92966.Point n)) ∧ A.card = k + 1 := by
      intro k
      induction k with
      | zero =>
        intro A hA
        simp only [S_mo_92966.grow, Finset.mem_singleton] at hA
        rw [hA]
        refine ⟨by simp, ?_, ?_, by simp⟩
        · intro C hCne hCsub
          exfalso
          rcases hCne with ⟨c, hc⟩
          have hsplit : C ⊆ ({0} : Finset (S_mo_92966.Point n)) ∧
              C ≠ ({0} : Finset (S_mo_92966.Point n)) :=
            Finset.ssubset_iff_subset_ne.mp hCsub
          rcases hsplit with ⟨hsub, hne⟩
          apply hne
          apply Finset.ext
          intro z
          constructor
          · intro hz
            have hz0 : z = 0 := by simpa using hsub hz
            simp [hz0]
          · intro hz
            have hz0 : z = 0 := by simpa using hz
            have hc0 : c = 0 := by simpa using hsub hc
            rw [hz0, ← hc0]
            exact hc
        · intro u hu v hv huv
          have hu0 : u = 0 := by simpa using hu
          have hv0 : v = 0 := by simpa using hv
          rw [hu0, hv0]
      | succ k ih =>
        intro A hA
        have hk : Nat.succ k = k + 1 := rfl
        rw [hk]
        simp only [S_mo_92966.grow, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter] at hA
        rcases hA with ⟨B, hB, hA1⟩
        rcases hA1 with ⟨x, hxB, hA2⟩
        rcases hA2 with ⟨d, hd, rfl⟩
        rw [Finset.mem_filter] at hd
        rcases hd with ⟨hd, hqd⟩
        rcases ih B hB with ⟨h0B, hcB, hinjB, hcardB⟩
        have hnot : x + d ∉ B := by
          intro h
          exact hqd (Finset.mem_image.mpr ⟨x + d, h, rfl⟩)
        refine ⟨Finset.mem_insert_of_mem h0B, ?_, ?_, ?_⟩
        · exact connected_insert hcB hxB hd rfl hnot
        · intro u hu v hv huv
          simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · rfl
          · exfalso
            exact hqd (huv.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩)
          · exfalso
            exact hqd (huv ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩)
          · exact hinjB hu hv huv
        · have hci : (insert (x + d) B).card = B.card + 1 :=
            Finset.card_insert_of_not_mem hnot
          omega
    constructor
    · intro hS
      rcases grow_props (Fintype.card Q - 1) S hS with ⟨h0, hc, hinj, hcard⟩
      refine ⟨h0, hc, hinj, ?_⟩
      have hposQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q 0⟩
      have hcardQ : S.card = Fintype.card Q := by
        rw [hcard]
        omega
      have himg : (S.image q).card = (Finset.univ : Finset Q).card := by
        rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj hx hy h), hcardQ,
          Finset.card_univ]
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (le_of_eq himg.symm)
    · intro hS
      rcases hS with ⟨h0, hc, hinj, hsurj⟩
      -- Connected sets containing 0 and injective on q appear level by level in grow.
      have grow_exists : ∀ (m : ℕ), m < S.card →
          ∃ A : Finset (S_mo_92966.Point n),
            A ∈ S_mo_92966.grow q m ∧ A ⊆ S ∧ A.card = m + 1 := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨{(0 : S_mo_92966.Point n)}, ?_, ?_, by simp⟩
          · simp [S_mo_92966.grow]
          · intro z hz
            rw [Finset.mem_singleton] at hz
            rw [hz]
            exact h0
        | succ m ih =>
          intro hm
          have hm1 : Nat.succ m = m + 1 := rfl
          rw [hm1] at hm ⊢
          have hm' : m < S.card := by omega
          rcases ih hm' with ⟨A, hAgrow, hAS, hAcard⟩
          rcases grow_props m A hAgrow with ⟨h0A, hcA, hinjA, hcardA⟩
          have hAne : A.Nonempty := ⟨0, h0A⟩
          have hAneS : A ≠ S := by
            intro h
            rw [h] at hAcard
            omega
          have hAsub : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hAneS⟩
          rcases hc A hAne hAsub with ⟨x, hxA, d, hd, hxdS, hxdA⟩
          have hqd : q (x + d) ∉ A.image q := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨a, ha, hqa⟩
            have haeq : a = x + d := hinj (hAS ha) hxdS hqa
            exact hxdA (haeq ▸ ha)
          refine ⟨insert (x + d) A, ?_, ?_, ?_⟩
          · simp only [S_mo_92966.grow]
            refine Finset.mem_biUnion.mpr ⟨A, hAgrow, ?_⟩
            refine Finset.mem_biUnion.mpr ⟨x, hxA, ?_⟩
            refine Finset.mem_image.mpr ⟨d, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨hd, hqd⟩
          · intro z hz
            rw [Finset.mem_insert] at hz
            rcases hz with rfl | hz
            · exact hxdS
            · exact hAS hz
          · have hci : (insert (x + d) A).card = A.card + 1 :=
              Finset.card_insert_of_not_mem hxdA
            omega
      have hcard : S.card = Fintype.card Q := by
        have h1 : (S.image q).card = S.card :=
          Finset.card_image_of_injOn (fun x hx y hy h => hinj hx hy h)
        have h2 : (S.image q).card = Fintype.card Q := by
          rw [hsurj, Finset.card_univ]
        omega
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
      rcases grow_exists (S.card - 1) (by omega) with ⟨A, hAgrow, hAS, hAcard⟩
      have hAeq : A = S := by
        have hcards : A.card = S.card := by omega
        exact Finset.eq_of_subset_of_card_le hAS (le_of_eq hcards.symm)
      have hSgrow : S ∈ S_mo_92966.grow q (S.card - 1) := hAeq ▸ hAgrow
      rw [hcard] at hSgrow
      exact hSgrow
  · intro n S T hS hT
    constructor
    · intro hkey
      rcases hS with ⟨s, hs⟩
      have hmem : S.image (fun x => x - s) ∈ S_mo_92966.key S :=
        Finset.mem_image.mpr ⟨s, hs, rfl⟩
      rw [hkey] at hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hst⟩
      refine ⟨t - s, ?_⟩
      have h1 : T = (T.image (fun x => x - t)).image (fun x => x + t) := by
        rw [Finset.image_image]
        have hfun : ((fun x : S_mo_92966.Point n => x + t) ∘ (fun x => x - t)) = id := by
          funext x
          show x - t + t = x
          abel
        rw [hfun, Finset.image_id]
      have h2 : (S.image (fun x => x - s)).image (fun x => x + t) =
          S.image (fun x => x + (t - s)) := by
        rw [Finset.image_image]
        have hfun : ((fun x : S_mo_92966.Point n => x + t) ∘ (fun x => x - s)) =
            (fun x => x + (t - s)) := by
          funext x
          show x - s + t = x + (t - s)
          abel
        rw [hfun]
      calc T = (T.image (fun x => x - t)).image (fun x => x + t) := h1
        _ = (S.image (fun x => x - s)).image (fun x => x + t) := by rw [hst]
        _ = S.image (fun x => x + (t - s)) := h2
    · intro hTa
      rcases hTa with ⟨a, hTeq⟩
      have hkey : S_mo_92966.key (S.image (fun x => x + a)) = S_mo_92966.key S := by
        apply Finset.ext
        intro B
        constructor
        · intro hB
          rcases Finset.mem_image.mp hB with ⟨t, ht, hBt⟩
          rcases Finset.mem_image.mp ht with ⟨s, hs, hst⟩
          have hBs : B = S.image (fun x => x - s) := by
            rw [← hBt, hst, Finset.image_image]
            have hfun : ((fun x : S_mo_92966.Point n => x - (s + a)) ∘ (fun x => x + a)) =
                (fun x => x - s) := by
              funext x
              show x + a - (s + a) = x - s
              abel
            rw [hfun]
          rw [hBs]
          exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
        · intro hB
          rcases Finset.mem_image.mp hB with ⟨s, hs, hBs⟩
          rw [← hBs]
          refine Finset.mem_image.mpr ⟨s + a, ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
          · rw [Finset.image_image]
            have hfun : ((fun x : S_mo_92966.Point n => x - (s + a)) ∘ (fun x => x + a)) =
                (fun x => x - s) := by
              funext x
              show x + a - (s + a) = x - s
              abel
            rw [hfun]
      rw [hTeq]
      exact hkey.symm

end OMA
