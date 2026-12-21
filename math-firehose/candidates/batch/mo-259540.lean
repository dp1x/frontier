import OMAStatements.S_mo_259540

namespace OMA

theorem solution : type_of% @OMA.S_mo_259540.main := by
  intro N _ k σ
  let W : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).image (fun j => S_mo_259540.window σ k j)
  refine ⟨(Finset.univ : Finset (Fin N)).powersetCard k \ W, ?_, ?_, ?_⟩
  · intro s hs
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hs).1).2
  · intro j hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  · have hW : W.card ≤ N := by
      calc W.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
        _ = N := by simp only [Finset.card_univ, Fintype.card_fin]
    calc
      N.choose k = ((Finset.univ : Finset (Fin N)).powersetCard k).card := by
        simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ ((Finset.univ : Finset (Fin N)).powersetCard k \ W).card + W.card :=
        Finset.card_le_card_sdiff_add_card
      _ ≤ ((Finset.univ : Finset (Fin N)).powersetCard k \ W).card + N :=
        Nat.add_le_add_left hW _

end OMA
