import OMAStatements.S_mo_483607

namespace OMA

theorem solution : type_of% @OMA.S_mo_483607.main := by
  intro z g
  exact ⟨z.im_pos, (g • z).im_pos⟩

end OMA
