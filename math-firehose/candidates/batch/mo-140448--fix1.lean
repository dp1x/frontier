import OMAStatements.S_mo_140448

namespace OMA

theorem solution : type_of% @OMA.S_mo_140448.main := by
  intro p hp
  have hd : Polynomial.derivative p ≠ 0 := by simpa using hp
  simpa [Polynomial.IsRoot, Polynomial.mem_roots hd] using
    (Multiset.finite_toSet (Polynomial.derivative p).roots)

end OMA
