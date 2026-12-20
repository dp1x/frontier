import FormalConjectures.GreensOpenProblems.«14»

/-! A reduction by short periods for the two-colour van der Waerden number. -/

-- Credit: @bigdegenenergy.

namespace OMA.R_Green14_W_3_16_R3

open Set

/-- The upper bound for colourings invariant under a shift by some `p` from 1 to 79,
wherever the shift stays in the interval. -/
def H1 : Prop :=
  ∀ c : Icc (1 : ℕ) 238 → Fin 2,
    (∃ p : ℕ, 0 < p ∧ p ≤ 79 ∧
      ∀ x y : Icc (1 : ℕ) 238, y.val = x.val + p → c y = c x) →
    (∃ s : Finset (Icc (1 : ℕ) 238),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc (1 : ℕ) 238),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 16 ∧ ∀ x ∈ s, c x = 1)

/-- The upper bound for the remaining colourings. -/
def H2 : Prop :=
  ∀ c : Icc (1 : ℕ) 238 → Fin 2,
    (¬ ∃ p : ℕ, 0 < p ∧ p ≤ 79 ∧
      ∀ x y : Icc (1 : ℕ) 238, y.val = x.val + p → c y = c x) →
    (∃ s : Finset (Icc (1 : ℕ) 238),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc (1 : ℕ) 238),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 16 ∧ ∀ x ∈ s, c x = 1)

/-- A colouring witnessing failure of the guarantee at 237. -/
def H3 : Prop :=
  ∃ c : Icc (1 : ℕ) 237 → Fin 2,
    ¬ ((∃ s : Finset (Icc (1 : ℕ) 237),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc (1 : ℕ) 237),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 16 ∧ ∀ x ∈ s, c x = 1))

theorem progression_finset {N k a d : ℕ} (hd : 0 < d)
    (hb : ∀ i : Fin k, a + i.val * d ∈ Icc (1 : ℕ) N)
    (c : Icc (1 : ℕ) N → Fin 2) (b : Fin 2)
    (hc : ∀ i : Fin k, c ⟨a + i.val * d, hb i⟩ = b) :
    ∃ s : Finset (Icc (1 : ℕ) N),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength (k : ℕ∞) ∧ ∀ x ∈ s, c x = b := by
  let f : Fin k → ℕ := fun i => a + i.val * d
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    change a + i.val * d = a + j.val * d at hij
    exact (Nat.mul_left_inj (Nat.ne_of_gt hd)).mp (Nat.add_left_cancel hij)
  let e : Fin k ↪ Icc (1 : ℕ) N :=
    ⟨fun i => ⟨f i, hb i⟩, fun _ _ h => hf (congrArg Subtype.val h)⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · have he : ({(x : ℕ) | x ∈ Finset.univ.map e} : Set ℕ) = range f := by
      ext x
      change (∃ y, y ∈ Finset.univ.map e ∧ (y : ℕ) = x) ↔ ∃ i, f i = x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
    rw [he]
    refine ⟨a, d, ?_, ?_⟩
    · rw [← ENat.card_congr (Equiv.ofInjective f hf)]
      simp
    · ext x
      change (∃ i, f i = x) ↔ ∃ n : ℕ, ∃ _ : (n : ℕ∞) < (k : ℕ∞), a + n • d = x
      simp only [ENat.natCast_lt_natCast, nsmul_eq_mul]
      exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hc i

/-- The least red point lies in the first period: otherwise subtracting the period
produces an earlier red point. Two forward shifts then fit inside the interval. -/
theorem periodic_case : H1 := by
  intro c ⟨p, hp, h79, hperiod⟩
  by_cases hred : ∃ n : ℕ, ∃ x : Icc (1 : ℕ) 238, x.val = n ∧ c x = 0
  · classical
    obtain ⟨x, hx, hcx⟩ := Nat.find_spec hred
    have hxle : x.val ≤ p := by
      by_contra! hpx
      have hx1 := x.property.1
      have hx238 := x.property.2
      let y : Icc (1 : ℕ) 238 := ⟨x.val - p, ⟨by omega, by omega⟩⟩
      have hy : x.val = y.val + p := by dsimp [y]; omega
      have hcy : c y = 0 := (hperiod y x hy).symm.trans hcx
      have hmin := Nat.find_min' hred (show ∃ z : Icc (1 : ℕ) 238,
        z.val = y.val ∧ c z = 0 from ⟨y, rfl, hcy⟩)
      change Nat.find hred ≤ x.val - p at hmin
      omega
    have hbounds (i : Fin 3) : x.val + i.val * p ∈ Icc (1 : ℕ) 238 := by
      have hi := i.isLt
      have hx1 := x.property.1
      change 1 ≤ x.val + i.val * p ∧ x.val + i.val * p ≤ 238
      interval_cases i.val <;> simp [Nat.succ_mul] <;> omega
    let pt (i : Fin 3) : Icc (1 : ℕ) 238 := ⟨x.val + i.val * p, hbounds i⟩
    have h0 : pt 0 = x := by apply Subtype.ext; simp [pt]
    have h01 : (pt 1).val = (pt 0).val + p := by norm_num [pt]
    have h12 : (pt 2).val = (pt 1).val + p := by norm_num [pt]; omega
    have hc0 : c (pt 0) = 0 := h0 ▸ hcx
    have hc1 : c (pt 1) = 0 := (hperiod _ _ h01).trans hc0
    have hc2 : c (pt 2) = 0 := (hperiod _ _ h12).trans hc1
    left
    have hmono (i : Fin 3) : c (pt i) = 0 := by
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    simpa using progression_finset hp hbounds c 0 hmono
  · right
    have hb (i : Fin 16) : 1 + i.val * 1 ∈ Icc (1 : ℕ) 238 := by
      have hi := i.isLt
      change 1 ≤ 1 + i.val * 1 ∧ 1 + i.val * 1 ≤ 238
      omega
    have hblue (x : Icc (1 : ℕ) 238) : c x = 1 := by
      have hn : c x ≠ 0 := fun h => hred ⟨x.val, x, rfl, h⟩
      apply Fin.ext
      have hv := (c x).isLt
      have hn' : (c x).val ≠ 0 := fun he => hn (Fin.ext he)
      change (c x).val = 1
      omega
    simpa using progression_finset (by decide : 0 < (1 : ℕ)) hb c 1 (fun i => hblue _)

private theorem guarantee_mono {M N : ℕ} (hle : M ≤ N)
    (hM : M ∈ Green14.mixedMonoAPGuaranteeSet 3 16) :
    N ∈ Green14.mixedMonoAPGuaranteeSet 3 16 := by
  let e : Icc (1 : ℕ) M ↪ Icc (1 : ℕ) N :=
    ⟨fun x => ⟨x.val, ⟨x.property.1, x.property.2.trans hle⟩⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : Icc (1 : ℕ) N => z.val) h)⟩
  intro c
  have transfer (l : ℕ∞) (b : Fin 2) (s : Finset (Icc (1 : ℕ) M))
      (hap : ({(x : ℕ) | x ∈ s}).IsAPOfLength l)
      (hc : ∀ x ∈ s, c (e x) = b) :
      ∃ t : Finset (Icc (1 : ℕ) N),
        ({(x : ℕ) | x ∈ t}).IsAPOfLength l ∧ ∀ x ∈ t, c x = b := by
    refine ⟨s.map e, ?_, ?_⟩
    · have he : ({(x : ℕ) | x ∈ s.map e} : Set ℕ) = {(x : ℕ) | x ∈ s} := by
        ext x
        change (∃ y, y ∈ s.map e ∧ (y : ℕ) = x) ↔ ∃ z, z ∈ s ∧ (z : ℕ) = x
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
          exact ⟨z, hz, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨e z, Finset.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩
      rwa [he]
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      exact hc z hz
  rcases hM (fun x => c (e x)) with ⟨s, hap, hc⟩ | ⟨s, hap, hc⟩
  · exact Or.inl (transfer _ _ s hap hc)
  · exact Or.inr (transfer _ _ s hap hc)

/-- The period split gives the guarantee at 238. Monotonicity propagates any
smaller guarantee to 237, contradicting the avoiding colouring. -/
theorem main : H1 → H2 → H3 → type_of% @Green14.W_3_16 := by
  intro h1 h2 h3
  have h238 : 238 ∈ Green14.mixedMonoAPGuaranteeSet 3 16 := by
    intro c
    by_cases hp : ∃ p : ℕ, 0 < p ∧ p ≤ 79 ∧
      ∀ x y : Icc (1 : ℕ) 238, y.val = x.val + p → c y = c x
    · exact h1 c hp
    · exact h2 c hp
  have h237 : 237 ∉ Green14.mixedMonoAPGuaranteeSet 3 16 := by
    intro hg
    obtain ⟨c, hc⟩ := h3
    exact hc (hg c)
  change sInf (Green14.mixedMonoAPGuaranteeSet 3 16) = 238
  apply le_antisymm (Nat.sInf_le h238)
  by_contra! hlt
  exact h237 (guarantee_mono (by omega) (Nat.sInf_mem ⟨238, h238⟩))

end OMA.R_Green14_W_3_16_R3
