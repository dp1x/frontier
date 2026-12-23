import Solution.MacMahon.Basic

open scoped BigOperators
open Finset

namespace MacMahon

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Indicator of a finite set as a finitely supported function -/

/-- The indicator function of `S` as a finitely supported natural-valued function. -/
def one (S : Finset V) : V →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

omit [Fintype V] in
@[simp] lemma one_apply (S : Finset V) (i : V) : one S i = if i ∈ S then 1 else 0 := by
  classical
  simp [one, Finsupp.single_apply]

omit [Fintype V] in
lemma one_le_iff (S : Finset V) (m : V →₀ ℕ) : one S ≤ m ↔ S ⊆ m.support := by
  rw [Finsupp.le_def]
  constructor
  · intro h i hi
    have h1 : (1 : ℕ) ≤ m i := by
      have := h i
      rwa [one_apply, ite_eq_left hi] at this
    exact Finsupp.mem_support_iff.mpr (by omega)
  · intro h i
    rw [one_apply]
    split_ifs with hi
    · have := Finsupp.mem_support_iff.mp (h hi)
      omega
    · exact Nat.zero_le _

/-! ## Cycles of a self-map

For a self-map `τ` of a finite type we build a single cycle `C` (a nonempty `Finset`
invariant under `τ` and cyclically permuted by it), together with a list enumerating it. -/

section Cycle

variable {T : Type*} [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
/-- Some positive iterate of `τ` fixes some point (pigeonhole on the orbit). -/
lemma exists_periodic (τ : T → T) (hT : Nonempty T) :
    ∃ b : T, ∃ p : ℕ, 0 < p ∧ τ^[p] b = b := by
  obtain ⟨a⟩ := hT
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (Fintype.card T + 1)) (t := Finset.univ)
      (f := fun k => τ^[k] a) (by simp) (by intro k _; exact Finset.mem_univ _)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨τ^[i] a, j - i, by omega, ?_⟩
    rw [show j = (j - i) + i by omega, Function.iterate_add_apply] at heq
    exact heq.symm
  · refine ⟨τ^[j] a, i - j, by omega, ?_⟩
    rw [show i = (i - j) + j by omega, Function.iterate_add_apply] at heq
    exact heq

/-- The minimal period of `b` under `τ`. -/
def period (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) : ℕ := Nat.find h

omit [Fintype T] in
lemma period_pos (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) : 0 < period τ b h :=
  (Nat.find_spec h).1

omit [Fintype T] in
lemma iterate_period (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    τ^[period τ b h] b = b :=
  (Nat.find_spec h).2

omit [Fintype T] in
lemma period_min (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) {q : ℕ}
    (hq : 0 < q) (hq' : τ^[q] b = b) : period τ b h ≤ q :=
  Nat.find_min' h ⟨hq, hq'⟩

omit [Fintype T] in
lemma iterate_period_mul (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) (k : ℕ) :
    τ^[period τ b h * k] b = b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, iterate_period, ih]

lemma period_dvd (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) {q : ℕ}
    (hq : τ^[q] b = b) : period τ b h ∣ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · exact dvd_zero _
  · by_contra hdvd
    have hmodpos : 0 < q % period τ b h := by
      rcases Nat.eq_zero_or_pos (q % period τ b h) with h0 | h0
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hdvd
      · exact h0
    have hmod : τ^[q % period τ b h] b = b := by
      have h1 : τ^[q % period τ b h + period τ b h * (q / period τ b h)] b = b := by
        rw [Nat.mod_add_div, hq]
      rwa [Function.iterate_add_apply, iterate_period_mul] at h1
    have h2 := period_min τ b h hmodpos hmod
    have h3 := Nat.mod_lt q (period_pos τ b h)
    omega

omit [Fintype T] in
lemma iterate_ne_of_lt (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) {r s : ℕ}
    (_hr : r < period τ b h) (hs : s < period τ b h) (hrs : r < s) :
    τ^[r] b ≠ τ^[s] b := by
  intro h'
  have hpos : 0 < period τ b h - s + r := by omega
  have hlt : period τ b h - s + r < period τ b h := by omega
  have hfix : τ^[period τ b h - s + r] b = b := by
    rw [Function.iterate_add_apply, h', ← Function.iterate_add_apply,
      Nat.sub_add_cancel (le_of_lt hs), iterate_period]
  have := period_min τ b h hpos hfix
  omega

lemma iterate_injOn (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) {r s : ℕ}
    (hr : r < period τ b h) (hs : s < period τ b h) (h' : τ^[r] b = τ^[s] b) : r = s := by
  rcases lt_trichotomy r s with hrs | heq | hsr
  · exact absurd h' (iterate_ne_of_lt τ b h hr hs hrs)
  · exact heq
  · exact absurd h'.symm (iterate_ne_of_lt τ b h hs hr hsr)

lemma iterate_mod (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) (r : ℕ) :
    τ^[r] b = τ^[r % period τ b h] b := by
  conv_lhs => rw [← Nat.mod_add_div r (period τ b h)]
  rw [Function.iterate_add_apply, iterate_period_mul]

/-- The orbit of `b` as a list, in `τ`-order. -/
def orbitList (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) : List T :=
  (List.range (period τ b h)).map fun r => τ^[r] b

omit [Fintype T] in
lemma orbitList_length (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    (orbitList τ b h).length = period τ b h := by
  simp [orbitList]

omit [Fintype T] in
lemma orbitList_getElem (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) (r : ℕ)
    (hr : r < period τ b h) :
    (orbitList τ b h)[r]'(by rwa [orbitList_length]) = τ^[r] b := by
  simp only [orbitList, List.getElem_map, List.getElem_range]

lemma orbitList_nodup (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    (orbitList τ b h).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.1 < period τ b h := by rw [← orbitList_length]; exact i.2
  have hj : j.1 < period τ b h := by rw [← orbitList_length]; exact j.2
  apply Fin.ext
  apply iterate_injOn τ b h hi hj
  rw [← orbitList_getElem τ b h i.1 hi, ← orbitList_getElem τ b h j.1 hj]
  exact hij

omit [Fintype T] in
lemma mem_orbitList (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) (r : ℕ)
    (hr : r < period τ b h) : τ^[r] b ∈ orbitList τ b h := by
  rw [orbitList]
  exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩

/-- The permutation of `S` induced by `τ`, when `τ` maps `S` onto itself. -/
def permOf (τ : T → T) (S : Finset T) (hS : S.image τ = S) : Equiv.Perm S :=
  Equiv.ofBijective (fun x : S => (⟨τ x, by
      have : τ x ∈ S.image τ := Finset.mem_image_of_mem τ x.2
      rwa [hS] at this⟩ : S)) (by
    have hsurj : Function.Surjective (fun x : S => (⟨τ x, by
        have : τ x ∈ S.image τ := Finset.mem_image_of_mem τ x.2
        rwa [hS] at this⟩ : S)) := by
      intro y
      have hy : (y : T) ∈ S.image τ := by rw [hS]; exact y.2
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩)

lemma permOf_apply (τ : T → T) (S : Finset T) (hS : S.image τ = S) (x : S) :
    (permOf τ S hS x : T) = τ x := rfl

/-- The permutation of `S` induced by `τ`, extended by the identity to `T`. -/
def F (τ : T → T) (S : Finset T) (hS : S.image τ = S) : Equiv.Perm T :=
  Equiv.Perm.ofSubtype (permOf τ S hS)

lemma sign_F (τ : T → T) (S : Finset T) (hS : S.image τ = S) :
    Equiv.Perm.sign (F τ S hS) = Equiv.Perm.sign (permOf τ S hS) :=
  Equiv.Perm.sign_ofSubtype _

lemma F_apply_of_mem (τ : T → T) (S : Finset T) (hS : S.image τ = S) {x : T} (hx : x ∈ S) :
    F τ S hS x = τ x := by
  rw [F, Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => y ∈ S) (permOf τ S hS) hx]
  rfl

lemma F_apply_of_not_mem (τ : T → T) (S : Finset T) (hS : S.image τ = S) {x : T}
    (hx : x ∉ S) : F τ S hS x = x :=
  Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => y ∈ S) _ hx

lemma F_union_mul (τ : T → T) {S C : Finset T} (hS : S.image τ = S) (hC : C.image τ = C)
    (hd : ∀ x, x ∈ S → x ∈ C → False) :
    F τ (S ∪ C) (by rw [Finset.image_union, hS, hC]) = F τ S hS * F τ C hC := by
  ext x
  rw [Equiv.Perm.mul_apply]
  by_cases hxS : x ∈ S
  · have hxC : x ∉ C := fun hc => hd x hxS hc
    rw [F_apply_of_not_mem τ C hC hxC, F_apply_of_mem τ S hS hxS,
      F_apply_of_mem τ (S ∪ C) _ (Finset.mem_union_left _ hxS)]
  · by_cases hxC : x ∈ C
    · have hx' : τ x ∉ S := by
        intro hmem
        have hmemC : τ x ∈ C := by
          have : τ x ∈ C.image τ := Finset.mem_image_of_mem τ hxC
          rwa [hC] at this
        exact hd _ hmem hmemC
      rw [F_apply_of_mem τ C hC hxC, F_apply_of_not_mem τ S hS hx',
        F_apply_of_mem τ (S ∪ C) _ (Finset.mem_union_right _ hxC)]
    · rw [F_apply_of_not_mem τ C hC hxC, F_apply_of_not_mem τ S hS hxS,
        F_apply_of_not_mem τ (S ∪ C) _ (by simp [hxS, hxC])]

lemma sign_formPerm (l : List T) (hl : l.Nodup) :
    Equiv.Perm.sign l.formPerm = (-1 : ℤˣ) ^ (l.length - 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hxy : x ≠ y := by
        intro h
        subst h
        exact (List.nodup_cons.mp hl).1 (by simp)
      rw [List.formPerm_cons_cons, Equiv.Perm.sign_mul, ih hl.of_cons,
        Equiv.Perm.sign_swap hxy, ← pow_succ']
      congr 1

lemma image_toFinset_orbit (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    (orbitList τ b h).toFinset.image τ = (orbitList τ b h).toFinset := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < period τ b h := by rwa [orbitList_length] at hi
    rw [orbitList_getElem τ b h i hi']
    rw [show τ (τ^[i] b) = τ^[(i + 1) % period τ b h] b by
      rw [← Function.iterate_succ_apply' (f := τ) i b, Nat.succ_eq_add_one, iterate_mod]]
    exact mem_orbitList τ b h _ (Nat.mod_lt _ (period_pos τ b h))
  · intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < period τ b h := by rwa [orbitList_length] at hi
    rw [Finset.mem_image]
    by_cases h0 : i = 0
    · subst h0
      refine ⟨τ^[period τ b h - 1] b, ?_, ?_⟩
      · rw [List.mem_toFinset]
        exact mem_orbitList τ b h _ (by omega)
      · rw [← Function.iterate_succ_apply' (f := τ) (period τ b h - 1) b,
          Nat.succ_eq_add_one, Nat.sub_one_add_one (ne_of_gt (period_pos τ b h)), iterate_period,
          orbitList_getElem τ b h 0 (period_pos τ b h)]
        rfl
    · refine ⟨τ^[i - 1] b, ?_, ?_⟩
      · rw [List.mem_toFinset]
        exact mem_orbitList τ b h _ (by omega)
      · rw [orbitList_getElem τ b h i hi', ← Function.iterate_succ_apply' (f := τ) (i - 1) b,
          Nat.succ_eq_add_one, Nat.sub_one_add_one (by omega)]

lemma ofSubtype_permOf_orbit (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    F τ (orbitList τ b h).toFinset (image_toFinset_orbit τ b h) = (orbitList τ b h).formPerm := by
  ext x
  by_cases hx : x ∈ (orbitList τ b h).toFinset
  · rw [F_apply_of_mem τ _ _ hx]
    rw [List.mem_toFinset] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < period τ b h := by rwa [orbitList_length] at hi
    rw [List.formPerm_apply_getElem _ (orbitList_nodup τ b h) i hi]
    simp only [orbitList_length]
    rw [orbitList_getElem τ b h i hi', orbitList_getElem τ b h _ (Nat.mod_lt _ (period_pos τ b h))]
    rw [show τ (τ^[i] b) = τ^[(i + 1) % period τ b h] b by
      rw [← Function.iterate_succ_apply' (f := τ) i b, Nat.succ_eq_add_one, iterate_mod]]
  · rw [F_apply_of_not_mem τ _ _ hx]
    exact (List.formPerm_apply_of_notMem (by simpa using hx)).symm

lemma sign_orbit (τ : T → T) (b : T) (h : ∃ p, 0 < p ∧ τ^[p] b = b) :
    (-1 : ℤˣ) ^ (orbitList τ b h).toFinset.card *
        Equiv.Perm.sign (F τ (orbitList τ b h).toFinset (image_toFinset_orbit τ b h)) = -1 := by
  rw [ofSubtype_permOf_orbit τ b h, sign_formPerm _ (orbitList_nodup τ b h)]
  have hcard : (orbitList τ b h).toFinset.card = period τ b h := by
    rw [List.toFinset_card_of_nodup (orbitList_nodup τ b h), orbitList_length]
  rw [hcard, orbitList_length, ← pow_add]
  have h2 : (-1 : ℤˣ) ^ 2 = 1 := by decide
  rw [show period τ b h + (period τ b h - 1) = 2 * (period τ b h - 1) + 1 by
    have := period_pos τ b h; omega]
  rw [pow_add, pow_mul, h2, one_pow, one_mul, pow_one]

/-- Symmetric difference of finite sets. -/
def symmDiff (S C : Finset T) : Finset T := (S \ C) ∪ (C \ S)

omit [Fintype T] in
lemma mem_symmDiff {S C : Finset T} {x : T} :
    x ∈ symmDiff S C ↔ (x ∈ S ∧ x ∉ C) ∨ (x ∈ C ∧ x ∉ S) := by
  simp only [symmDiff, Finset.mem_union, Finset.mem_sdiff]

omit [Fintype T] in
lemma symmDiff_comm (S C : Finset T) : symmDiff S C = symmDiff C S := by
  ext x
  by_cases hx : x ∈ S <;> by_cases hc : x ∈ C <;> simp [mem_symmDiff, hx, hc]

omit [Fintype T] in
lemma symmDiff_symmDiff (S C : Finset T) : symmDiff (symmDiff S C) C = S := by
  ext x
  by_cases hx : x ∈ S <;> by_cases hc : x ∈ C <;> simp [mem_symmDiff, hx, hc]

omit [Fintype T] in
lemma symmDiff_eq_union_of_disjoint {S C : Finset T} (h : Disjoint S C) :
    symmDiff S C = S ∪ C := by
  ext x
  rw [mem_symmDiff, Finset.mem_union]
  by_cases hx : x ∈ S
  · have hxc : x ∉ C := fun hc => Finset.disjoint_left.mp h hx hc
    simp [hx, hxc]
  · by_cases hc : x ∈ C
    · simp [hx, hc]
    · simp [hx, hc]

omit [Fintype T] in
lemma symmDiff_eq_sdiff_of_subset {S C : Finset T} (h : C ⊆ S) :
    symmDiff S C = S \ C := by
  ext x
  rw [mem_symmDiff, Finset.mem_sdiff]
  by_cases hx : x ∈ S
  · by_cases hc : x ∈ C
    · simp [hx, hc]
    · simp [hx, hc]
  · have hc : x ∉ C := fun hc => hx (h hc)
    simp [hx, hc]

omit [Fintype T] in
lemma card_symmDiff_add (S C : Finset T) :
    (symmDiff S C).card + 2 * (S ∩ C).card = S.card + C.card := by
  have h1 : (S \ C).card + (S ∩ C).card = S.card := Finset.card_sdiff_add_card_inter S C
  have h2 : (C \ S).card + (S ∩ C).card = C.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter C S
  have h3 : (symmDiff S C).card = (S \ C).card + (C \ S).card := by
    rw [symmDiff, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_sdiff] at hx hy
    tauto
  omega

lemma negOnePow_eq_pow_mod_two (n : ℕ) : (-1 : ℤˣ) ^ n = (-1) ^ (n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  rw [pow_add, pow_mul]
  have h2 : (-1 : ℤˣ) ^ 2 = 1 := by decide
  rw [h2, one_pow, mul_one]

omit [Fintype T] in
lemma neg_one_pow_card_symmDiff (S C : Finset T) :
    (-1 : ℤˣ) ^ (symmDiff S C).card = (-1) ^ S.card * (-1) ^ C.card := by
  have h := card_symmDiff_add S C
  have hmod : (symmDiff S C).card % 2 = (S.card + C.card) % 2 := by
    conv_rhs => rw [← h]
    rw [Nat.add_mul_mod_self_left]
  rw [← pow_add]
  conv_rhs => rw [negOnePow_eq_pow_mod_two]
  rw [negOnePow_eq_pow_mod_two, hmod]

end Cycle

end

end MacMahon

