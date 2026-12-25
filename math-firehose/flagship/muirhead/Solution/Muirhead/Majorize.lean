import Mathlib

open scoped BigOperators

noncomputable def symmMean {n : ℕ} (z p : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, z i ^ p (σ i)

def Majorizes {n : ℕ} (q p : Fin n → ℝ) : Prop :=
  ∃ (σp σq : Equiv.Perm (Fin n)),
    Antitone (p ∘ σp) ∧ Antitone (q ∘ σq) ∧
    (∀ k : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), q (σq i)) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), p (σp i))) ∧
    (∑ i : Fin n, q i = ∑ i : Fin n, p i)

def PermEq {n : ℕ} (q p : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), q = p ∘ σ

def prefixSum {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), u i

noncomputable def diffSet {n : ℕ} (q p : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i : Fin n => q i ≠ p i)

noncomputable def diffCount {n : ℕ} (q p : Fin n → ℝ) : ℕ :=
  (diffSet q p).card

lemma mem_diffSet {n : ℕ} (q p : Fin n → ℝ) (i : Fin n) :
    i ∈ diffSet q p ↔ q i ≠ p i := by
  classical
  simp [diffSet]

lemma prefixSum_zero {n : ℕ} (u : Fin n → ℝ) : prefixSum u 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_succ {n : ℕ} (u : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    prefixSum u (m + 1) = prefixSum u m + u ⟨m, hm⟩ := by
  classical
  unfold prefixSum
  have hset : Finset.univ.filter (fun i : Fin n => i.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n => i.val < m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases h : i.val < m
      · exact Or.inr h
      · left
        apply Fin.ext
        omega
    · rintro (h | h)
      · subst h
        simp
      · omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp [Finset.mem_filter]

lemma prefixSum_full {n : ℕ} (u : Fin n → ℝ) {m : ℕ} (hm : n ≤ m) :
    prefixSum u m = ∑ i : Fin n, u i := by
  classical
  unfold prefixSum
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => lt_of_lt_of_le i.isLt hm⟩

lemma prefixSum_sub_eq_sum {n : ℕ} (q p : Fin n → ℝ) (K : ℕ) :
    prefixSum p K - prefixSum q K =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < K), (p i - q i) := by
  unfold prefixSum
  rw [← Finset.sum_sub_distrib]

lemma sum_split_two {n : ℕ} (u : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    (∑ i : Fin n, u i) =
      (∑ i ∈ (Finset.univ.erase j).erase k, u i) + u j + u k := by
  rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)]
  have hk : k ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase j) u hk]
  ring

lemma sum_eq_sum_add_two {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    {j k : α} (hjk : j ≠ k) (hj : j ∈ S) (hk : k ∈ S) :
    (∑ x ∈ S, f x) =
      f j + f k + ∑ x ∈ (S.erase j).erase k, f x := by
  rw [← Finset.add_sum_erase S f hj]
  have hk' : k ∈ S.erase j := Finset.mem_erase.mpr ⟨hjk.symm, hk⟩
  rw [← Finset.add_sum_erase (S.erase j) f hk']
  ring

lemma prod_split_two {n : ℕ} (f : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    (∏ i : Fin n, f i) =
      (∏ i ∈ (Finset.univ.erase j).erase k, f i) * f j * f k := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  have hk : k ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) f hk]
  ring

lemma symmMean_eq_sum_apply {n : ℕ} (z p : Fin n → ℝ) :
    symmMean z p = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, z (σ i) ^ p i := by
  unfold symmMean
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ : Equiv.Perm (Fin n) => ∏ i : Fin n, z (σ i) ^ p i)]
  refine Finset.sum_congr rfl ?_
  intro σ _
  exact (Fintype.prod_equiv σ.symm
    (fun i : Fin n => z (σ.symm i) ^ p i)
    (fun j : Fin n => z j ^ p (σ j))
    (fun i => by simp)).symm

lemma symmMean_comp_perm {n : ℕ} (z p : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    symmMean z (p ∘ τ) = symmMean z p := by
  unfold symmMean
  change (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, z i ^ p (τ (σ i))) =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, z i ^ p (σ i)
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin n) => ∏ i : Fin n, z i ^ p (σ i))]
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp [Equiv.Perm.mul_apply]

lemma symmMean_const {n : ℕ} (p : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    symmMean (fun _ : Fin n => c) p =
      (Nat.factorial n : ℝ) * c ^ (∑ i : Fin n, p i) := by
  unfold symmMean
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (fun _ : Fin n => c) i ^ p (σ i)) =
        c ^ (∑ i : Fin n, p (σ i)) := by
    intro σ
    rw [Real.rpow_sum_of_pos hc (fun i : Fin n => p (σ i)) Finset.univ]
    rfl
  have hterm2 : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (fun _ : Fin n => c) i ^ p (σ i)) =
        c ^ (∑ i : Fin n, p i) := by
    intro σ
    rw [hterm σ, Equiv.sum_comp σ p]
  calc
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (fun _ : Fin n => c) i ^ p (σ i))
        = ∑ _σ : Equiv.Perm (Fin n), c ^ (∑ i : Fin n, p i) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            exact hterm2 σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c ^ (∑ i : Fin n, p i) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Nat.factorial n : ℝ) * c ^ (∑ i : Fin n, p i) := by
            rw [Fintype.card_perm, Fintype.card_fin]

lemma exists_antitone_perm {n : ℕ} (p : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (p ∘ σ) :=
  ⟨Tuple.sortDesc p, Tuple.antitone_sortDesc p⟩

lemma antitone_comp_perm_unique {n : ℕ} {p : Fin n → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : Antitone (p ∘ σ₁)) (h₂ : Antitone (p ∘ σ₂)) :
    p ∘ σ₁ = p ∘ σ₂ :=
  Tuple.unique_antitone h₁ h₂

lemma majorizes_refl {n : ℕ} (p : Fin n → ℝ) : Majorizes p p := by
  obtain ⟨σ, hσ⟩ := exists_antitone_perm p
  refine ⟨σ, σ, hσ, hσ, ?_, rfl⟩
  intro k
  exact le_rfl

lemma majorizes_comp_left {n : ℕ} {q p : Fin n → ℝ} (h : Majorizes q p)
    (τ : Equiv.Perm (Fin n)) : Majorizes (q ∘ τ) p := by
  rcases h with ⟨σp, σq, hp, hq, hpre, hsum⟩
  refine ⟨σp, τ.symm * σq, hp, ?_, ?_, ?_⟩
  · have hcomp : (q ∘ τ) ∘ (τ.symm * σq) = q ∘ σq := by
      funext i
      simp [Function.comp_apply, Equiv.Perm.mul_apply]
    rwa [hcomp]
  · intro k
    have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
        (q ∘ τ) ((τ.symm * σq) i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), q (σq i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [hsum_eq]
    exact hpre k
  · have hsum_eq : (∑ i : Fin n, (q ∘ τ) i) = ∑ i : Fin n, q i := by
      simpa [Function.comp_apply] using Equiv.sum_comp τ q
    rw [hsum_eq]
    exact hsum

lemma majorizes_comp_right {n : ℕ} {q p : Fin n → ℝ} (h : Majorizes q p)
    (τ : Equiv.Perm (Fin n)) : Majorizes q (p ∘ τ) := by
  rcases h with ⟨σp, σq, hp, hq, hpre, hsum⟩
  refine ⟨τ.symm * σp, σq, ?_, hq, ?_, ?_⟩
  · have hcomp : (p ∘ τ) ∘ (τ.symm * σp) = p ∘ σp := by
      funext i
      simp [Function.comp_apply, Equiv.Perm.mul_apply]
    rwa [hcomp]
  · intro k
    have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
        (p ∘ τ) ((τ.symm * σp) i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), p (σp i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [hsum_eq]
    exact hpre k
  · have hsum_eq : (∑ i : Fin n, (p ∘ τ) i) = ∑ i : Fin n, p i := by
      simpa [Function.comp_apply] using Equiv.sum_comp τ p
    rw [hsum_eq]
    exact hsum

lemma permEq_iff_sorted_eq {n : ℕ} {q p : Fin n → ℝ}
    (hq : Antitone q) (hp : Antitone p) : PermEq q p ↔ q = p := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hanti : Antitone (p ∘ σ) := by rwa [← hσ]
    have hp1 : Antitone (p ∘ (1 : Equiv.Perm (Fin n))) := by simpa using hp
    have heq := antitone_comp_perm_unique (p := p) (σ₁ := σ)
      (σ₂ := (1 : Equiv.Perm (Fin n))) hanti hp1
    calc
      q = p ∘ σ := hσ
      _ = p := by simpa using heq
  · rintro rfl
    exact ⟨1, by simp⟩

lemma permEq_comp_iff {n : ℕ} (q p : Fin n → ℝ)
    (σq σp : Equiv.Perm (Fin n)) :
    PermEq (q ∘ σq) (p ∘ σp) ↔ PermEq q p := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨σp * τ * σq⁻¹, ?_⟩
    calc
      q = (q ∘ σq) ∘ σq⁻¹ := by
            funext i
            simp [Function.comp_apply]
      _ = ((p ∘ σp) ∘ τ) ∘ σq⁻¹ := by rw [hτ]
      _ = p ∘ (σp * τ * σq⁻¹) := by
            funext i
            simp [Function.comp_apply, Equiv.Perm.mul_apply]
  · rintro ⟨τ, hτ⟩
    refine ⟨σp⁻¹ * τ * σq, ?_⟩
    rw [hτ]
    funext i
    simp [Function.comp_apply, Equiv.Perm.mul_apply]

lemma eq_of_forall_le_of_sum_eq {n : ℕ} {q p : Fin n → ℝ}
    (hle : ∀ i, q i ≤ p i) (hsum : ∑ i, q i = ∑ i, p i) : q = p := by
  funext i
  have hzero : (∑ j : Fin n, (p j - q j)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ p j - q j :=
    fun j _ => sub_nonneg.mpr (hle j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
  linarith
