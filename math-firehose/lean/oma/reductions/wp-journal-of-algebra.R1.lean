import OMAStatements.S_wp_journal_of_algebra

/-!
Guralnick-Thompson conjecture on composition factors of genus systems — R1 Reduction

Source: https://en.wikipedia.org/wiki/Journal_of_Algebra
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

This reduction establishes unconditional group-theoretic and combinatorial foundations for
monodromy groups of genus-`g` branched coverings and splits the Guralnick-Thompson theorem into
its genus-zero core and positive-genus extension:
1. Composition-factor divisibility and factorial order bound:
   - `card_dvd_of_isCompositionFactor`: if `IsCompositionFactor S H`, then `Nat.card S ∣ Nat.card H`
     (proved via `Subgroup.index_eq_card` and `Subgroup.index_mul_card`).
   - `card_le_factorial_of_isCompositionFactor`: for any subgroup `H` of `Equiv.Perm (Fin n)`,
     every composition factor `S` of `H` satisfies `Nat.card S ≤ n.factorial` (hence `Nat.card S ≤ 24`
     for all degrees `n ≤ 4`).
2. Cycle-index bounds and small-branch-point eliminations (`r ≤ 2`):
   - `ind_pos_of_ne_one` and `ind_le_pred`: `1 ≤ ind σ` whenever `σ ≠ 1`, and `ind σ ≤ n - 1`
     for every `σ : Equiv.Perm (Fin n)`.
   - `not_isGenusSystem_one_branch`: no genus system can have `r = 1` branch point.
   - `not_nonabelian_compFactor_of_comm`: an abelian subgroup `H` has no nonabelian composition
     factor `S`.
   - `three_le_branches_of_nonabelian_factor`: `r = 0` gives trivial monodromy (`⊥`) and `r = 2`
     gives cyclic monodromy (`≤ Subgroup.zpowers (x 0)` since `x 0 * x 1 = 1`), both abelian;
     therefore every genus system with a nonabelian composition factor satisfies `3 ≤ r`.
3. Two-way genus split for `5 ≤ n` and `3 ≤ r` (glued via `max N₀ 24`):
   - `H1`: Genus `g = 0` monodromy composition factor theorem (Guralnick-Thompson 1990 /
     Frohardt-Magaard 2001).
   - `H2`: Positive-genus `1 ≤ g` monodromy composition factor theorem.
-/

namespace OMA.R_wp_journal_of_algebra_R1

open OMA.S_wp_journal_of_algebra

private lemma card_dvd_of_isCompositionFactor {G : Type} [Group G] {H : Subgroup G}
    {S : Type} [Group S] (hcf : IsCompositionFactor S H) :
    Nat.card S ∣ Nat.card H := by
  rcases hcf with ⟨K, L, _, hKH, _, _, ⟨e⟩⟩
  have hS_eq : Nat.card S = Nat.card (K ⧸ L) :=
    (Nat.card_congr e.toEquiv).symm
  have hKL_dvd : Nat.card (K ⧸ L) ∣ Nat.card K :=
    ⟨Nat.card L, by rw [← L.index_eq_card, L.index_mul_card]⟩
  let eK : K ≃ K.subgroupOf H :=
    { toFun := fun y => ⟨⟨y.1, hKH y.2⟩, y.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hK_eq : Nat.card K = Nat.card (K.subgroupOf H) := Nat.card_congr eK
  have hKH_dvd : Nat.card (K.subgroupOf H) ∣ Nat.card H :=
    ⟨(K.subgroupOf H).index, by rw [mul_comm, (K.subgroupOf H).index_mul_card]⟩
  rw [hS_eq]
  exact dvd_trans hKL_dvd (hK_eq ▸ hKH_dvd)

private lemma card_le_factorial_of_isCompositionFactor {n : ℕ}
    {H : Subgroup (Equiv.Perm (Fin n))} {S : Type} [Group S]
    (hcf : IsCompositionFactor S H) :
    Nat.card S ≤ n.factorial := by
  have hdvd_H : Nat.card S ∣ Nat.card H := card_dvd_of_isCompositionFactor hcf
  have hdvd_perm : Nat.card H ∣ Nat.card (Equiv.Perm (Fin n)) :=
    ⟨H.index, by rw [mul_comm, H.index_mul_card]⟩
  have hcard_perm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hdvd_fact : Nat.card S ∣ n.factorial := hcard_perm ▸ dvd_trans hdvd_H hdvd_perm
  exact Nat.le_of_dvd (Nat.factorial_pos n) hdvd_fact

private lemma card_le_twenty_four_of_le_four {n : ℕ} (hn : n ≤ 4)
    {H : Subgroup (Equiv.Perm (Fin n))} {S : Type} [Group S]
    (hcf : IsCompositionFactor S H) :
    Nat.card S ≤ 24 := by
  have hle : Nat.card S ≤ n.factorial := card_le_factorial_of_isCompositionFactor hcf
  have hfact : n.factorial ≤ 24 := by
    interval_cases n <;> decide
  exact le_trans hle hfact

private lemma multiset_card_le_sum {t : Multiset ℕ} (ht : ∀ k ∈ t, 1 ≤ k) :
    Multiset.card t ≤ t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 1 ≤ a := ht a (Multiset.mem_cons_self a s)
    have hs : Multiset.card s ≤ s.sum :=
      ih (fun k hk => ht k (Multiset.mem_cons_of_mem hk))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma ind_pos_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    1 ≤ ind σ := by
  have hne0 : σ.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp hσ
  rcases Multiset.exists_mem_of_ne_zero hne0 with ⟨m, hm⟩
  rcases Multiset.exists_cons_of_mem hm with ⟨s, hct⟩
  have hm2 : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
  have hs_ge1 : ∀ k ∈ s, 1 ≤ k := by
    intro k hk
    have hk_mem : k ∈ σ.cycleType := by
      rw [hct]
      exact Multiset.mem_cons_of_mem hk
    exact le_trans (by decide : 1 ≤ 2) (Equiv.Perm.two_le_of_mem_cycleType hk_mem)
  have hs_sum : Multiset.card s ≤ s.sum := multiset_card_le_sum hs_ge1
  unfold ind
  rw [hct, Multiset.sum_cons, Multiset.card_cons]
  omega

private lemma ind_le_pred {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ind σ ≤ n - 1 := by
  by_cases hσ : σ = 1
  · unfold ind
    rw [Equiv.Perm.cycleType_eq_zero.mpr hσ]
    simp
  · have hne0 : σ.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp hσ
    rcases Multiset.exists_mem_of_ne_zero hne0 with ⟨m, hm⟩
    rcases Multiset.exists_cons_of_mem hm with ⟨s, hct⟩
    have hsum_le : σ.cycleType.sum ≤ n := by
      simpa [Fintype.card_fin] using σ.sum_cycleType_le
    have hcard_pos : 1 ≤ Multiset.card σ.cycleType := by
      rw [hct, Multiset.card_cons]
      omega
    unfold ind
    omega

private lemma not_isGenusSystem_one_branch (g n : ℕ) (x : Fin 1 → Equiv.Perm (Fin n)) :
    ¬ IsGenusSystem g n 1 x := by
  rintro ⟨hne1, hprod, _, _⟩
  have hx0 : (List.ofFn x).prod = x 0 := by simp
  rw [hx0] at hprod
  exact hne1 0 hprod

private lemma not_nonabelian_equiv_quotient {G : Type} [Group G] {H : Subgroup G}
    {K : Subgroup G} {L : Subgroup K} [L.Normal] (hKH : K ≤ H)
    (hcomm : ∀ u v : G, u ∈ H → v ∈ H → u * v = v * u)
    {S : Type} [Group S] (e : (K ⧸ L) ≃* S) (hnonab : ∃ a b : S, a * b ≠ b * a) :
    False := by
  rcases hnonab with ⟨a, b, hab⟩
  rcases QuotientGroup.mk_surjective (e.symm a) with ⟨k₁, hk₁⟩
  rcases QuotientGroup.mk_surjective (e.symm b) with ⟨k₂, hk₂⟩
  have hk_comm : k₁ * k₂ = k₂ * k₁ :=
    Subtype.ext (hcomm k₁.1 k₂.1 (hKH k₁.2) (hKH k₂.2))
  have hq_comm : e.symm a * e.symm b = e.symm b * e.symm a := by
    rw [← hk₁, ← hk₂, ← QuotientGroup.mk_mul, hk_comm, QuotientGroup.mk_mul]
  have hs_comm : a * b = b * a := by
    calc a * b = e (e.symm a) * e (e.symm b) := by simp
      _ = e (e.symm a * e.symm b) := (map_mul e _ _).symm
      _ = e (e.symm b * e.symm a) := by rw [hq_comm]
      _ = e (e.symm b) * e (e.symm a) := map_mul e _ _
      _ = b * a := by simp
  exact hab hs_comm

private lemma not_nonabelian_compFactor_of_comm {G : Type} [Group G] {H : Subgroup G}
    (hcomm : ∀ u v : G, u ∈ H → v ∈ H → u * v = v * u)
    {S : Type} [Group S] (hnonab : ∃ a b : S, a * b ≠ b * a)
    (hcf : IsCompositionFactor S H) : False := by
  rcases hcf with ⟨K, L, hL_norm, hKH, _, _, ⟨e⟩⟩
  exact @not_nonabelian_equiv_quotient G _ H K L hL_norm hKH hcomm S _ e hnonab

private lemma three_le_branches_of_nonabelian_factor {g n r : ℕ}
    {x : Fin r → Equiv.Perm (Fin n)} (hgen : IsGenusSystem g n r x)
    {S : Type} [Group S] (hnonab : ∃ a b : S, a * b ≠ b * a)
    (hcf : IsCompositionFactor S (Subgroup.closure (Set.range x))) :
    3 ≤ r := by
  by_contra hlt
  have hle : r ≤ 2 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  interval_cases r
  · have hbot : Subgroup.closure (Set.range x) = ⊥ := by simp
    refine not_nonabelian_compFactor_of_comm ?_ hnonab hcf
    intro u v hu hv
    rw [hbot, Subgroup.mem_bot] at hu hv
    rw [hu, hv]
  · exact not_isGenusSystem_one_branch g n x hgen
  · rcases hgen with ⟨_, hprod, _, _⟩
    have hmul : x 0 * x 1 = 1 := by
      simpa [List.ofFn_succ] using hprod
    have hx1 : x 1 = (x 0)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hle_zpow : Subgroup.closure (Set.range x) ≤ Subgroup.zpowers (x 0) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Subgroup.mem_zpowers (x 0)
      · change x 1 ∈ (Subgroup.zpowers (x 0) : Set (Equiv.Perm (Fin n)))
        rw [hx1]
        exact inv_mem (Subgroup.mem_zpowers (x 0))
    refine not_nonabelian_compFactor_of_comm ?_ hnonab hcf
    intro u v hu hv
    rcases Subgroup.mem_zpowers_iff.mp (hle_zpow hu) with ⟨k, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp (hle_zpow hv) with ⟨m, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]

/-- Genus `g = 0` Guralnick-Thompson monodromy composition factor theorem for non-trivial degrees
`5 ≤ n` and `3 ≤ r` branch points (Guralnick-Thompson, J. Algebra 131, 1990; Frohardt-Magaard,
Annals of Math. 154, 2001). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (n r : ℕ), 5 ≤ n → 3 ≤ r →
    ∀ x : Fin r → Equiv.Perm (Fin n), IsGenusSystem 0 n r x →
    ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
      (∃ a b : S, a * b ≠ b * a) → (∀ m : ℕ, IsEmpty (S ≃* alternatingGroup (Fin m))) →
      IsCompositionFactor S (Subgroup.closure (Set.range x)) → Nat.card S ≤ N

/-- Positive-genus `1 ≤ g` Guralnick-Thompson monodromy composition factor theorem for non-trivial
degrees `5 ≤ n` and `3 ≤ r` branch points. -/
def H2 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ N : ℕ, ∀ (n r : ℕ), 5 ≤ n → 3 ≤ r →
    ∀ x : Fin r → Equiv.Perm (Fin n), IsGenusSystem g n r x →
    ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
      (∃ a b : S, a * b ≠ b * a) → (∀ m : ℕ, IsEmpty (S ≃* alternatingGroup (Fin m))) →
      IsCompositionFactor S (Subgroup.closure (Set.range x)) → Nat.card S ≤ N

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_journal_of_algebra.main := by
  intro h1 h2 g
  have hex : ∃ N₀ : ℕ, ∀ (n r : ℕ), 5 ≤ n → 3 ≤ r →
      ∀ x : Fin r → Equiv.Perm (Fin n), IsGenusSystem g n r x →
      ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
        (∃ a b : S, a * b ≠ b * a) → (∀ m : ℕ, IsEmpty (S ≃* alternatingGroup (Fin m))) →
        IsCompositionFactor S (Subgroup.closure (Set.range x)) → Nat.card S ≤ N₀ := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact h1
    · exact h2 g hg
  rcases hex with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 24, ?_⟩
  intro n r x hgen S _ _ hS_simp hS_nonab hS_alt hS_cf
  have hr3 : 3 ≤ r := three_le_branches_of_nonabelian_factor hgen hS_nonab hS_cf
  by_cases hn : 5 ≤ n
  · exact le_trans (hN₀ n r hn hr3 x hgen S hS_simp hS_nonab hS_alt hS_cf) (le_max_left _ _)
  · have hn4 : n ≤ 4 := Nat.lt_succ_iff.mp (not_le.mp hn)
    exact le_trans (card_le_twenty_four_of_le_four hn4 hS_cf) (le_max_right _ _)

end OMA.R_wp_journal_of_algebra_R1
