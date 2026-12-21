import OMAReductions.R_mo_46444_R2

-- Reduction mo-46444.R2.H3.R1 of step mo-46444.R2.H3
-- Credit: @para1lel
--
-- Target (`OMA.R_mo_46444_R2.H3`): no prime power `n = p ^ k` with `k >= 3` satisfies
-- `gnu(p ^ k) = p ^ k` (where `HasGnu n k` means there are exactly `k` isomorphism classes
-- of groups of order `n`).
--
-- What this reduction PROVES unconditionally:
--   1. All prime cubes `k = 3` (all primes `p`): `Cube.not_hasGnu_prime_cube` classifies abelian
--      groups of order `p ^ 3` into 3 models and shows every nonabelian group of order `p ^ 3`
--      satisfies a canonical presentation `HasCubePres p a b H` with `(a, b)` normalized to
--      `(0, 0)` or `(1, 0)` for odd `p` (and at most 4 pairs for `p = 2`), yielding an
--      injection into `Fin 7`, hence `gnu(p ^ 3) <= 7 < 8 <= p ^ 3`.
--   2. All `k >= 8` (all primes `p`) and `(p = 2, k = 7)`: `Higman.not_hasGnu_of_eight_le`
--      and `Higman.not_hasGnu_two_pow_seven` formalize Higman's 1960 Grassmannian lower bound
--      via central quotients `QGrp p d U` of the free class-2 exponent-`p ^ 2` group `FGrp p d`
--      with `d = k - 3` and codimension `r = 3`. Any isomorphism `QGrp p d U1 ≃* QGrp p d U2`
--      induces `M` in `GL_d(F_p)` with `U1 = U2.comap (psiMap p d M.1)`, so pigeonhole against
--      `|Gr(m - 3, m)| = |Gr(3, m)| > p ^ k * |GL_d(F_p)|` yields `gnu(p ^ k) > p ^ k`.
--
-- Remaining finite-exponent hypotheses (each strictly weaker than `OMA.R_mo_46444_R2.H3`,
-- pairwise disjoint, and settled by classical classifications of finite `p`-groups):
--   H1: `k = 4`, all primes `p` (Hoelder 1893: `gnu(2 ^ 4) = 14 < 16`, `gnu(p ^ 4) = 15 < p ^ 4`).
--   H2: `k = 5`, all primes `p` (Bagnera 1898 / Bender 1927: `gnu(2 ^ 5) = 51 > 32`,
--       `gnu(3 ^ 5) = 67 < 243`, `gnu(p ^ 5) = 2p + 61 + 2*gcd(p-1,3) + gcd(p-1,4) < p ^ 5`).
--   H3: `k = 6` (all primes `p`) and `k = 7` (odd primes `p >= 3`) (James 1980;
--       O'Brien-Vaughan-Lee 2005).

namespace OMA.R_mo_46444_R2_H3_R1.Cube

open Subgroup

/-! ### Helper lemmas -/

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private lemma pow_mul_inv_pow_eq_one {G : Type*} [Group G] (z : G) (n : ℕ) :
    z ^ n * z⁻¹ ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc z, mul_inv_cancel, one_mul, ih]

/-! ### Part 1: Abelian groups of order `p ^ 3` -/

private lemma abelian_elem_order_p {p : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (hcard : Nat.card H = p ^ 3)
    (hcomm : ∀ x y : H, x * y = y * x)
    (hexp : ∀ g : H, g ^ p = 1) :
    Nonempty (H ≃* Multiplicative (Fin 3 → ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.out.ne_zero)
  let _ : CommGroup H := { ‹Group H› with mul_comm := hcomm }
  have hp_nsmul : ∀ (x : Additive H), p • x = 0 := fun x => hexp (Additive.toMul x)
  have hmod_nsmul : ∀ (m : ℕ) (x : Additive H), m • x = (m % p) • x := by
    intro m x
    have hdiv := Nat.div_add_mod m p
    conv_lhs => rw [← hdiv, add_nsmul, mul_nsmul', hp_nsmul, zero_add]
  let _ : Module (ZMod p) (Additive H) :=
    { smul := fun c x => c.val • x
      one_smul := fun x => by
        change (1 : ZMod p).val • x = x
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b x => by
        change (a * b).val • x = a.val • (b.val • x)
        rw [ZMod.val_mul, ← hmod_nsmul, mul_comm, mul_nsmul]
      smul_zero := fun a => smul_zero a.val
      smul_add := fun a x y => smul_add a.val x y
      add_smul := fun a b x => by
        change (a + b).val • x = a.val • x + b.val • x
        rw [ZMod.val_add, ← hmod_nsmul, add_nsmul]
      zero_smul := fun x => by
        change (0 : ZMod p).val • x = 0
        rw [ZMod.val_zero, zero_nsmul] }
  have hcard_add : Nat.card (Additive H) = p ^ 3 :=
    (Nat.card_congr Additive.toMul).trans hcard
  have hpow : p ^ Module.finrank (ZMod p) (Additive H) = p ^ 3 := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive H)
    rw [Nat.card_zmod, hcard_add] at h1
    exact h1.symm
  have hfr : Module.finrank (ZMod p) (Additive H) = Module.finrank (ZMod p) (Fin 3 → ZMod p) := by
    rw [Module.finrank_fin_fun]
    exact Nat.pow_right_injective hp.out.two_le hpow
  let eL : Additive H ≃ₗ[ZMod p] (Fin 3 → ZMod p) := LinearEquiv.ofFinrankEq _ _ hfr
  refine ⟨{
    toFun := fun x => Multiplicative.ofAdd (eL (Additive.ofMul x))
    invFun := fun y => Additive.toMul (eL.symm (Multiplicative.toAdd y))
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    map_mul' := fun x y => by
      change Multiplicative.ofAdd (eL (Additive.ofMul x + Additive.ofMul y)) = _
      rw [map_add, ofAdd_add] }⟩

private lemma classify_abelian_cube {p : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (hcard : Nat.card H = p ^ 3) (hcomm : ∀ x y : H, x * y = y * x) :
    Nonempty (H ≃* Multiplicative (ZMod (p ^ 3))) ∨
    Nonempty (H ≃* (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p))) ∨
    Nonempty (H ≃* Multiplicative (Fin 3 → ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.out.ne_zero)
  by_cases hcyc : IsCyclic H
  · exact Or.inl ⟨hcard ▸ (zmodCyclicMulEquiv hcyc).symm⟩
  · by_cases hexp : ∀ g : H, g ^ p = 1
    · exact Or.inr (Or.inr (abelian_elem_order_p hcard hcomm hexp))
    · right; left
      push Not at hexp
      obtain ⟨a, ha_ne⟩ := hexp
      have ha_dvd : orderOf a ∣ p ^ 3 := by
        rw [← hcard]; exact orderOf_dvd_natCard a
      obtain ⟨e, he3, ha_ord⟩ := (Nat.dvd_prime_pow hp.out).mp ha_dvd
      have he2 : e = 2 := by
        interval_cases e
        · rw [pow_zero] at ha_ord
          have ha1 : a = 1 := orderOf_eq_one_iff.mp ha_ord
          exact absurd (by simp [ha1]) ha_ne
        · rw [pow_one] at ha_ord
          exact absurd (by rw [← ha_ord, pow_orderOf_eq_one]) ha_ne
        · rfl
        · exfalso; apply hcyc
          rw [isCyclic_iff_exists_zpowers_eq_top]
          exact ⟨a, (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers a)).mp
            (by rw [Nat.card_zpowers, ha_ord, hcard])⟩
      rw [he2] at ha_ord
      let A : Subgroup H := Subgroup.zpowers a
      have hA_card : Nat.card A = p ^ 2 := by rw [Nat.card_zpowers, ha_ord]
      have hA_ne_top : A ≠ ⊤ := by
        intro htop
        have h1 : Nat.card A = Nat.card H := by
          rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
        rw [hA_card, hcard] at h1
        have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
        omega
      have hex_b : ∃ b : H, b ∉ A := by
        by_contra h
        push Not at h
        exact hA_ne_top (eq_top_iff.mpr fun x _ => h x)
      obtain ⟨b, hb⟩ := hex_b
      let _ : CommGroup H := { ‹Group H› with mul_comm := hcomm }
      have hQ_card : Nat.card (H ⧸ A) = p := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
        rw [hcard, hA_card] at hmul
        have hpos : 0 < p ^ 2 := pow_pos hp.out.pos 2
        exact Nat.eq_of_mul_eq_mul_right hpos (by rw [← hmul]; ring)
      have hbp_mem : b ^ p ∈ A := by
        have : Fintype (H ⧸ A) := Fintype.ofFinite _
        have hq : (QuotientGroup.mk b : H ⧸ A) ^ p = 1 := by
          rw [← hQ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rw [← QuotientGroup.mk_pow] at hq
        exact (QuotientGroup.eq_one_iff (b ^ p)).mp hq
      have hex_k : ∃ k : ℕ, a ^ k = b ^ p := by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hbp_mem
        let r := (m % (p ^ 2 : ℤ)).toNat
        have hp2_pos : (0 : ℤ) < (p ^ 2 : ℤ) := by exact_mod_cast pow_pos hp.out.pos 2
        have hr_nonneg : 0 ≤ m % (p ^ 2 : ℤ) := Int.emod_nonneg m hp2_pos.ne'
        have hm_eq : m = (p ^ 2 : ℤ) * (m / (p ^ 2 : ℤ)) + (r : ℤ) := by
          have h1 : (p ^ 2 : ℤ) * (m / (p ^ 2 : ℤ)) + m % (p ^ 2 : ℤ) = m :=
            Int.mul_ediv_add_emod m (p ^ 2 : ℤ)
          have h2 : (r : ℤ) = m % (p ^ 2 : ℤ) := Int.toNat_of_nonneg hr_nonneg
          linarith
        have hap2 : a ^ (p ^ 2 : ℤ) = 1 := by
          change a ^ ((p ^ 2 : ℕ) : ℤ) = 1
          rw [zpow_natCast, ← ha_ord, pow_orderOf_eq_one]
        refine ⟨r, ?_⟩
        rw [← hm, hm_eq, zpow_add, zpow_mul, hap2, one_zpow, one_mul, zpow_natCast]
      obtain ⟨k, hk⟩ := hex_k
      have hp_dvd_k : p ∣ k := by
        by_contra hnd
        have hbp_pow : (b ^ p) ^ p ≠ 1 := by
          rw [← hk, ← pow_mul]
          intro h1
          have hd : p ^ 2 ∣ k * p := ha_ord ▸ orderOf_dvd_of_pow_eq_one h1
          have hd' : p ∣ k := by
            have : p * p ∣ k * p := by simpa [sq] using hd
            exact (Nat.mul_dvd_mul_iff_right hp.out.pos).mp this
          exact hnd hd'
        have hb_pow2 : b ^ (p ^ 2) ≠ 1 := by
          simpa [sq, pow_mul] using hbp_pow
        have hb_dvd : orderOf b ∣ p ^ 3 := by rw [← hcard]; exact orderOf_dvd_natCard b
        obtain ⟨e', he'3, hb_ord⟩ := (Nat.dvd_prime_pow hp.out).mp hb_dvd
        have he'3_eq : e' = 3 := by
          interval_cases e'
          · rw [pow_zero] at hb_ord
            exact absurd (by rw [orderOf_eq_one_iff.mp hb_ord, one_pow]) hb_pow2
          · rw [pow_one] at hb_ord
            have : b ^ (p ^ 2) = (b ^ p) ^ p := by rw [← pow_mul, sq]
            rw [this, ← hb_ord, pow_orderOf_eq_one, one_pow] at hb_pow2
            exact False.elim (hb_pow2 rfl)
          · exact absurd (by rw [← hb_ord, pow_orderOf_eq_one]) hb_pow2
          · rfl
        rw [he'3_eq] at hb_ord
        apply hcyc
        rw [isCyclic_iff_exists_zpowers_eq_top]
        exact ⟨b, (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers b)).mp
          (by rw [Nat.card_zpowers, hb_ord, hcard])⟩
      obtain ⟨t, rfl⟩ := hp_dvd_k
      let b' : H := b * (a ^ t)⁻¹
      have hb'_not_mem : b' ∉ A := by
        intro hmem
        apply hb
        have : b = b' * a ^ t := by simp [b']
        rw [this]
        exact A.mul_mem hmem (Subgroup.pow_mem A (Subgroup.mem_zpowers a) t)
      have hb'_pow : b' ^ p = 1 := by
        dsimp [b']
        rw [mul_pow, ← hk, inv_pow, ← pow_mul, mul_comm t p, mul_inv_cancel]
      have ha_pow : a ^ (p ^ 2) = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
      have ha_mod : ∀ m : ℕ, a ^ m = a ^ (m % p ^ 2) := by
        intro m
        conv_lhs => rw [← Nat.div_add_mod m (p ^ 2), pow_add, pow_mul, ha_pow, one_pow, one_mul]
      have hb'_mod : ∀ m : ℕ, b' ^ m = b' ^ (m % p) := by
        intro m
        conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hb'_pow, one_pow, one_mul]
      let φ : (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)) →* H :=
        { toFun := fun uv =>
            a ^ (Multiplicative.toAdd uv.1).val * b' ^ (Multiplicative.toAdd uv.2).val
          map_one' := by simp
          map_mul' := fun u v => by
            change a ^ (Multiplicative.toAdd u.1 + Multiplicative.toAdd v.1).val *
                b' ^ (Multiplicative.toAdd u.2 + Multiplicative.toAdd v.2).val =
              (a ^ (Multiplicative.toAdd u.1).val * b' ^ (Multiplicative.toAdd u.2).val) *
              (a ^ (Multiplicative.toAdd v.1).val * b' ^ (Multiplicative.toAdd v.2).val)
            rw [ZMod.val_add, ZMod.val_add, ← ha_mod, ← hb'_mod, pow_add, pow_add]
            ac_rfl }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        rintro ⟨u, v⟩ huv
        change a ^ (Multiplicative.toAdd u).val * b' ^ (Multiplicative.toAdd v).val = 1 at huv
        have hv0 : (Multiplicative.toAdd v).val = 0 := by
          by_contra hv_ne
          let vz : ZMod p := Multiplicative.toAdd v
          have hvz_ne : vz ≠ 0 := fun h => hv_ne (by simp [vz, h])
          have hbv_mem : b' ^ vz.val ∈ A := by
            have heq : b' ^ vz.val = (a ^ (Multiplicative.toAdd u).val)⁻¹ :=
              eq_inv_of_mul_eq_one_right huv
            rw [heq]
            exact A.inv_mem (A.pow_mem (Subgroup.mem_zpowers a) _)
          let c : ℕ := (vz⁻¹).val
          have hcv : (c * vz.val) % p = 1 := by
            have hmul1 : vz⁻¹ * vz = 1 := inv_mul_cancel₀ hvz_ne
            have hval := congrArg ZMod.val hmul1
            rw [ZMod.val_mul, ZMod.val_one] at hval
            exact hval
          have hb'_eq : b' = (b' ^ vz.val) ^ c := by
            rw [← pow_mul, mul_comm, hb'_mod, hcv, pow_one]
          exact hb'_not_mem (hb'_eq ▸ A.pow_mem hbv_mem c)
        rw [hv0, pow_zero, mul_one] at huv
        have hu_dvd : p ^ 2 ∣ (Multiplicative.toAdd u).val := by
          have h1 := orderOf_dvd_of_pow_eq_one huv
          rwa [ha_ord] at h1
        have hu0 : (Multiplicative.toAdd u).val = 0 := by
          have hlt : (Multiplicative.toAdd u).val < p ^ 2 := ZMod.val_lt _
          by_contra hne
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hu_dvd
          omega
        ext
        · exact ZMod.val_injective (p ^ 2) (by simpa using hu0)
        · exact ZMod.val_injective p (by simpa using hv0)
      have hcard_dom : Nat.card (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)) = p ^ 3 := by
        rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod, Nat.card_zmod]
        ring
      have hφ_bij : Function.Bijective φ :=
        bijective_of_injective_of_natCard_eq hφ_inj (hcard_dom.trans hcard.symm)
      exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩

/-! ### Part 2: Nonabelian groups of order `p ^ 3` -/

private lemma abelian_of_quotient_center_cyclic {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ Subgroup.center G)) : ∀ x y : G, x * y = y * x := by
  obtain ⟨q, hq⟩ := hcyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hex : ∀ x : G, ∃ (m : ℤ) (z : G), z ∈ Subgroup.center G ∧ x = g ^ m * z := by
    intro x
    obtain ⟨m, hm⟩ := hq (QuotientGroup.mk x)
    have hz : (g ^ m)⁻¹ * x ∈ Subgroup.center G := by
      apply (QuotientGroup.eq_one_iff ((g ^ m)⁻¹ * x)).mp
      have hm' : (QuotientGroup.mk g : G ⧸ Subgroup.center G) ^ m = QuotientGroup.mk x := hm
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hm', inv_mul_cancel]
    exact ⟨m, (g ^ m)⁻¹ * x, hz, by simp⟩
  intro x y
  obtain ⟨m, z₁, hz₁, rfl⟩ := hex x
  obtain ⟨n, z₂, hz₂, rfl⟩ := hex y
  have h1 : z₁ * g ^ n = g ^ n * z₁ := (Subgroup.mem_center_iff.mp hz₁ (g ^ n)).symm
  have h2 : z₁ * z₂ = z₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ z₂).symm
  have h3 : z₂ * g ^ m = g ^ m * z₂ := (Subgroup.mem_center_iff.mp hz₂ (g ^ m)).symm
  have h4 : g ^ m * g ^ n = g ^ n * g ^ m := by rw [← zpow_add, add_comm, zpow_add]
  calc
    (g ^ m * z₁) * (g ^ n * z₂) = g ^ m * (z₁ * g ^ n) * z₂ := by group
    _ = (g ^ m * g ^ n) * (z₁ * z₂) := by rw [h1]; group
    _ = (g ^ n * g ^ m) * (z₂ * z₁) := by rw [h4, h2]
    _ = g ^ n * (g ^ m * z₂) * z₁ := by group
    _ = (g ^ n * z₂) * (g ^ m * z₁) := by rw [← h3]; group

private lemma comm_of_card_prime_sq {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 2) : ∀ x y : G, x * y = y * x := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.out.ne_zero)
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    have := hp.out.two_le; nlinarith
  have hnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hz_gt1 : 1 < Nat.card (Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hz_dvd : Nat.card (Subgroup.center G) ∣ p ^ 2 :=
    hcard ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  obtain ⟨e, he2, he⟩ := (Nat.dvd_prime_pow hp.out).mp hz_dvd
  interval_cases e
  · rw [pow_zero] at he; omega
  · rw [pow_one] at he
    have hq_card : Nat.card (G ⧸ Subgroup.center G) = p := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
      rw [hcard, he] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [← hmul]; ring)
    have hcyc : IsCyclic (G ⧸ Subgroup.center G) :=
      isCyclic_of_prime_card hq_card
    exact abelian_of_quotient_center_cyclic hcyc
  · have htop : Subgroup.center G = ⊤ :=
      (Subgroup.card_eq_iff_eq_top _).mp (by rw [he, hcard])
    intro x y
    exact (Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top x) y).symm

/-- Canonical presentation witness for a nonabelian group of order `p ^ 3`. -/
private def HasCubePres (p : ℕ) (a b : ZMod p) (H : Type) [Group H] : Prop :=
  ∃ x y z : H,
    z ∈ Subgroup.center H ∧
    orderOf z = p ∧
    x * y * x⁻¹ * y⁻¹ = z ∧
    x ^ p = z ^ a.val ∧
    y ^ p = z ^ b.val

private lemma central_comm_pow_right {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) (hxy : x * y * x⁻¹ * y⁻¹ = z) (n : ℕ) :
    x * y ^ n * x⁻¹ = y ^ n * z ^ n := by
  have h1 : x * y * x⁻¹ = y * z := by
    have := congrArg (· * y) hxy
    simp only [inv_mul_cancel_right] at this
    rw [this, (Subgroup.mem_center_iff.mp hz y).symm]
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      x * y ^ (n + 1) * x⁻¹ = (x * y ^ n * x⁻¹) * (x * y * x⁻¹) := by
        rw [pow_succ]; group
      _ = (y ^ n * z ^ n) * (y * z) := by rw [ih, h1]
      _ = y ^ n * (z ^ n * y) * z := by group
      _ = y ^ n * (y * z ^ n) * z := by
        rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz n) y).symm]
      _ = y ^ (n + 1) * z ^ (n + 1) := by rw [pow_succ, pow_succ]; group

private lemma central_comm_pow_left {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) (hxy : x * y * x⁻¹ * y⁻¹ = z) (m : ℕ) :
    y * x ^ m * y⁻¹ = x ^ m * z⁻¹ ^ m := by
  have hyx : y * x * y⁻¹ * x⁻¹ = z⁻¹ := by
    have : (x * y * x⁻¹ * y⁻¹)⁻¹ = z⁻¹ := congrArg Inv.inv hxy
    simpa [mul_assoc] using this
  exact central_comm_pow_right (Subgroup.inv_mem _ hz) hyx m

private lemma central_comm_pow_both {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) (hxy : x * y * x⁻¹ * y⁻¹ = z) (m n : ℕ) :
    y ^ n * x ^ m = x ^ m * y ^ n * z⁻¹ ^ (m * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : y * x ^ m = x ^ m * y * z⁻¹ ^ m := by
      have h := central_comm_pow_left hz hxy m
      have h' := congrArg (· * y) h
      simp only [inv_mul_cancel_right] at h'
      have hc := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (Subgroup.inv_mem _ hz) m) y).symm
      rw [h', mul_assoc, hc, ← mul_assoc]
    calc
      y ^ (n + 1) * x ^ m = y ^ n * (y * x ^ m) := by rw [pow_succ, mul_assoc]
      _ = (y ^ n * x ^ m) * y * z⁻¹ ^ m := by rw [h1]; group
      _ = (x ^ m * y ^ n * z⁻¹ ^ (m * n)) * y * z⁻¹ ^ m := by rw [ih]
      _ = x ^ m * y ^ n * (z⁻¹ ^ (m * n) * y) * z⁻¹ ^ m := by group
      _ = x ^ m * y ^ n * (y * z⁻¹ ^ (m * n)) * z⁻¹ ^ m := by
        rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (Subgroup.inv_mem _ hz) (m * n)) y).symm]
      _ = x ^ m * y ^ (n + 1) * z⁻¹ ^ (m * (n + 1)) := by
        rw [pow_succ, mul_add, mul_one, pow_add]; group

private lemma central_mul_pow {G : Type*} [Group G] {u v c : G}
    (hc : c ∈ Subgroup.center G) (huv : v * u * v⁻¹ * u⁻¹ = c) (n : ℕ) :
    (u * v) ^ n = u ^ n * v ^ n * c ^ (n.choose 2) := by
  have h1 : v * u = u * v * c := by
    have h'' : v * u = c * (u * v) := by rw [← huv]; group
    rw [h'', (Subgroup.mem_center_iff.mp hc (u * v)).symm]
  have hvu : ∀ k : ℕ, v ^ k * u = u * v ^ k * c ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      calc
        v ^ (k + 1) * u = v ^ k * (v * u) := by rw [pow_succ, mul_assoc]
        _ = (v ^ k * u) * v * c := by rw [h1]; group
        _ = (u * v ^ k * c ^ k) * v * c := by rw [ihk]
        _ = u * v ^ k * (c ^ k * v) * c := by group
        _ = u * v ^ k * (v * c ^ k) * c := by
          rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc k) v).symm]
        _ = u * v ^ (k + 1) * c ^ (k + 1) := by rw [pow_succ, pow_succ]; group
  induction n with
  | zero => simp
  | succ n ih =>
    have hc1 := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc (n.choose 2)) (u * v)).symm
    have hc2 := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc n) v).symm
    have hcomm_c : c ^ n * c ^ (n.choose 2) = c ^ (n.choose 2) * c ^ n := by
      rw [← pow_add, add_comm, pow_add]
    calc
      (u * v) ^ (n + 1) = (u * v) ^ n * (u * v) := pow_succ _ _
      _ = u ^ n * v ^ n * c ^ (n.choose 2) * (u * v) := by rw [ih]
      _ = u ^ n * v ^ n * (c ^ (n.choose 2) * (u * v)) := by group
      _ = u ^ n * v ^ n * ((u * v) * c ^ (n.choose 2)) := by rw [hc1]
      _ = u ^ n * (v ^ n * u) * v * c ^ (n.choose 2) := by group
      _ = u ^ n * (u * v ^ n * c ^ n) * v * c ^ (n.choose 2) := by rw [hvu n]
      _ = (u ^ n * u) * v ^ n * (c ^ n * v) * c ^ (n.choose 2) := by group
      _ = (u ^ n * u) * v ^ n * (v * c ^ n) * c ^ (n.choose 2) := by rw [hc2]
      _ = (u ^ n * u) * (v ^ n * v) * (c ^ n * c ^ (n.choose 2)) := by group
      _ = u ^ (n + 1) * v ^ (n + 1) * c ^ ((n + 1).choose 2) := by
        rw [hcomm_c, ← pow_succ, ← pow_succ, ← pow_add, Nat.choose_succ_succ,
          Nat.choose_one_right, add_comm (n.choose 2) n]

private lemma mulEquiv_of_hasCubePres {p : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (hc₁ : Nat.card H₁ = p ^ 3) (hc₂ : Nat.card H₂ = p ^ 3)
    (h₁ : HasCubePres p a b H₁) (h₂ : HasCubePres p a b H₂) :
    Nonempty (H₁ ≃* H₂) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H₁ := Nat.finite_of_card_ne_zero (by rw [hc₁]; exact pow_ne_zero 3 hp.out.ne_zero)
  have : Finite H₂ := Nat.finite_of_card_ne_zero (by rw [hc₂]; exact pow_ne_zero 3 hp.out.ne_zero)
  obtain ⟨x₁, y₁, z₁, hz₁, hoz₁, hcomm₁, hxp₁, hyp₁⟩ := h₁
  obtain ⟨x₂, y₂, z₂, hz₂, hoz₂, hcomm₂, hxp₂, hyp₂⟩ := h₂
  let mul3 : (Fin p × Fin p × Fin p) → (Fin p × Fin p × Fin p) → (Fin p × Fin p × Fin p) :=
    fun t₁ t₂ =>
      let i := t₁.1.val; let j := t₁.2.1.val; let k := t₁.2.2.val
      let i' := t₂.1.val; let j' := t₂.2.1.val; let k' := t₂.2.2.val
      let qi := (i + i') / p; let ri := (i + i') % p
      let qj := (j + j') / p; let rj := (j + j') % p
      let rk : ZMod p := (k : ZMod p) + (k' : ZMod p) +
        (qi : ZMod p) * a + (qj : ZMod p) * b - ((i' * j : ℕ) : ZMod p)
      (⟨ri, Nat.mod_lt _ hp.out.pos⟩, ⟨rj, Nat.mod_lt _ hp.out.pos⟩, ⟨rk.val, ZMod.val_lt rk⟩)
  have hparam : ∀ {H : Type} [Group H] (hcard : Nat.card H = p ^ 3) (x y z : H)
      (hz : z ∈ Subgroup.center H) (hoz : orderOf z = p)
      (hcomm : x * y * x⁻¹ * y⁻¹ = z) (hxp : x ^ p = z ^ a.val) (hyp : y ^ p = z ^ b.val),
      let eval : Fin p × Fin p × Fin p → H := fun t => x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val
      Function.Bijective eval ∧ ∀ t₁ t₂, eval (mul3 t₁ t₂) = eval t₁ * eval t₂ := by
    intro H _ hcard x y z hz hoz hcomm hxp hyp
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.out.ne_zero)
    have hzp : z ^ p = 1 := by rw [← hoz, pow_orderOf_eq_one]
    have hz_zmod : ∀ (m : ZMod p), ∀ (n : ℕ), (n : ZMod p) = m → z ^ n = z ^ m.val := by
      intro m n hn
      have hmod : n % p = m.val := by
        have := congrArg ZMod.val hn
        simpa [ZMod.val_natCast] using this
      conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hzp, one_pow, one_mul, hmod]
    have hz_inv : ∀ (n : ℕ), z⁻¹ ^ n = z ^ (-(n : ZMod p)).val := by
      intro n
      apply mul_left_cancel (a := z ^ n)
      rw [pow_mul_inv_pow_eq_one, ← pow_add]
      have h0 : ((n + (-(n : ZMod p)).val : ℕ) : ZMod p) = (0 : ZMod p) := by
        simp
      rw [hz_zmod 0 _ h0, ZMod.val_zero, pow_zero]
    let eval : Fin p × Fin p × Fin p → H := fun t => x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val
    have hzc : ∀ (u : H) (n : ℕ), z ^ n * u = u * z ^ n := fun u n =>
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz n) u).symm
    have hzc_inv : ∀ (u : H) (n : ℕ), z⁻¹ ^ n * u = u * z⁻¹ ^ n := fun u n =>
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (Subgroup.inv_mem _ hz) n) u).symm
    have hinj : Function.Injective eval := by
      intro t₁ t₂ ht
      have hconj_x : ∀ t : Fin p × Fin p × Fin p, x * eval t * x⁻¹ = eval t * z ^ t.2.1.val := by
        intro t
        dsimp [eval]
        have hc1 := central_comm_pow_right hz hcomm t.2.1.val
        have hxp' : x * x ^ t.1.val = x ^ t.1.val * x := by rw [← pow_succ', pow_succ]
        calc
          x * (x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val) * x⁻¹
              = (x * x ^ t.1.val) * y ^ t.2.1.val * z ^ t.2.2.val * x⁻¹ := by group
          _ = (x ^ t.1.val * x) * y ^ t.2.1.val * z ^ t.2.2.val * x⁻¹ := by rw [hxp']
          _ = x ^ t.1.val * (x * y ^ t.2.1.val * x⁻¹) * (x * z ^ t.2.2.val * x⁻¹) := by group
          _ = x ^ t.1.val * (y ^ t.2.1.val * z ^ t.2.1.val) * (z ^ t.2.2.val * x * x⁻¹) := by
                rw [hc1, ← hzc x t.2.2.val]
          _ = x ^ t.1.val * y ^ t.2.1.val * (z ^ t.2.1.val * z ^ t.2.2.val) := by
                rw [mul_inv_cancel_right]; group
          _ = x ^ t.1.val * y ^ t.2.1.val * (z ^ t.2.2.val * z ^ t.2.1.val) := by
                rw [hzc (z ^ t.2.2.val) t.2.1.val]
          _ = x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val * z ^ t.2.1.val := by group
      have hj_pow : z ^ t₁.2.1.val = z ^ t₂.2.1.val := by
        have h1 := hconj_x t₁
        have h2 := hconj_x t₂
        rw [ht] at h1
        exact mul_left_cancel (h1.symm.trans h2)
      have hj_eq : t₁.2.1 = t₂.2.1 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hj_pow
        rw [hoz] at hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt t₁.2.1.isLt, Nat.mod_eq_of_lt t₂.2.1.isLt] at hmod
        exact hmod)
      have hconj_y : ∀ t : Fin p × Fin p × Fin p, y * eval t * y⁻¹ = eval t * z⁻¹ ^ t.1.val := by
        intro t
        dsimp [eval]
        have hc1 := central_comm_pow_left hz hcomm t.1.val
        have hyp' : y * y ^ t.2.1.val * y⁻¹ = y ^ t.2.1.val := by
          rw [← pow_succ', pow_succ, mul_inv_cancel_right]
        calc
          y * (x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val) * y⁻¹
              = (y * x ^ t.1.val * y⁻¹) * (y * y ^ t.2.1.val * y⁻¹) * (y * z ^ t.2.2.val * y⁻¹) := by
                group
          _ = (x ^ t.1.val * z⁻¹ ^ t.1.val) * y ^ t.2.1.val * (z ^ t.2.2.val * y * y⁻¹) := by
                rw [hc1, hyp', ← hzc y t.2.2.val]
          _ = x ^ t.1.val * (z⁻¹ ^ t.1.val * (y ^ t.2.1.val * z ^ t.2.2.val)) := by
                rw [mul_inv_cancel_right]; group
          _ = x ^ t.1.val * ((y ^ t.2.1.val * z ^ t.2.2.val) * z⁻¹ ^ t.1.val) := by
                rw [hzc_inv (y ^ t.2.1.val * z ^ t.2.2.val) t.1.val]
          _ = x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val * z⁻¹ ^ t.1.val := by group
      have hi_pow : z⁻¹ ^ t₁.1.val = z⁻¹ ^ t₂.1.val := by
        have h1 := hconj_y t₁
        have h2 := hconj_y t₂
        rw [ht] at h1
        exact mul_left_cancel (h1.symm.trans h2)
      have hi_eq : t₁.1 = t₂.1 := Fin.ext (by
        have hinv : z ^ t₁.1.val = z ^ t₂.1.val := by
          have := congrArg Inv.inv hi_pow
          simpa [inv_pow] using this
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hinv
        rw [hoz] at hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt t₁.1.isLt, Nat.mod_eq_of_lt t₂.1.isLt] at hmod
        exact hmod)
      have hk_pow : z ^ t₁.2.2.val = z ^ t₂.2.2.val := by
        dsimp [eval] at ht
        rw [hi_eq, hj_eq] at ht
        exact mul_left_cancel ht
      have hk_eq : t₁.2.2 = t₂.2.2 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hk_pow
        rw [hoz] at hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt t₁.2.2.isLt, Nat.mod_eq_of_lt t₂.2.2.isLt] at hmod
        exact hmod)
      exact Prod.ext hi_eq (Prod.ext hj_eq hk_eq)
    have hcard_dom : Nat.card (Fin p × Fin p × Fin p) = p ^ 3 := by
      simp [pow_succ, mul_assoc]
    have hbij : Function.Bijective eval :=
      bijective_of_injective_of_natCard_eq hinj (hcard_dom.trans hcard.symm)
    refine ⟨hbij, fun t₁ t₂ => ?_⟩
    dsimp [eval, mul3]
    set i := t₁.1.val; set j := t₁.2.1.val; set k := t₁.2.2.val
    set i' := t₂.1.val; set j' := t₂.2.1.val; set k' := t₂.2.2.val
    set qi := (i + i') / p; set ri := (i + i') % p
    set qj := (j + j') / p; set rj := (j + j') % p
    have hxi : x ^ (i + i') = x ^ ri * z ^ (qi * a.val) := by
      have hdiv : i + i' = ri + p * qi := by
        have := Nat.div_add_mod (i + i') p
        change p * qi + ri = i + i' at this
        omega
      rw [hdiv, pow_add, pow_mul, hxp, ← pow_mul, mul_comm a.val qi]
    have hyj : y ^ (j + j') = y ^ rj * z ^ (qj * b.val) := by
      have hdiv : j + j' = rj + p * qj := by
        have := Nat.div_add_mod (j + j') p
        change p * qj + rj = j + j' at this
        omega
      rw [hdiv, pow_add, pow_mul, hyp, ← pow_mul, mul_comm b.val qj]
    have hstep : (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k') =
        x ^ ri * y ^ rj * z ^ (qi * a.val + qj * b.val + k + k' + (-( (i' * j : ℕ) : ZMod p)).val) := by
      calc
        (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k')
            = x ^ i * y ^ j * (z ^ k * (x ^ i' * y ^ j')) * z ^ k' := by group
        _ = x ^ i * (y ^ j * x ^ i') * y ^ j' * (z ^ k * z ^ k') := by
              rw [hzc]; group
        _ = x ^ i * (x ^ i' * y ^ j * z⁻¹ ^ (i' * j)) * y ^ j' * (z ^ k * z ^ k') := by
              rw [central_comm_pow_both hz hcomm i' j]
        _ = (x ^ i * x ^ i') * y ^ j * (z⁻¹ ^ (i' * j) * y ^ j') * (z ^ k * z ^ k') := by group
        _ = (x ^ i * x ^ i') * y ^ j * (y ^ j' * z⁻¹ ^ (i' * j)) * (z ^ k * z ^ k') := by
              rw [hzc_inv (y ^ j') (i' * j)]
        _ = x ^ (i + i') * y ^ (j + j') * (z⁻¹ ^ (i' * j) * z ^ k * z ^ k') := by
              rw [pow_add, pow_add]; group
        _ = (x ^ ri * z ^ (qi * a.val)) * (y ^ rj * z ^ (qj * b.val)) *
              (z ^ (-( (i' * j : ℕ) : ZMod p)).val * z ^ k * z ^ k') := by
              rw [hxi, hyj, hz_inv (i' * j)]
        _ = x ^ ri * (z ^ (qi * a.val) * y ^ rj) * z ^ (qj * b.val) *
              (z ^ (-( (i' * j : ℕ) : ZMod p)).val * z ^ k * z ^ k') := by group
        _ = x ^ ri * (y ^ rj * z ^ (qi * a.val)) * z ^ (qj * b.val) *
              (z ^ (-( (i' * j : ℕ) : ZMod p)).val * z ^ k * z ^ k') := by rw [hzc]
        _ = x ^ ri * y ^ rj * (z ^ (qi * a.val) * z ^ (qj * b.val)) *
              (z ^ (-( (i' * j : ℕ) : ZMod p)).val * (z ^ k * z ^ k')) := by group
        _ = x ^ ri * y ^ rj * (z ^ (qi * a.val) * z ^ (qj * b.val)) *
              ((z ^ k * z ^ k') * z ^ (-( (i' * j : ℕ) : ZMod p)).val) := by
              rw [hzc (z ^ k * z ^ k') (-( (i' * j : ℕ) : ZMod p)).val]
        _ = x ^ ri * y ^ rj * z ^ (qi * a.val + qj * b.val + k + k' +
              (-( (i' * j : ℕ) : ZMod p)).val) := by
              simp only [pow_add, mul_assoc]
    rw [hstep]
    congr 1
    symm
    apply hz_zmod
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  obtain ⟨hbij₁, hmul₁⟩ := hparam hc₁ x₁ y₁ z₁ hz₁ hoz₁ hcomm₁ hxp₁ hyp₁
  obtain ⟨hbij₂, hmul₂⟩ := hparam hc₂ x₂ y₂ z₂ hz₂ hoz₂ hcomm₂ hxp₂ hyp₂
  let e₁ := Equiv.ofBijective _ hbij₁
  let e₂ := Equiv.ofBijective _ hbij₂
  let e : H₁ ≃ H₂ := e₁.symm.trans e₂
  refine ⟨{
    toEquiv := e
    map_mul' := fun u v => by
      obtain ⟨t₁, rfl⟩ := e₁.surjective u
      obtain ⟨t₂, rfl⟩ := e₁.surjective v
      have h1 : e₁ t₁ * e₁ t₂ = e₁ (mul3 t₁ t₂) := (hmul₁ t₁ t₂).symm
      change e₂ (e₁.symm (e₁ t₁ * e₁ t₂)) = e₂ (e₁.symm (e₁ t₁)) * e₂ (e₁.symm (e₁ t₂))
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hmul₂ t₁ t₂ }⟩

private lemma nonabelian_cube_hasCubePres {p : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (hcard : Nat.card H = p ^ 3) (hnonab : ∃ u v : H, u * v ≠ v * u) :
    HasCubePres p 0 0 H ∨ HasCubePres p 1 0 H ∨
    (p = 2 ∧ HasCubePres p 0 1 H) ∨ (p = 2 ∧ HasCubePres p 1 1 H) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.out.ne_zero)
  have hpg : IsPGroup p H := IsPGroup.of_card hcard
  have : Nontrivial H := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    have h2 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.out.two_le 3
    omega
  have hnt : Nontrivial (Subgroup.center H) := hpg.center_nontrivial
  have hz_gt1 : 1 < Nat.card (Subgroup.center H) :=
    Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hz_dvd : Nat.card (Subgroup.center H) ∣ p ^ 3 :=
    hcard ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center H)
  obtain ⟨e, he3, hz_card⟩ := (Nat.dvd_prime_pow hp.out).mp hz_dvd
  have hnot_ab : ¬ ∀ x y : H, x * y = y * x := by
    rintro h; obtain ⟨u, v, huv⟩ := hnonab; exact huv (h u v)
  have he1 : e = 1 := by
    interval_cases e
    · rw [pow_zero] at hz_card; omega
    · rfl
    · exfalso; apply hnot_ab
      have hq_card : Nat.card (H ⧸ Subgroup.center H) = p := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
        rw [hcard, hz_card] at hmul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) (by rw [← hmul]; ring)
      exact abelian_of_quotient_center_cyclic (isCyclic_of_prime_card hq_card)
    · exfalso; apply hnot_ab
      have htop : Subgroup.center H = ⊤ :=
        (Subgroup.card_eq_iff_eq_top _).mp (by rw [hz_card, hcard])
      intro x y
      exact (Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top x) y).symm
  rw [he1, pow_one] at hz_card
  have hq_card : Nat.card (H ⧸ Subgroup.center H) = p ^ 2 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
    rw [hcard, hz_card] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [← hmul]; ring)
  have hq_not_cyc : ¬ IsCyclic (H ⧸ Subgroup.center H) :=
    fun hcyc => hnot_ab (abelian_of_quotient_center_cyclic hcyc)
  have hq_comm : ∀ a b : H ⧸ Subgroup.center H, a * b = b * a :=
    comm_of_card_prime_sq hq_card
  have hpow_mem : ∀ x : H, x ^ p ∈ Subgroup.center H := by
    intro x
    have hord_dvd : orderOf (QuotientGroup.mk x : H ⧸ Subgroup.center H) ∣ p ^ 2 := by
      rw [← hq_card]; exact orderOf_dvd_natCard _
    obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hord_dvd
    have hk_le1 : k ≤ 1 := by
      by_contra h
      have hk2' : k = 2 := by omega
      rw [hk2'] at hk
      apply hq_not_cyc
      rw [isCyclic_iff_exists_zpowers_eq_top]
      exact ⟨QuotientGroup.mk x, (Subgroup.card_eq_iff_eq_top _).mp
        (by rw [Nat.card_zpowers, hk, hq_card])⟩
    have hq_pow : (QuotientGroup.mk x : H ⧸ Subgroup.center H) ^ p = 1 := by
      interval_cases k
      · rw [pow_zero] at hk
        rw [orderOf_eq_one_iff.mp hk, one_pow]
      · rw [pow_one] at hk
        rw [← hk, pow_orderOf_eq_one]
    rw [← QuotientGroup.mk_pow] at hq_pow
    exact (QuotientGroup.eq_one_iff (x ^ p)).mp hq_pow
  have hcomm_mem : ∀ x y : H, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center H := by
    intro x y
    apply (QuotientGroup.eq_one_iff (x * y * x⁻¹ * y⁻¹)).mp
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hq_comm (QuotientGroup.mk x) (QuotientGroup.mk y)]
    group
  obtain ⟨x, y, hxy_ne⟩ := hnonab
  let z : H := x * y * x⁻¹ * y⁻¹
  have hz_mem : z ∈ Subgroup.center H := hcomm_mem x y
  have hz_ne1 : z ≠ 1 := by
    intro h1
    apply hxy_ne
    have h2 : x * y * (y * x)⁻¹ = 1 := by simpa [z, mul_inv_rev, mul_assoc] using h1
    exact mul_inv_eq_one.mp h2
  have hoz : orderOf z = p := by
    have h1 : orderOf (⟨z, hz_mem⟩ : Subgroup.center H) ∣ p := by
      rw [← hz_card]; exact orderOf_dvd_natCard _
    have h2 : orderOf z ∣ p := by simpa using h1
    rcases (Nat.dvd_prime hp.out).mp h2 with h1' | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1') hz_ne1
    · exact hp'
  have hz_gen : ∀ w ∈ Subgroup.center H, ∃ c : ZMod p, w = z ^ c.val := by
    have hsub : Subgroup.zpowers z = Subgroup.center H := by
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le]; exact hz_mem
      · rw [Nat.card_zpowers, hoz, hz_card]
    intro w hw
    rw [← hsub] at hw
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hw
    let c : ZMod p := (m : ZMod p)
    refine ⟨c, ?_⟩
    have hzp : z ^ p = 1 := by rw [← hoz, pow_orderOf_eq_one]
    have hm_eq : m = (p : ℤ) * (m / (p : ℤ)) + (c.val : ℤ) := by
      have h1 : (p : ℤ) * (m / (p : ℤ)) + m % (p : ℤ) = m := Int.mul_ediv_add_emod m (p : ℤ)
      have hcval : (c.val : ℤ) = m % (p : ℤ) := ZMod.val_intCast m
      linarith
    rw [← hm, hm_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hzp, one_zpow, one_mul]
  obtain ⟨a, ha⟩ := hz_gen (x ^ p) (hpow_mem x)
  obtain ⟨b, hb⟩ := hz_gen (y ^ p) (hpow_mem y)
  by_cases hp2 : p = 2
  · subst hp2
    fin_cases a <;> fin_cases b
    · exact Or.inl ⟨x, y, z, hz_mem, hoz, rfl, ha, hb⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨x, y, z, hz_mem, hoz, rfl, ha, hb⟩⟩))
    · exact Or.inr (Or.inl ⟨x, y, z, hz_mem, hoz, rfl, ha, hb⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨x, y, z, hz_mem, hoz, rfl, ha, hb⟩⟩))
  · by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      exact Or.inl ⟨x, y, z, hz_mem, hoz, rfl, ha, hb⟩
    · right; left
      have hex_nz : ∃ (x₀ y₀ z₀ : H) (a₀ b₀ : ZMod p),
          a₀ ≠ 0 ∧ z₀ ∈ Subgroup.center H ∧ orderOf z₀ = p ∧
          x₀ * y₀ * x₀⁻¹ * y₀⁻¹ = z₀ ∧ x₀ ^ p = z₀ ^ a₀.val ∧ y₀ ^ p = z₀ ^ b₀.val := by
        by_cases ha0 : a ≠ 0
        · exact ⟨x, y, z, a, b, ha0, hz_mem, hoz, rfl, ha, hb⟩
        · push Not at ha0
          have hb0 : b ≠ 0 := fun hb' => hab ⟨ha0, hb'⟩
          have hz_inv_mem : z⁻¹ ∈ Subgroup.center H := Subgroup.inv_mem _ hz_mem
          have hoz_inv : orderOf z⁻¹ = p := by rw [orderOf_inv, hoz]
          have hcomm_sw : y * x * y⁻¹ * x⁻¹ = z⁻¹ := by
            have := congrArg Inv.inv (show x * y * x⁻¹ * y⁻¹ = z from rfl)
            simpa [mul_assoc] using this
          have hzp : z ^ p = 1 := by rw [← hoz, pow_orderOf_eq_one]
          have hy_pow : y ^ p = z⁻¹ ^ (-b).val := by
            rw [hb]
            apply mul_left_cancel (a := z ^ (-b).val)
            rw [← pow_add, pow_mul_inv_pow_eq_one]
            have hsum : (-b).val + b.val = p := by
              have hlt : b.val < p := ZMod.val_lt b
              have hneg : (-b).val = p - b.val := by
                rw [ZMod.neg_val]
                simp [hb0]
              have hne : b.val ≠ 0 := fun h => hb0 (ZMod.val_injective p (by simpa using h))
              omega
            rw [hsum, hzp]
          have hx_pow : x ^ p = z⁻¹ ^ (0 : ZMod p).val := by
            rw [ha, ha0, ZMod.val_zero, pow_zero, pow_zero]
          exact ⟨y, x, z⁻¹, -b, 0, neg_ne_zero.mpr hb0, hz_inv_mem, hoz_inv,
            hcomm_sw, hy_pow, hx_pow⟩
      obtain ⟨x₀, y₀, z₀, a₀, b₀, ha₀_ne, hz₀_mem, hoz₀, hcomm₀, hxp₀, hyp₀⟩ := hex_nz
      let z' : H := z₀ ^ a₀.val
      let y' : H := y₀ ^ a₀.val * x₀ ^ (-b₀).val
      have hz'_mem : z' ∈ Subgroup.center H := Subgroup.pow_mem _ hz₀_mem _
      have ha₀_pos : 0 < a₀.val :=
        Nat.pos_of_ne_zero (fun h => ha₀_ne (ZMod.val_injective p (by simpa using h)))
      have ha₀_lt : a₀.val < p := ZMod.val_lt a₀
      have hcop : Nat.Coprime p a₀.val :=
        hp.out.coprime_iff_not_dvd.mpr fun hd => by
          have := Nat.le_of_dvd ha₀_pos hd; omega
      have hoz' : orderOf z' = p := by
        dsimp [z']
        rw [orderOf_pow, hoz₀, hcop.gcd_eq_one, Nat.div_one]
      have hcomm' : x₀ * y' * x₀⁻¹ * y'⁻¹ = z' := by
        have h1 : x₀ * y' * x₀⁻¹ = y' * z' := by
          dsimp [y', z']
          have hc := central_comm_pow_right hz₀_mem hcomm₀ a₀.val
          have hxc : x₀ * x₀ ^ (-b₀).val * x₀⁻¹ = x₀ ^ (-b₀).val := by
            rw [← pow_succ', pow_succ, mul_inv_cancel_right]
          have hzc := (Subgroup.mem_center_iff.mp hz'_mem (x₀ ^ (-b₀).val)).symm
          change z₀ ^ a₀.val * x₀ ^ (-b₀).val = x₀ ^ (-b₀).val * z₀ ^ a₀.val at hzc
          calc
            x₀ * (y₀ ^ a₀.val * x₀ ^ (-b₀).val) * x₀⁻¹
                = (x₀ * y₀ ^ a₀.val * x₀⁻¹) * (x₀ * x₀ ^ (-b₀).val * x₀⁻¹) := by group
            _ = (y₀ ^ a₀.val * z₀ ^ a₀.val) * x₀ ^ (-b₀).val := by rw [hc, hxc]
            _ = y₀ ^ a₀.val * (z₀ ^ a₀.val * x₀ ^ (-b₀).val) := by group
            _ = y₀ ^ a₀.val * (x₀ ^ (-b₀).val * z₀ ^ a₀.val) := by rw [hzc]
            _ = (y₀ ^ a₀.val * x₀ ^ (-b₀).val) * z₀ ^ a₀.val := by group
        have hzc := (Subgroup.mem_center_iff.mp hz'_mem y'⁻¹).symm
        calc
          x₀ * y' * x₀⁻¹ * y'⁻¹ = (y' * z') * y'⁻¹ := by rw [h1]
          _ = y' * (z' * y'⁻¹) := by group
          _ = y' * (y'⁻¹ * z') := by rw [hzc]
          _ = z' := by group
      have hxp' : x₀ ^ p = z' ^ (1 : ZMod p).val := by
        rw [ZMod.val_one, pow_one]; exact hxp₀
      have hyp' : y' ^ p = z' ^ (0 : ZMod p).val := by
        rw [ZMod.val_zero, pow_zero]
        let c : H := x₀ ^ (-b₀).val * y₀ ^ a₀.val * (x₀ ^ (-b₀).val)⁻¹ * (y₀ ^ a₀.val)⁻¹
        have hc_mem : c ∈ Subgroup.center H := hcomm_mem _ _
        have hc_pow : c ^ p = 1 := by
          have hc_ord_dvd : orderOf (⟨c, hc_mem⟩ : Subgroup.center H) ∣ p := by
            rw [← hz_card]; exact orderOf_dvd_natCard _
          have hc_dvd : orderOf c ∣ p := by simpa using hc_ord_dvd
          exact orderOf_dvd_iff_pow_eq_one.mp hc_dvd
        have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
        have hp_dvd_ch : p ∣ p.choose 2 := by
          obtain ⟨k, hk⟩ := hp_odd
          have hp1 : p - 1 = 2 * k := by omega
          have heven : 2 ∣ p * (p - 1) := ⟨p * k, by rw [hp1]; ring⟩
          have h2ch : 2 * p.choose 2 = p * (p - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' heven]
          have hcop2 : Nat.Coprime p 2 :=
            hp.out.coprime_iff_not_dvd.mpr fun hd =>
              hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.out.two_le)
          exact hcop2.dvd_of_dvd_mul_left (by rw [h2ch]; exact dvd_mul_right p _)
        have hc_ch : c ^ (p.choose 2) = 1 := by
          obtain ⟨q, hq⟩ := hp_dvd_ch
          rw [hq, pow_mul, hc_pow, one_pow]
        dsimp [y']
        rw [central_mul_pow hc_mem rfl p, hc_ch, mul_one]
        have hya : (y₀ ^ a₀.val) ^ p = z₀ ^ (b₀.val * a₀.val) := by
          rw [← pow_mul, mul_comm a₀.val p, pow_mul, hyp₀, ← pow_mul]
        have hxb : (x₀ ^ (-b₀).val) ^ p = z₀ ^ (a₀.val * (-b₀).val) := by
          rw [← pow_mul, mul_comm (-b₀).val p, pow_mul, hxp₀, ← pow_mul]
        rw [hya, hxb, ← pow_add]
        have hzp₀ : z₀ ^ p = 1 := by rw [← hoz₀, pow_orderOf_eq_one]
        have hsum0 : p ∣ b₀.val * a₀.val + a₀.val * (-b₀).val := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          simp only [ZMod.natCast_zmod_val]
          ring
        obtain ⟨q, hq⟩ := hsum0
        rw [hq, pow_mul, hzp₀, one_pow]
      exact ⟨x₀, y', z', hz'_mem, hoz', hcomm', hxp', hyp'⟩

/-! ### Part 3: Combining into `not_hasGnu_prime_cube` -/

theorem not_hasGnu_prime_cube (p : ℕ) (hp : p.Prime) :
    ¬ OMA.S_mo_46444.HasGnu (p ^ 3) (p ^ 3) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro hgnu
  obtain ⟨G, hGgrp, hGcard, hGuniq, _⟩ := hgnu
  have htag : ∀ i : Fin (p ^ 3), ∃ t : Fin 7,
      (t = 0 ∧ Nonempty (G i ≃* Multiplicative (ZMod (p ^ 3)))) ∨
      (t = 1 ∧ Nonempty (G i ≃* (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)))) ∨
      (t = 2 ∧ Nonempty (G i ≃* Multiplicative (Fin 3 → ZMod p))) ∨
      (t = 3 ∧ HasCubePres p 0 0 (G i)) ∨
      (t = 4 ∧ HasCubePres p 1 0 (G i)) ∨
      (t = 5 ∧ HasCubePres p 0 1 (G i)) ∨
      (t = 6 ∧ HasCubePres p 1 1 (G i)) := by
    intro i
    by_cases hab : ∀ x y : G i, x * y = y * x
    · rcases classify_abelian_cube (hGcard i) hab with h0 | h1 | h2
      · exact ⟨0, Or.inl ⟨rfl, h0⟩⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))⟩
    · push Not at hab
      rcases nonabelian_cube_hasCubePres (hGcard i) hab with h3 | h4 | ⟨_, h5⟩ | ⟨_, h6⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩)))⟩
      · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩))))⟩
      · exact ⟨5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h5⟩)))))⟩
      · exact ⟨6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h6⟩)))))⟩
  choose tag htag_spec using htag
  have hinj : Function.Injective tag := by
    intro i j hij
    apply hGuniq i j
    have hi := htag_spec i
    have hj := htag_spec j
    rw [hij] at hi
    rcases hi with ⟨h0, e1⟩ | ⟨h1, e1⟩ | ⟨h2, e1⟩ | ⟨h3, p1⟩ | ⟨h4, p1⟩ | ⟨h5, p1⟩ | ⟨h6, p1⟩
    · rcases hj with ⟨_, e2⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · obtain ⟨f1⟩ := e1; obtain ⟨f2⟩ := e2; exact ⟨f1.trans f2.symm⟩
      all_goals (rw [h0] at h'; exact absurd h' (by decide))
    · rcases hj with ⟨h', _⟩ | ⟨_, e2⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · rw [h1] at h'; exact absurd h' (by decide)
      · obtain ⟨f1⟩ := e1; obtain ⟨f2⟩ := e2; exact ⟨f1.trans f2.symm⟩
      all_goals (rw [h1] at h'; exact absurd h' (by decide))
    · rcases hj with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, e2⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · rw [h2] at h'; exact absurd h' (by decide)
      · rw [h2] at h'; exact absurd h' (by decide)
      · obtain ⟨f1⟩ := e1; obtain ⟨f2⟩ := e2; exact ⟨f1.trans f2.symm⟩
      all_goals (rw [h2] at h'; exact absurd h' (by decide))
    · rcases hj with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p2⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · rw [h3] at h'; exact absurd h' (by decide)
      · rw [h3] at h'; exact absurd h' (by decide)
      · rw [h3] at h'; exact absurd h' (by decide)
      · exact mulEquiv_of_hasCubePres (hGcard i) (hGcard j) p1 p2
      all_goals (rw [h3] at h'; exact absurd h' (by decide))
    · rcases hj with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p2⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · rw [h4] at h'; exact absurd h' (by decide)
      · rw [h4] at h'; exact absurd h' (by decide)
      · rw [h4] at h'; exact absurd h' (by decide)
      · rw [h4] at h'; exact absurd h' (by decide)
      · exact mulEquiv_of_hasCubePres (hGcard i) (hGcard j) p1 p2
      all_goals (rw [h4] at h'; exact absurd h' (by decide))
    · rcases hj with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p2⟩ | ⟨h', _⟩
      · rw [h5] at h'; exact absurd h' (by decide)
      · rw [h5] at h'; exact absurd h' (by decide)
      · rw [h5] at h'; exact absurd h' (by decide)
      · rw [h5] at h'; exact absurd h' (by decide)
      · rw [h5] at h'; exact absurd h' (by decide)
      · exact mulEquiv_of_hasCubePres (hGcard i) (hGcard j) p1 p2
      · rw [h5] at h'; exact absurd h' (by decide)
    · rcases hj with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p2⟩
      · rw [h6] at h'; exact absurd h' (by decide)
      · rw [h6] at h'; exact absurd h' (by decide)
      · rw [h6] at h'; exact absurd h' (by decide)
      · rw [h6] at h'; exact absurd h' (by decide)
      · rw [h6] at h'; exact absurd h' (by decide)
      · rw [h6] at h'; exact absurd h' (by decide)
      · exact mulEquiv_of_hasCubePres (hGcard i) (hGcard j) p1 p2
  have hle : p ^ 3 ≤ 7 := by
    have := Fintype.card_le_of_injective tag hinj
    simpa using this
  have hge : 8 ≤ p ^ 3 := by
    have h2 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    norm_num at h2
    exact h2
  omega

end OMA.R_mo_46444_R2_H3_R1.Cube

namespace OMA.R_mo_46444_R2_H3_R1.Higman

open scoped BigOperators
open Matrix Subgroup

/-! ### Part A: Upper-triangular pair index and dimension arithmetic -/

private abbrev Idx (d : ℕ) := {ij : Fin d × Fin d // ij.1 < ij.2}

private lemma card_idx_mul_two (d : ℕ) : 2 * Fintype.card (Idx d) = d * (d - 1) := by
  induction d with
  | zero =>
    have h0 : IsEmpty (Idx 0) := ⟨fun x => Fin.elim0 x.1.1⟩
    simp [Fintype.card_eq_zero]
  | succ d ih =>
    let e : Idx (d + 1) ≃ Idx d ⊕ Fin d :=
      { toFun := fun x =>
          if h : x.1.2.val < d then
            Sum.inl ⟨(⟨x.1.1.val, lt_trans x.2 h⟩, ⟨x.1.2.val, h⟩), x.2⟩
          else
            Sum.inr ⟨x.1.1.val, by
              have h2 : x.1.2.val = d := by omega
              have h1 : x.1.1.val < x.1.2.val := x.2
              omega⟩
        invFun := fun s => match s with
          | Sum.inl y => ⟨(y.1.1.castSucc, y.1.2.castSucc), y.2⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last d), i.isLt⟩
        left_inv := by
          intro x
          dsimp only
          split_ifs with h
          · ext <;> rfl
          · ext
            · rfl
            · change d = x.1.2.val; omega
        right_inv := by
          rintro (y | i)
          · simp [y.1.2.isLt]
          · simp }
    have hc := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_fin] at hc
    rw [hc]
    cases d with
    | zero => simp at ih ⊢
    | succ d' =>
      have : (d' + 1 + 1 - 1) = d' + 1 := by omega
      have hsub : (d' + 1 - 1) = d' := by omega
      rw [hsub] at ih
      rw [this]
      nlinarith

private lemma d_add_card_idx (d : ℕ) : d + Fintype.card (Idx d) = d * (d + 1) / 2 := by
  have h := card_idx_mul_two d
  have h2 : 2 * (d + Fintype.card (Idx d)) = d * (d + 1) := by
    cases d with
    | zero => simp at h ⊢
    | succ d' =>
      have : d' + 1 - 1 = d' := by omega
      rw [this] at h
      nlinarith
  omega

/-! ### Part B: Modular arithmetic bridge between `ZMod (p ^ 2)` and `ZMod p` -/

private def piMod (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private def liftP (p : ℕ) (x : ZMod p) : ZMod (p ^ 2) :=
  ((p * x.val : ℕ) : ZMod (p ^ 2))

private lemma liftP_zero (p : ℕ) : liftP p 0 = 0 := by
  simp [liftP]

private lemma liftP_add (p : ℕ) [hp : Fact p.Prime] (x y : ZMod p) :
    liftP p (x + y) = liftP p x + liftP p y := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  unfold liftP
  rw [← Nat.cast_add, ZMod.val_add]
  have hdiv : p * ((x.val + y.val) / p) + (x.val + y.val) % p = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) p
  have hmul : p * (x.val + y.val) = p ^ 2 * ((x.val + y.val) / p) + p * ((x.val + y.val) % p) := by
    have := congrArg (p * ·) hdiv
    nlinarith
  have hcast : ((p * (x.val + y.val) : ℕ) : ZMod (p ^ 2)) =
      ((p ^ 2 * ((x.val + y.val) / p) + p * ((x.val + y.val) % p) : ℕ) : ZMod (p ^ 2)) := by
    rw [hmul]
  rw [Nat.cast_add, Nat.cast_mul (p ^ 2), ZMod.natCast_self, zero_mul, zero_add] at hcast
  rw [← hcast, Nat.mul_add]

private lemma liftP_injective (p : ℕ) [hp : Fact p.Prime] : Function.Injective (liftP p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  intro x y hxy
  unfold liftP at hxy
  have hmod := (ZMod.natCast_eq_natCast_iff' (p * x.val) (p * y.val) (p ^ 2)).mp hxy
  have hx : p * x.val < p ^ 2 := by
    have := ZMod.val_lt x
    nlinarith [hp.out.pos]
  have hy : p * y.val < p ^ 2 := by
    have := ZMod.val_lt y
    nlinarith [hp.out.pos]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  have hv : x.val = y.val := Nat.eq_of_mul_eq_mul_left hp.out.pos hmod
  exact ZMod.val_injective p hv

private lemma piMod_liftP (p : ℕ) [hp : Fact p.Prime] (x : ZMod p) :
    piMod p (liftP p x) = 0 := by
  unfold piMod liftP
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma p_mul_eq_liftP_piMod (p : ℕ) [hp : Fact p.Prime] (t : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * t = liftP p (piMod p t) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have ht : ((t.val : ℕ) : ZMod (p ^ 2)) = t := ZMod.natCast_zmod_val t
  have hpi : piMod p t = ((t.val : ℕ) : ZMod p) := by
    conv_lhs => rw [← ht]
    exact map_natCast (piMod p) t.val
  rw [hpi]
  unfold liftP
  rw [ZMod.val_natCast]
  conv_lhs => rw [← ht]
  rw [← Nat.cast_mul]
  have hdiv : p * (t.val / p) + t.val % p = t.val := Nat.div_add_mod t.val p
  have hmul : p * t.val = p ^ 2 * (t.val / p) + p * (t.val % p) := by
    have := congrArg (p * ·) hdiv
    nlinarith
  rw [hmul, Nat.cast_add, Nat.cast_mul (p ^ 2), ZMod.natCast_self, zero_mul, zero_add]

private lemma piMod_eq_zero_iff (p : ℕ) [hp : Fact p.Prime] (t : ZMod (p ^ 2)) :
    piMod p t = 0 ↔ ∃ x : ZMod p, t = liftP p x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  constructor
  · intro h
    have ht : ((t.val : ℕ) : ZMod (p ^ 2)) = t := ZMod.natCast_zmod_val t
    have hpi : ((t.val : ℕ) : ZMod p) = 0 := by
      rw [← h]
      conv_rhs => rw [← ht]
      exact (map_natCast (piMod p) t.val).symm
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff t.val p).mp hpi
    have hqlt : q < p := by
      have hlt : t.val < p ^ 2 := ZMod.val_lt t
      rw [hq] at hlt
      nlinarith [hp.out.pos]
    refine ⟨(q : ZMod p), ?_⟩
    unfold liftP
    rw [ZMod.val_natCast_of_lt hqlt, ← hq, ht]
  · rintro ⟨x, rfl⟩
    exact piMod_liftP p x

/-! ### Part C: The free class-2 exponent-`p^2` group `FGrp p d` -/

private abbrev Base (p d : ℕ) := Fin d → ZMod (p ^ 2)
private abbrev Skew (p d : ℕ) := Idx d → ZMod p
private abbrev WSpace (p d : ℕ) := (Fin d → ZMod p) × Skew p d

private structure FGrp (p d : ℕ) where
  v : Base p d
  a : Skew p d

private lemma FGrp.ext' {p d : ℕ} {x y : FGrp p d} (hv : x.v = y.v) (ha : x.a = y.a) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact ⟨hv, ha⟩

private def cocycle (p d : ℕ) (u w : Base p d) : Skew p d :=
  fun ij => piMod p (u ij.1.1) * piMod p (w ij.1.2)

private lemma cocycle_add_left (p d : ℕ) (u₁ u₂ w : Base p d) :
    cocycle p d (u₁ + u₂) w = cocycle p d u₁ w + cocycle p d u₂ w := by
  funext ij
  simp only [cocycle, Pi.add_apply, map_add, add_mul]

private lemma cocycle_add_right (p d : ℕ) (u w₁ w₂ : Base p d) :
    cocycle p d u (w₁ + w₂) = cocycle p d u w₁ + cocycle p d u w₂ := by
  funext ij
  simp only [cocycle, Pi.add_apply, map_add, mul_add]

private lemma cocycle_zero_left (p d : ℕ) (w : Base p d) : cocycle p d 0 w = 0 := by
  funext ij
  simp [cocycle, map_zero]

private lemma cocycle_zero_right (p d : ℕ) (u : Base p d) : cocycle p d u 0 = 0 := by
  funext ij
  simp [cocycle, map_zero]

private lemma cocycle_neg_left (p d : ℕ) (u w : Base p d) :
    cocycle p d (-u) w = -cocycle p d u w := by
  funext ij
  simp [cocycle, map_neg]

private lemma cocycle_nsmul_left (p d : ℕ) (n : ℕ) (u w : Base p d) :
    cocycle p d (n • u) w = n • cocycle p d u w := by
  funext ij
  simp [cocycle, nsmul_eq_mul, mul_assoc]

local instance instGroupFGrp (p d : ℕ) : Group (FGrp p d) where
  mul x y := ⟨x.v + y.v, x.a + y.a + cocycle p d x.v y.v⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.v, -x.a + cocycle p d x.v x.v⟩
  mul_assoc x y z := by
    apply FGrp.ext'
    · exact add_assoc x.v y.v z.v
    · change x.a + y.a + cocycle p d x.v y.v + z.a + cocycle p d (x.v + y.v) z.v =
        x.a + (y.a + z.a + cocycle p d y.v z.v) + cocycle p d x.v (y.v + z.v)
      rw [cocycle_add_left, cocycle_add_right]
      abel
  one_mul x := by
    apply FGrp.ext'
    · exact zero_add x.v
    · change 0 + x.a + cocycle p d 0 x.v = x.a
      rw [cocycle_zero_left, zero_add, add_zero]
  mul_one x := by
    apply FGrp.ext'
    · exact add_zero x.v
    · change x.a + 0 + cocycle p d x.v 0 = x.a
      rw [cocycle_zero_right, add_zero, add_zero]
  inv_mul_cancel x := by
    apply FGrp.ext'
    · exact neg_add_cancel x.v
    · change -x.a + cocycle p d x.v x.v + x.a + cocycle p d (-x.v) x.v = 0
      rw [cocycle_neg_left]
      abel

private lemma fgrp_mul_def {p d : ℕ} (x y : FGrp p d) :
    x * y = ⟨x.v + y.v, x.a + y.a + cocycle p d x.v y.v⟩ := rfl

private lemma fgrp_one_def {p d : ℕ} : (1 : FGrp p d) = ⟨0, 0⟩ := rfl

private lemma fgrp_pow (p d : ℕ) (x : FGrp p d) (n : ℕ) :
    x ^ n = ⟨n • x.v, n • x.a + (n.choose 2) • cocycle p d x.v x.v⟩ := by
  induction n with
  | zero =>
    apply FGrp.ext' <;> simp [fgrp_one_def]
  | succ n ih =>
    rw [pow_succ, ih, fgrp_mul_def]
    apply FGrp.ext'
    · rw [succ_nsmul]
    · change n • x.a + n.choose 2 • cocycle p d x.v x.v + x.a + cocycle p d (n • x.v) x.v =
        (n + 1) • x.a + (n + 1).choose 2 • cocycle p d x.v x.v
      rw [cocycle_nsmul_left, Nat.choose_succ_succ, Nat.choose_one_right, add_nsmul, succ_nsmul,
        add_nsmul]
      abel

private lemma fgrp_commutator (p d : ℕ) (x y : FGrp p d) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, cocycle p d x.v y.v - cocycle p d y.v x.v⟩ := by
  have h1 : x * y = ⟨0, cocycle p d x.v y.v - cocycle p d y.v x.v⟩ * (y * x) := by
    apply FGrp.ext'
    · change x.v + y.v = 0 + (y.v + x.v)
      rw [zero_add, add_comm]
    · change x.a + y.a + cocycle p d x.v y.v =
        (cocycle p d x.v y.v - cocycle p d y.v x.v) + (y.a + x.a + cocycle p d y.v x.v) +
          cocycle p d 0 (y.v + x.v)
      rw [cocycle_zero_left]
      abel
  calc
    x * y * x⁻¹ * y⁻¹ = (x * y) * (y * x)⁻¹ := by rw [_root_.mul_inv_rev, mul_assoc]
    _ = ⟨0, cocycle p d x.v y.v - cocycle p d y.v x.v⟩ * (y * x) * (y * x)⁻¹ := by rw [h1]
    _ = ⟨0, cocycle p d x.v y.v - cocycle p d y.v x.v⟩ := by rw [mul_inv_cancel_right]

private def fgrpEquivProd (p d : ℕ) : FGrp p d ≃ Base p d × Skew p d where
  toFun x := (x.v, x.a)
  invFun y := ⟨y.1, y.2⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl

private instance instFintypeFGrp (p d : ℕ) [hp : Fact p.Prime] : Fintype (FGrp p d) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  exact Fintype.ofEquiv (Base p d × Skew p d) (fgrpEquivProd p d).symm

private lemma card_fgrp (p d : ℕ) [hp : Fact p.Prime] :
    Nat.card (FGrp p d) = p ^ (2 * d + Fintype.card (Idx d)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (fgrpEquivProd p d), Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_add, ← pow_mul, mul_comm 2 d]

/-! ### Part D: The central elementary abelian subgroup `Z₀` and `embZ` -/

private def embZ (p d : ℕ) (w : WSpace p d) : FGrp p d :=
  ⟨fun i => liftP p (w.1 i), w.2⟩

private lemma embZ_zero (p d : ℕ) : embZ p d 0 = 1 := by
  apply FGrp.ext'
  · funext i; exact liftP_zero p
  · rfl

private lemma cocycle_embZ_left (p d : ℕ) [hp : Fact p.Prime] (w : WSpace p d) (u : Base p d) :
    cocycle p d (embZ p d w).v u = 0 := by
  funext ij
  simp [cocycle, embZ, piMod_liftP]

private lemma cocycle_embZ_right (p d : ℕ) [hp : Fact p.Prime] (u : Base p d) (w : WSpace p d) :
    cocycle p d u (embZ p d w).v = 0 := by
  funext ij
  simp [cocycle, embZ, piMod_liftP]

private lemma embZ_add (p d : ℕ) [hp : Fact p.Prime] (w₁ w₂ : WSpace p d) :
    embZ p d (w₁ + w₂) = embZ p d w₁ * embZ p d w₂ := by
  apply FGrp.ext'
  · funext i
    change liftP p (w₁.1 i + w₂.1 i) = liftP p (w₁.1 i) + liftP p (w₂.1 i)
    exact liftP_add p (w₁.1 i) (w₂.1 i)
  · change w₁.2 + w₂.2 = w₁.2 + w₂.2 + cocycle p d (embZ p d w₁).v (embZ p d w₂).v
    rw [cocycle_embZ_left, add_zero]

private lemma embZ_neg (p d : ℕ) [hp : Fact p.Prime] (w : WSpace p d) :
    embZ p d (-w) = (embZ p d w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← embZ_add, neg_add_cancel, embZ_zero]

private lemma embZ_nsmul (p d : ℕ) [hp : Fact p.Prime] (n : ℕ) (w : WSpace p d) :
    embZ p d (n • w) = (embZ p d w) ^ n := by
  induction n with
  | zero => simp [embZ_zero]
  | succ n ih => rw [succ_nsmul, embZ_add, ih, pow_succ]

private lemma embZ_sum_mem {ι : Type*} (p d : ℕ) [hp : Fact p.Prime]
    (S : Subgroup (FGrp p d)) (s : Finset ι) (f : ι → WSpace p d)
    (hf : ∀ i ∈ s, embZ p d (f i) ∈ S) :
    embZ p d (∑ i ∈ s, f i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embZ_zero, S.one_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, embZ_add]
    exact S.mul_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma embZ_injective (p d : ℕ) [hp : Fact p.Prime] : Function.Injective (embZ p d) := by
  intro w₁ w₂ h
  have hv : (embZ p d w₁).v = (embZ p d w₂).v := congrArg FGrp.v h
  have ha : (embZ p d w₁).a = (embZ p d w₂).a := congrArg FGrp.a h
  exact Prod.ext (funext fun i => liftP_injective p (congrFun hv i)) (funext fun ij => congrFun ha ij)

private lemma embZ_comm (p d : ℕ) [hp : Fact p.Prime] (w : WSpace p d) (g : FGrp p d) :
    embZ p d w * g = g * embZ p d w := by
  apply FGrp.ext'
  · change (embZ p d w).v + g.v = g.v + (embZ p d w).v
    exact add_comm _ _
  · change (embZ p d w).a + g.a + cocycle p d (embZ p d w).v g.v =
      g.a + (embZ p d w).a + cocycle p d g.v (embZ p d w).v
    rw [cocycle_embZ_left, cocycle_embZ_right, add_zero, add_zero, add_comm]

private def projV (p d : ℕ) : FGrp p d →* Multiplicative (Fin d → ZMod p) where
  toFun x := Multiplicative.ofAdd (fun i => piMod p (x.v i))
  map_one' := by
    change Multiplicative.ofAdd (fun _ => piMod p 0) = Multiplicative.ofAdd 0
    congr 1; funext _; exact map_zero _
  map_mul' x y := by
    change Multiplicative.ofAdd (fun i => piMod p (x.v i + y.v i)) =
      Multiplicative.ofAdd (fun i => piMod p (x.v i)) *
      Multiplicative.ofAdd (fun i => piMod p (y.v i))
    rw [← ofAdd_add]
    congr 1
    funext i
    exact map_add (piMod p) (x.v i) (y.v i)

private lemma mem_ker_projV_iff (p d : ℕ) [hp : Fact p.Prime] (x : FGrp p d) :
    x ∈ (projV p d).ker ↔ ∃ w : WSpace p d, x = embZ p d w := by
  constructor
  · intro hx
    have h0 : (fun i => piMod p (x.v i)) = 0 := Multiplicative.ofAdd.injective hx
    have hex : ∀ i, ∃ u : ZMod p, x.v i = liftP p u :=
      fun i => (piMod_eq_zero_iff p (x.v i)).mp (congrFun h0 i)
    choose u hu using hex
    refine ⟨(u, x.a), ?_⟩
    apply FGrp.ext'
    · funext i; exact hu i
    · rfl
  · rintro ⟨w, rfl⟩
    change Multiplicative.ofAdd (fun i => piMod p (liftP p (w.1 i))) = Multiplicative.ofAdd 0
    congr 1
    funext i
    exact piMod_liftP p (w.1 i)

/-! ### Part E: The characteristic subgroup `Phi p G` and quotients `G(U)` -/

private def Phi (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure ({g : G | ∃ x : G, g = x ^ p} ∪ {g : G | ∃ x y : G, g = x * y * x⁻¹ * y⁻¹})

private lemma map_phi_of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    (Phi p G).map f = Phi p H := by
  unfold Phi
  rw [MonoidHom.map_closure]
  congr 1
  ext h
  simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, ⟨x, rfl⟩ | ⟨x, y, rfl⟩, rfl⟩
    · exact Or.inl ⟨f x, by rw [map_pow]⟩
    · exact Or.inr ⟨f x, f y, by simp⟩
  · rintro (⟨y, rfl⟩ | ⟨y₁, y₂, rfl⟩)
    · obtain ⟨x, rfl⟩ := hf y
      exact ⟨x ^ p, Or.inl ⟨x, rfl⟩, map_pow f x p⟩
    · obtain ⟨x₁, rfl⟩ := hf y₁
      obtain ⟨x₂, rfl⟩ := hf y₂
      exact ⟨x₁ * x₂ * x₁⁻¹ * x₂⁻¹, Or.inr ⟨x₁, x₂, rfl⟩, by simp⟩

private def genF (p d : ℕ) (i : Fin d) : FGrp p d :=
  ⟨Pi.single i (1 : ZMod (p ^ 2)), 0⟩

private lemma genF_pow_p (p d : ℕ) [hp : Fact p.Prime] (i : Fin d) :
    (genF p d i) ^ p = embZ p d (Pi.single i (1 : ZMod p), 0) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  rw [fgrp_pow]
  have hcoc : cocycle p d (genF p d i).v (genF p d i).v = 0 := by
    funext ij
    simp only [cocycle, genF, Pi.zero_apply]
    by_cases h1 : ij.1.1 = i
    · have h2 : ij.1.2 ≠ i := by
        intro h2
        have hlt : ij.1.1 < ij.1.2 := ij.2
        rw [h1, h2] at hlt
        exact lt_irrefl i hlt
      simp [Pi.single_eq_of_ne h2]
    · simp [Pi.single_eq_of_ne h1]
  apply FGrp.ext'
  · funext j
    simp only [genF, embZ, Pi.smul_apply, nsmul_eq_mul]
    rw [p_mul_eq_liftP_piMod]
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  · change p • (0 : Skew p d) + (p.choose 2) • cocycle p d (genF p d i).v (genF p d i).v = 0
    rw [hcoc, smul_zero, smul_zero, add_zero]

private lemma genF_comm (p d : ℕ) (ij : Idx d) :
    genF p d ij.1.1 * genF p d ij.1.2 * (genF p d ij.1.1)⁻¹ * (genF p d ij.1.2)⁻¹ =
      embZ p d (0, Pi.single ij (1 : ZMod p)) := by
  rw [fgrp_commutator]
  apply FGrp.ext'
  · funext k; simp [embZ, liftP_zero]
  · funext kl
    simp only [cocycle, genF, embZ, Pi.sub_apply]
    by_cases h : kl = ij
    · subst h
      have hne : kl.1.2 ≠ kl.1.1 := ne_of_gt kl.2
      simp [Pi.single_eq_of_ne hne]
    · rw [Pi.single_eq_of_ne h]
      have hne' : kl.1.1 ≠ ij.1.1 ∨ kl.1.2 ≠ ij.1.2 := by
        by_contra hc
        push Not at hc
        exact h (Subtype.ext (Prod.ext hc.1 hc.2))
      have h1 : piMod p (Pi.single (M := fun _ => ZMod (p ^ 2)) ij.1.1 1 kl.1.1) *
          piMod p (Pi.single (M := fun _ => ZMod (p ^ 2)) ij.1.2 1 kl.1.2) = 0 := by
        rcases hne' with h1 | h2
        · simp [Pi.single_eq_of_ne h1]
        · simp [Pi.single_eq_of_ne h2]
      have h2 : piMod p (Pi.single (M := fun _ => ZMod (p ^ 2)) ij.1.2 1 kl.1.1) *
          piMod p (Pi.single (M := fun _ => ZMod (p ^ 2)) ij.1.1 1 kl.1.2) = 0 := by
        by_cases ha : kl.1.1 = ij.1.2
        · have hb : kl.1.2 ≠ ij.1.1 := by
            intro hb
            have hlt1 : kl.1.1 < kl.1.2 := kl.2
            have hlt2 : ij.1.1 < ij.1.2 := ij.2
            rw [ha, hb] at hlt1
            exact lt_asymm hlt1 hlt2
          simp [Pi.single_eq_of_ne hb]
        · simp [Pi.single_eq_of_ne ha]
      rw [h1, h2, sub_zero]

private lemma wspace_decomp (p d : ℕ) [hp : Fact p.Prime] (u : Fin d → ZMod p) (a : Skew p d) :
    (u, a) =
      (∑ i : Fin d, (u i).val • (Pi.single i (1 : ZMod p), (0 : Skew p d))) +
      (∑ ij : Idx d, (a ij).val • ((0 : Fin d → ZMod p), Pi.single ij (1 : ZMod p))) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  apply Prod.ext
  · funext j
    have h1 : (∑ i : Fin d, (u i).val • (Pi.single i (1 : ZMod p), (0 : Skew p d))).1 j = u j := by
      rw [Prod.fst_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin d,
          (((u i).val • (Pi.single i (1 : ZMod p), (0 : Skew p d)) : WSpace p d)).1 j =
          if j = i then u i else 0 := by
        intro i
        change (u i).val • Pi.single (M := fun _ => ZMod p) i 1 j = _
        by_cases hji : j = i
        · subst hji; simp [nsmul_eq_mul]
        · simp [hji]
      simp_rw [hterm]
      simp
    have h2 : (∑ ij : Idx d, (a ij).val • ((0 : Fin d → ZMod p), Pi.single ij (1 : ZMod p))).1 j = 0 := by
      rw [Prod.fst_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun ij _ => ?_
      change (a ij).val • (0 : ZMod p) = 0
      simp
    change u j = _ + _
    rw [h1, h2, add_zero]
  · funext kl
    have h1 : (∑ i : Fin d, (u i).val • (Pi.single i (1 : ZMod p), (0 : Skew p d))).2 kl = 0 := by
      rw [Prod.snd_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      change (u i).val • (0 : ZMod p) = 0
      simp
    have h2 : (∑ ij : Idx d, (a ij).val • ((0 : Fin d → ZMod p), Pi.single ij (1 : ZMod p))).2 kl = a kl := by
      rw [Prod.snd_sum, Finset.sum_apply]
      have hterm : ∀ ij : Idx d,
          (((a ij).val • ((0 : Fin d → ZMod p), Pi.single ij (1 : ZMod p)) : WSpace p d)).2 kl =
          if kl = ij then a ij else 0 := by
        intro ij
        change (a ij).val • Pi.single (M := fun _ => ZMod p) ij 1 kl = _
        by_cases h : kl = ij
        · subst h; simp [nsmul_eq_mul]
        · simp [h]
      simp_rw [hterm]
      simp
    change a kl = _ + _
    rw [h1, h2, zero_add]

private lemma phi_fgrp_eq_ker (p d : ℕ) [hp : Fact p.Prime] :
    Phi p (FGrp p d) = (projV p d).ker := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  apply le_antisymm
  · rw [Phi, Subgroup.closure_le]
    rintro g (⟨x, rfl⟩ | ⟨x, y, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      change Multiplicative.ofAdd (p • fun i => piMod p (x.v i)) = Multiplicative.ofAdd 0
      congr 1
      funext i
      simp [nsmul_eq_mul]
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, fgrp_commutator]
      change Multiplicative.ofAdd (fun _ => piMod p 0) = Multiplicative.ofAdd 0
      congr 1; funext _; exact map_zero _
  · intro x hx
    rw [mem_ker_projV_iff] at hx
    obtain ⟨⟨u, a⟩, rfl⟩ := hx
    rw [wspace_decomp p d u a, embZ_add]
    refine Subgroup.mul_mem _ (embZ_sum_mem p d (Phi p (FGrp p d)) Finset.univ _ fun i _ => ?_)
      (embZ_sum_mem p d (Phi p (FGrp p d)) Finset.univ _ fun ij _ => ?_)
    · rw [embZ_nsmul, ← genF_pow_p]
      exact Subgroup.pow_mem (Phi p (FGrp p d))
        (Subgroup.subset_closure (Or.inl ⟨genF p d i, rfl⟩)) _
    · rw [embZ_nsmul, ← genF_comm]
      exact Subgroup.pow_mem (Phi p (FGrp p d))
        (Subgroup.subset_closure (Or.inr ⟨genF p d ij.1.1, genF p d ij.1.2, rfl⟩)) _

private def KSub (p d : ℕ) [hp : Fact p.Prime] (U : Submodule (ZMod p) (WSpace p d)) :
    Subgroup (FGrp p d) where
  carrier := embZ p d '' (U : Set (WSpace p d))
  one_mem' := ⟨0, U.zero_mem, embZ_zero p d⟩
  mul_mem' := by
    rintro _ _ ⟨w₁, h₁, rfl⟩ ⟨w₂, h₂, rfl⟩
    exact ⟨w₁ + w₂, U.add_mem h₁ h₂, embZ_add p d w₁ w₂⟩
  inv_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨-w, U.neg_mem hw, embZ_neg p d w⟩

private instance instNormalKSub (p d : ℕ) [hp : Fact p.Prime]
    (U : Submodule (ZMod p) (WSpace p d)) : (KSub p d U).Normal where
  conj_mem := by
    rintro _ ⟨w, hw, rfl⟩ g
    rw [← embZ_comm, mul_inv_cancel_right]
    exact ⟨w, hw, rfl⟩

private lemma mem_KSub_iff (p d : ℕ) [hp : Fact p.Prime]
    (U : Submodule (ZMod p) (WSpace p d)) (w : WSpace p d) :
    embZ p d w ∈ KSub p d U ↔ w ∈ U := by
  constructor
  · rintro ⟨w', hw', heq⟩
    rwa [← embZ_injective p d heq]
  · intro hw
    exact ⟨w, hw, rfl⟩

private lemma card_KSub (p d : ℕ) [hp : Fact p.Prime]
    (U : Submodule (ZMod p) (WSpace p d)) :
    Nat.card (KSub p d U) = p ^ Module.finrank (ZMod p) U := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let e : U ≃ KSub p d U :=
    { toFun := fun w => ⟨embZ p d w.1, ⟨w.1, w.2, rfl⟩⟩
      invFun := fun x => ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
      left_inv := fun w => by
        apply Subtype.ext
        have h := (Classical.choose_spec (⟨w.1, w.2, rfl⟩ : embZ p d w.1 ∈ KSub p d U)).2
        exact embZ_injective p d h
      right_inv := fun x => by
        apply Subtype.ext
        exact (Classical.choose_spec x.2).2 }
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

private abbrev QGrp (p d : ℕ) [hp : Fact p.Prime] (U : Submodule (ZMod p) (WSpace p d)) : Type :=
  FGrp p d ⧸ KSub p d U

private lemma card_QGrp (p d r : ℕ) [hp : Fact p.Prime]
    (U : Submodule (ZMod p) (WSpace p d))
    (hr : r ≤ d + Fintype.card (Idx d))
    (hfin : Module.finrank (ZMod p) U = d + Fintype.card (Idx d) - r) :
    Nat.card (QGrp p d U) = p ^ (d + r) := by
  have hmul : Nat.card (QGrp p d U) * Nat.card (KSub p d U) = Nat.card (FGrp p d) := by
    simpa [QGrp] using (Subgroup.card_eq_card_quotient_mul_card_subgroup (KSub p d U)).symm
  rw [card_KSub, card_fgrp, hfin] at hmul
  have hexp : (d + r) + (d + Fintype.card (Idx d) - r) = 2 * d + Fintype.card (Idx d) := by omega
  have hpow : p ^ (d + r) * p ^ (d + Fintype.card (Idx d) - r) =
      p ^ (2 * d + Fintype.card (Idx d)) := by
    rw [← pow_add, hexp]
  have hpos : 0 < p ^ (d + Fintype.card (Idx d) - r) := pow_pos hp.out.pos _
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hpow.symm)

/-! ### Part F: Induced `GL_d(𝔽_p)` action on `WSpace p d` and `U₁ = U₂.comap (Ψ M)` -/

private def psiMap (p d : ℕ) (M : Matrix (Fin d) (Fin d) (ZMod p)) :
    WSpace p d →ₗ[ZMod p] WSpace p d where
  toFun w :=
    (M.mulVec w.1,
     fun kl =>
       (∑ i : Fin d, w.1 i * ((p.choose 2 : ZMod p) * M kl.1.1 i * M kl.1.2 i)) +
       (∑ ij : Idx d, w.2 ij * (M kl.1.1 ij.1.1 * M kl.1.2 ij.1.2 -
         M kl.1.1 ij.1.2 * M kl.1.2 ij.1.1)))
  map_add' w₁ w₂ := by
    apply Prod.ext
    · exact Matrix.mulVec_add M w₁.1 w₂.1
    · funext kl
      simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
  map_smul' c w := by
    apply Prod.ext
    · exact Matrix.mulVec_smul M c w.1
    · funext kl
      simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_assoc, ← Finset.mul_sum, mul_add]

private lemma lift_pow_p_eq_embZ (p d : ℕ) [hp : Fact p.Prime]
    (g : FGrp p d) (col : Fin d → ZMod p) (hcol : ∀ j, piMod p (g.v j) = col j) :
    g ^ p = embZ p d (col, fun kl => (p.choose 2 : ZMod p) * col kl.1.1 * col kl.1.2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [fgrp_pow]
  apply FGrp.ext'
  · funext j
    simp only [embZ, Pi.smul_apply, nsmul_eq_mul]
    rw [p_mul_eq_liftP_piMod, hcol j]
  · funext kl
    change (p • g.a) kl + ((p.choose 2) • cocycle p d g.v g.v) kl =
      (p.choose 2 : ZMod p) * col kl.1.1 * col kl.1.2
    simp only [cocycle, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add,
      hcol, mul_assoc]

private lemma lift_comm_eq_embZ (p d : ℕ) [hp : Fact p.Prime]
    (g₁ g₂ : FGrp p d) (c₁ c₂ : Fin d → ZMod p)
    (h₁ : ∀ j, piMod p (g₁.v j) = c₁ j) (h₂ : ∀ j, piMod p (g₂.v j) = c₂ j) :
    g₁ * g₂ * g₁⁻¹ * g₂⁻¹ =
      embZ p d (0, fun kl => c₁ kl.1.1 * c₂ kl.1.2 - c₂ kl.1.1 * c₁ kl.1.2) := by
  rw [fgrp_commutator]
  apply FGrp.ext'
  · funext j; simp [embZ, liftP_zero]
  · funext kl; simp [embZ, cocycle, h₁, h₂]

private lemma psiMap_base (p d : ℕ) (M : Matrix (Fin d) (Fin d) (ZMod p)) (i : Fin d) :
    psiMap p d M (Pi.single i (1 : ZMod p), (0 : Skew p d)) =
      (fun j => M j i, fun kl => (p.choose 2 : ZMod p) * M kl.1.1 i * M kl.1.2 i) := by
  apply Prod.ext
  · funext j
    simp [psiMap, Pi.single_apply]
  · funext kl
    simp [psiMap, Pi.single_apply, mul_assoc]

private lemma psiMap_skew (p d : ℕ) (M : Matrix (Fin d) (Fin d) (ZMod p)) (ij : Idx d) :
    psiMap p d M ((0 : Fin d → ZMod p), Pi.single ij (1 : ZMod p)) =
      (0, fun kl => M kl.1.1 ij.1.1 * M kl.1.2 ij.1.2 - M kl.1.1 ij.1.2 * M kl.1.2 ij.1.1) := by
  apply Prod.ext
  · funext k; simp [psiMap]
  · funext kl; simp [psiMap, Pi.single_apply]

private lemma iso_acts_base (p d : ℕ) [hp : Fact p.Prime]
    (U₁ U₂ : Submodule (ZMod p) (WSpace p d))
    (φ : QGrp p d U₁ ≃* QGrp p d U₂)
    (g : Fin d → FGrp p d) (M : Matrix (Fin d) (Fin d) (ZMod p))
    (hg : ∀ i : Fin d, QuotientGroup.mk' (KSub p d U₂) (g i) =
      φ (QuotientGroup.mk' (KSub p d U₁) (genF p d i)))
    (hM : ∀ j i : Fin d, piMod p ((g i).v j) = M j i) (i : Fin d) :
    φ (QuotientGroup.mk' (KSub p d U₁) (embZ p d (Pi.single i (1 : ZMod p), (0 : Skew p d)))) =
      QuotientGroup.mk' (KSub p d U₂) (embZ p d (psiMap p d M (Pi.single i (1 : ZMod p), (0 : Skew p d)))) := by
  rw [← genF_pow_p, map_pow, map_pow, ← hg i, ← map_pow]
  refine congrArg (QuotientGroup.mk' (KSub p d U₂)) ?_
  rw [lift_pow_p_eq_embZ p d (g i) (fun j => M j i) (fun j => hM j i), psiMap_base]

private lemma iso_acts_skew (p d : ℕ) [hp : Fact p.Prime]
    (U₁ U₂ : Submodule (ZMod p) (WSpace p d))
    (φ : QGrp p d U₁ ≃* QGrp p d U₂)
    (g : Fin d → FGrp p d) (M : Matrix (Fin d) (Fin d) (ZMod p))
    (hg : ∀ i : Fin d, QuotientGroup.mk' (KSub p d U₂) (g i) =
      φ (QuotientGroup.mk' (KSub p d U₁) (genF p d i)))
    (hM : ∀ j i : Fin d, piMod p ((g i).v j) = M j i) (ij : Idx d) :
    φ (QuotientGroup.mk' (KSub p d U₁) (embZ p d ((0 : Fin d → ZMod p), Pi.single ij (1 : ZMod p)))) =
      QuotientGroup.mk' (KSub p d U₂) (embZ p d (psiMap p d M ((0 : Fin d → ZMod p), Pi.single ij (1 : ZMod p)))) := by
  rw [← genF_comm]
  simp only [map_mul, map_inv, ← hg]
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  refine congrArg (QuotientGroup.mk' (KSub p d U₂)) ?_
  rw [lift_comm_eq_embZ p d (g ij.1.1) (g ij.1.2)
    (fun k => M k ij.1.1) (fun k => M k ij.1.2) (fun k => hM k ij.1.1) (fun k => hM k ij.1.2),
    psiMap_skew]

private lemma iso_acts_sum (p d : ℕ) [hp : Fact p.Prime]
    (U₁ U₂ : Submodule (ZMod p) (WSpace p d))
    (φ : QGrp p d U₁ ≃* QGrp p d U₂)
    (M : Matrix (Fin d) (Fin d) (ZMod p))
    {ι : Type} (s : Finset ι) (f : ι → WSpace p d)
    (hf : ∀ i ∈ s, φ (QuotientGroup.mk' (KSub p d U₁) (embZ p d (f i))) =
      QuotientGroup.mk' (KSub p d U₂) (embZ p d (psiMap p d M (f i)))) :
    φ (QuotientGroup.mk' (KSub p d U₁) (embZ p d (∑ i ∈ s, f i))) =
      QuotientGroup.mk' (KSub p d U₂) (embZ p d (psiMap p d M (∑ i ∈ s, f i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embZ_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, embZ_add, map_add, embZ_add, map_mul, map_mul, map_mul,
      hf a (Finset.mem_insert_self a s), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma iso_acts_nsmul (p d : ℕ) [hp : Fact p.Prime]
    (U₁ U₂ : Submodule (ZMod p) (WSpace p d))
    (φ : QGrp p d U₁ ≃* QGrp p d U₂)
    (M : Matrix (Fin d) (Fin d) (ZMod p))
    (n : ℕ) (w : WSpace p d)
    (hw : φ (QuotientGroup.mk' (KSub p d U₁) (embZ p d w)) =
      QuotientGroup.mk' (KSub p d U₂) (embZ p d (psiMap p d M w))) :
    φ (QuotientGroup.mk' (KSub p d U₁) (embZ p d (n • w))) =
      QuotientGroup.mk' (KSub p d U₂) (embZ p d (psiMap p d M (n • w))) := by
  rw [embZ_nsmul, map_pow, map_pow, hw, ← map_pow, ← embZ_nsmul, map_nsmul]

private lemma iso_acts_as_psiMap (p d : ℕ) [hp : Fact p.Prime]
    (U₁ U₂ : Submodule (ZMod p) (WSpace p d))
    (φ : QGrp p d U₁ ≃* QGrp p d U₂)
    (g : Fin d → FGrp p d) (M : Matrix (Fin d) (Fin d) (ZMod p))
    (hg : ∀ i : Fin d, QuotientGroup.mk' (KSub p d U₂) (g i) =
      φ (QuotientGroup.mk' (KSub p d U₁) (genF p d i)))
    (hM : ∀ j i : Fin d, piMod p ((g i).v j) = M j i) :
    ∀ w : WSpace p d,
      φ (QuotientGroup.mk' (KSub p d U₁) (embZ p d w)) =
        QuotientGroup.mk' (KSub p d U₂) (embZ p d (psiMap p d M w)) := by
  intro ⟨u, a⟩
  have hl := iso_acts_sum p d U₁ U₂ φ M Finset.univ
    (fun i : Fin d => (u i).val • (Pi.single i (1 : ZMod p), (0 : Skew p d)))
    (fun i _ => iso_acts_nsmul p d U₁ U₂ φ M (u i).val _ (iso_acts_base p d U₁ U₂ φ g M hg hM i))
  have hr' := iso_acts_sum p d U₁ U₂ φ M Finset.univ
    (fun ij : Idx d => (a ij).val • ((0 : Fin d → ZMod p), Pi.single ij (1 : ZMod p)))
    (fun ij _ => iso_acts_nsmul p d U₁ U₂ φ M (a ij).val _ (iso_acts_skew p d U₁ U₂ φ g M hg hM ij))
  rw [wspace_decomp p d u a, embZ_add, map_add, embZ_add, map_mul, map_mul, map_mul, hl, hr']

private lemma comap_eq_of_iso (p d : ℕ) [hp : Fact p.Prime]
    (U₁ U₂ : Submodule (ZMod p) (WSpace p d))
    (φ : QGrp p d U₁ ≃* QGrp p d U₂) :
    ∃ M : Matrix.GeneralLinearGroup (Fin d) (ZMod p),
      U₁ = U₂.comap (psiMap p d M.1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  let q₁ : FGrp p d →* QGrp p d U₁ := QuotientGroup.mk' (KSub p d U₁)
  let q₂ : FGrp p d →* QGrp p d U₂ := QuotientGroup.mk' (KSub p d U₂)
  have hq₁ : Function.Surjective q₁ := QuotientGroup.mk'_surjective _
  have hq₂ : Function.Surjective q₂ := QuotientGroup.mk'_surjective _
  choose g hg using fun i : Fin d => hq₂ (φ (q₁ (genF p d i)))
  let M : Matrix (Fin d) (Fin d) (ZMod p) := Matrix.of fun j i => piMod p ((g i).v j)
  have hK₂_le : KSub p d U₂ ≤ (projV p d).ker := by
    rintro _ ⟨w, _, rfl⟩
    exact (mem_ker_projV_iff p d _).mpr ⟨w, rfl⟩
  let projQ₂ : QGrp p d U₂ →* Multiplicative (Fin d → ZMod p) :=
    QuotientGroup.lift (KSub p d U₂) (projV p d) hK₂_le
  have hprojQ₂_mk : ∀ x : FGrp p d, projQ₂ (q₂ x) = projV p d x := fun _ => rfl
  have hphi_ker : ∀ z ∈ Phi p (QGrp p d U₂), projQ₂ z = 1 := by
    intro z hz
    rw [← map_phi_of_surjective q₂ hq₂] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [phi_fgrp_eq_ker] at hx
    rw [hprojQ₂_mk]
    exact hx
  have hsurj : Function.Surjective M.mulVec := by
    intro t
    let x : FGrp p d := ⟨fun j => ((t j).val : ZMod (p ^ 2)), 0⟩
    have hxt : projV p d x = Multiplicative.ofAdd t := by
      change Multiplicative.ofAdd (fun j => piMod p ((t j).val : ZMod (p ^ 2))) = _
      congr 1; funext j
      rw [map_natCast, ZMod.natCast_zmod_val]
    obtain ⟨y, hy⟩ := hq₁ (φ.symm (q₂ x))
    have hφy : φ (q₁ y) = q₂ x := by
      rw [hy, MulEquiv.apply_symm_apply]
    let u : Fin d → ZMod p := fun i => piMod p (y.v i)
    let prodG : FGrp p d := ((List.finRange d).map (fun i => (genF p d i) ^ (u i).val)).prod
    have hprodV : projV p d prodG = projV p d y := by
      dsimp [prodG]
      rw [map_list_prod, List.map_map]
      have hterm : (fun i : Fin d => projV p d ((genF p d i) ^ (u i).val)) =
          fun i : Fin d => Multiplicative.ofAdd (Pi.single i (u i)) := by
        funext i
        rw [map_pow]
        change Multiplicative.ofAdd ((u i).val • fun j =>
          piMod p (Pi.single (M := fun _ => ZMod (p ^ 2)) i 1 j)) = _
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp [nsmul_eq_mul]
        · simp [Pi.single_eq_of_ne hj]
      change ((List.finRange d).map (fun i => projV p d ((genF p d i) ^ (u i).val))).prod = _
      rw [hterm]
      have hlist_add : ∀ (L : List (Fin d → ZMod p)),
          (L.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd L.sum := by
        intro L
        induction L with
        | nil => rfl
        | cons a L ih =>
          rw [List.map_cons, List.prod_cons, List.sum_cons, ih, ofAdd_add]
      have h1 : ((List.finRange d).map (fun i => Multiplicative.ofAdd (Pi.single i (u i)))).prod =
          Multiplicative.ofAdd ((List.finRange d).map (fun i => Pi.single i (u i))).sum := by
        rw [← hlist_add, List.map_map]
        rfl
      rw [h1]
      change Multiplicative.ofAdd ((List.finRange d).map (fun i => Pi.single i (u i))).sum =
        Multiplicative.ofAdd (fun j => piMod p (y.v j))
      congr 1
      have hsum : ((List.finRange d).map (fun i => Pi.single i (u i))).sum =
          ∑ i : Fin d, Pi.single i (u i) := by
        rw [← Fin.sum_univ_def]
      rw [hsum]
      funext j
      simp [u, Finset.sum_apply, Pi.single_apply]
    have hdiff : prodG⁻¹ * y ∈ Phi p (FGrp p d) := by
      rw [phi_fgrp_eq_ker, MonoidHom.mem_ker, map_mul, map_inv, hprodV, inv_mul_cancel]
    have hφdiff : projQ₂ (φ (q₁ (prodG⁻¹ * y))) = 1 := by
      apply hphi_ker
      rw [← map_phi_of_surjective φ.toMonoidHom φ.surjective,
        ← map_phi_of_surjective q₁ hq₁]
      exact ⟨q₁ (prodG⁻¹ * y), ⟨prodG⁻¹ * y, hdiff, rfl⟩, rfl⟩
    have hmul_eq : projQ₂ (φ (q₁ prodG)) = Multiplicative.ofAdd t := by
      have h1 : projQ₂ (φ (q₁ y)) = Multiplicative.ofAdd t := by
        rw [hφy, hprojQ₂_mk, hxt]
      have h2 : (projQ₂ (φ (q₁ prodG)))⁻¹ * projQ₂ (φ (q₁ y)) = 1 := by
        simpa [map_mul, map_inv] using hφdiff
      have h3 : projQ₂ (φ (q₁ prodG)) = projQ₂ (φ (q₁ y)) :=
        eq_of_inv_mul_eq_one h2
      exact h3.trans h1
    have hprod_eval : projQ₂ (φ (q₁ prodG)) = Multiplicative.ofAdd (M.mulVec u) := by
      dsimp [prodG]
      rw [map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
      have hgi : (fun i : Fin d => projQ₂ (φ (q₁ ((genF p d i) ^ (u i).val)))) =
          fun i : Fin d => Multiplicative.ofAdd (fun j => M j i * u i) := by
        funext i
        rw [map_pow, map_pow, map_pow, ← hg i, hprojQ₂_mk]
        change Multiplicative.ofAdd ((u i).val • fun j => piMod p ((g i).v j)) = _
        congr 1; funext j
        simp [M, nsmul_eq_mul, mul_comm]
      change ((List.finRange d).map (fun i => projQ₂ (φ (q₁ ((genF p d i) ^ (u i).val))))).prod = _
      rw [hgi]
      have hlist_add : ∀ (L : List (Fin d → ZMod p)),
          (L.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd L.sum := by
        intro L
        induction L with
        | nil => rfl
        | cons a L ih =>
          rw [List.map_cons, List.prod_cons, List.sum_cons, ih, ofAdd_add]
      have h1 : ((List.finRange d).map (fun i => Multiplicative.ofAdd (fun j => M j i * u i))).prod =
          Multiplicative.ofAdd ((List.finRange d).map (fun i => fun j => M j i * u i)).sum := by
        rw [← hlist_add, List.map_map]
        rfl
      rw [h1]
      congr 1
      have hsum : ((List.finRange d).map (fun i => fun j => M j i * u i)).sum =
          ∑ i : Fin d, fun j => M j i * u i := by
        rw [← Fin.sum_univ_def]
      rw [hsum]
      funext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine ⟨u, ?_⟩
    exact Multiplicative.ofAdd.injective (hprod_eval.symm.trans hmul_eq)
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨(LinearMap.injective_iff_surjective (f := Matrix.toLin' M)).mpr hsurj, hsurj⟩
  let e := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  let N : Matrix (Fin d) (Fin d) (ZMod p) := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
      N, Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
      N, Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply v
  let Mgl : Matrix.GeneralLinearGroup (Fin d) (ZMod p) := ⟨M, N, hMN, hNM⟩
  have hact : ∀ w : WSpace p d, φ (q₁ (embZ p d w)) = q₂ (embZ p d (psiMap p d M w)) :=
    iso_acts_as_psiMap p d U₁ U₂ φ g M hg (fun _ _ => rfl)
  refine ⟨Mgl, ?_⟩
  ext w
  simp only [Submodule.mem_comap]
  have hMgl : Mgl.1 = M := rfl
  rw [hMgl]
  have h1 : w ∈ U₁ ↔ q₁ (embZ p d w) = 1 := by
    rw [← mem_KSub_iff p d U₁ w]
    exact (QuotientGroup.eq_one_iff _).symm
  have h2 : psiMap p d M w ∈ U₂ ↔ q₂ (embZ p d (psiMap p d M w)) = 1 := by
    rw [← mem_KSub_iff p d U₂ (psiMap p d M w)]
    exact (QuotientGroup.eq_one_iff _).symm
  rw [h1, h2, ← hact w]
  exact ⟨fun h => by rw [h, map_one], fun h => φ.injective (h.trans (map_one φ).symm)⟩

/-! ### Part G: Linear-independent tuple counting, `|GL_d|`, and Grassmannian `Gr(3, m)` -/

private abbrev LI (p n k : ℕ) :=
  {f : Fin k → (Fin n → ZMod p) // LinearIndependent (ZMod p) f}

private lemma natCard_LI (p n k : ℕ) [hp : Fact p.Prime] :
    Nat.card (LI p n k) = ∏ i : Fin k, (p ^ n - p ^ i.val) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  induction k with
  | zero =>
    have h1 : Nat.card (LI p n 0) = 1 := by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, linearIndependent_empty_type⟩, fun x => ?_⟩
      apply Subtype.ext; funext i; exact Fin.elim0 i
    rw [h1]
    simp
  | succ k ih =>
    let e : LI p n (k + 1) ≃
        Σ f : LI p n k, {v : Fin n → ZMod p // v ∉ Submodule.span (ZMod p) (Set.range f.1)} :=
      { toFun := fun f =>
          ⟨⟨fun i => f.1 i.castSucc, f.2.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
           ⟨f.1 (Fin.last k), by
             intro hmem
             have hnot := (linearIndependent_iff_notMem_span.mp f.2) (Fin.last k)
             apply hnot
             refine Submodule.span_mono ?_ hmem
             rintro _ ⟨i, rfl⟩
             exact ⟨i.castSucc, ⟨Set.mem_univ _, Fin.castSucc_ne_last i⟩, rfl⟩⟩⟩
        invFun := fun ⟨f, v⟩ =>
          ⟨Fin.snoc (α := fun _ => Fin n → ZMod p) f.1 v.1, by
            rw [linearIndependent_finSnoc]
            exact ⟨f.2, v.2⟩⟩
        left_inv := fun f => by
          apply Subtype.ext
          exact Fin.snoc_init_self f.1
        right_inv := fun ⟨f, v⟩ => by
          have hf_fun : (fun i => Fin.snoc (α := fun _ => Fin n → ZMod p) f.1 v.1 i.castSucc) = f.1 := by
            funext i; simp [Fin.snoc_castSucc]
          have hf_eq : (⟨fun i => Fin.snoc (α := fun _ => Fin n → ZMod p) f.1 v.1 i.castSucc,
              (linearIndependent_finSnoc.mpr ⟨f.2, v.2⟩).comp Fin.castSucc
                (Fin.castSucc_injective k)⟩ : LI p n k) = f :=
            Subtype.ext hf_fun
          refine Sigma.ext hf_eq ?_
          dsimp only
          refine (Subtype.heq_iff_coe_eq (fun _ => by rw [hf_fun])).mpr ?_
          simp [Fin.snoc_last] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.prod_univ_castSucc]
    have hfiber : ∀ f : LI p n k,
        Fintype.card {v : Fin n → ZMod p // v ∉ Submodule.span (ZMod p) (Set.range f.1)} =
          p ^ n - p ^ k := by
      intro f
      let S := Submodule.span (ZMod p) (Set.range f.1)
      have hScard : Fintype.card S = p ^ k := by
        have hfr : Module.finrank (ZMod p) S = k := by
          simpa [S] using finrank_span_eq_card f.2
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p),
          Nat.card_zmod, hfr]
      have htot : Fintype.card (Fin n → ZMod p) = p ^ n := by
        simp [ZMod.card]
      have hcomp := Fintype.card_subtype_compl (fun v : Fin n → ZMod p => v ∈ S)
      simp [S, htot, hScard] at hcomp ⊢
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, ih]
    rfl

private lemma card_GL_le (p d : ℕ) [hp : Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) ≤
      ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← natCard_LI p d d, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : Matrix.GeneralLinearGroup (Fin d) (ZMod p) → LI p d d := fun A =>
    ⟨fun i => A.1.col i, by
      have hdet : A.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit).ne_zero
      have hli := Matrix.linearIndependent_cols_of_det_ne_zero hdet
      simpa using hli⟩
  refine Fintype.card_le_of_injective f ?_
  intro A B hAB
  apply Units.ext
  ext j i
  exact congrFun (congrFun (congrArg Subtype.val hAB) i) j

private abbrev Gr (p m r : ℕ) :=
  {U : Submodule (ZMod p) (Fin m → ZMod p) // Module.finrank (ZMod p) U = r}

private lemma natCard_Gr_mul (p m r : ℕ) [hp : Fact p.Prime] :
    Nat.card (Gr p m r) * Nat.card (LI p r r) = Nat.card (LI p m r) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let spanOf : LI p m r → Gr p m r := fun f =>
    ⟨Submodule.span (ZMod p) (Set.range f.1), by simpa using finrank_span_eq_card f.2⟩
  have hfiber : ∀ V : Gr p m r,
      Fintype.card {f : LI p m r // spanOf f = V} = Fintype.card (LI p r r) := by
    intro V
    have hfr : Module.finrank (ZMod p) V.1 = Module.finrank (ZMod p) (Fin r → ZMod p) := by
      rw [V.2, Module.finrank_fin_fun]
    let eV : V.1 ≃ₗ[ZMod p] (Fin r → ZMod p) := LinearEquiv.ofFinrankEq _ _ hfr
    let ef : {f : LI p m r // spanOf f = V} ≃ LI p r r :=
      { toFun := fun f =>
          ⟨fun i => eV ⟨f.1.1 i, by
              have hmem : f.1.1 i ∈ (spanOf f.1).1 :=
                Submodule.subset_span ⟨i, rfl⟩
              rw [f.2] at hmem
              exact hmem⟩,
           by
             have hf2 := f.1.2
             have hsub : LinearIndependent (ZMod p) (fun i => (⟨f.1.1 i, by
                 have hmem : f.1.1 i ∈ (spanOf f.1).1 := Submodule.subset_span ⟨i, rfl⟩
                 rw [f.2] at hmem; exact hmem⟩ : V.1)) := by
               rw [Fintype.linearIndependent_iff] at hf2 ⊢
               intro g hg i
               apply hf2 g _ i
               have := congrArg Subtype.val hg
               simpa using this
             exact (LinearMap.linearIndependent_iff_of_injOn eV.toLinearMap
               eV.injective.injOn).mpr hsub⟩
        invFun := fun g =>
          ⟨⟨fun i => (eV.symm (g.1 i)).1, by
             have h1 : LinearIndependent (ZMod p) (fun i => eV.symm (g.1 i)) :=
               (LinearMap.linearIndependent_iff_of_injOn eV.symm.toLinearMap
                 eV.symm.injective.injOn).mpr g.2
             rw [Fintype.linearIndependent_iff] at h1 ⊢
             intro c hc i
             apply h1 c _ i
             apply Subtype.ext
             simpa using hc⟩,
           by
             apply Subtype.ext
             apply Submodule.eq_of_le_of_finrank_eq
             · rw [Submodule.span_le]
               rintro _ ⟨i, rfl⟩
               exact (eV.symm (g.1 i)).2
             · rw [V.2]
               have hli : LinearIndependent (ZMod p) (fun i => (eV.symm (g.1 i)).1) := by
                 have h1 : LinearIndependent (ZMod p) (fun i => eV.symm (g.1 i)) :=
                   (LinearMap.linearIndependent_iff_of_injOn eV.symm.toLinearMap
                     eV.symm.injective.injOn).mpr g.2
                 rw [Fintype.linearIndependent_iff] at h1 ⊢
                 intro c hc i
                 apply h1 c _ i
                 apply Subtype.ext
                 simpa using hc
               simpa using finrank_span_eq_card hli⟩
        left_inv := fun f => by
          apply Subtype.ext; apply Subtype.ext; funext i
          simp
        right_inv := fun g => by
          apply Subtype.ext; funext i
          simp }
    exact Fintype.card_congr ef
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := spanOf)
    (s := (Finset.univ : Finset (LI p m r))) (t := (Finset.univ : Finset (Gr p m r)))
    (fun _ _ => Finset.mem_univ _)
  have hsum' : Fintype.card (LI p m r) =
      ∑ V : Gr p m r, Fintype.card {f : LI p m r // spanOf f = V} := by
    rw [← Finset.card_univ, hsum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [← Fintype.card_subtype]
  rw [hsum']
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private def perpSub (p m : ℕ) (V : Submodule (ZMod p) (Fin m → ZMod p)) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := {x | ∀ v ∈ V, dotProduct v x = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun hx hy v hv => by rw [dotProduct_add, hx v hv, hy v hv, add_zero]
  smul_mem' := fun c _ hx v hv => by rw [dotProduct_smul, hx v hv, smul_zero]

private lemma finrank_perpSub (p m : ℕ) [hp : Fact p.Prime]
    (V : Submodule (ZMod p) (Fin m → ZMod p)) :
    Module.finrank (ZMod p) (perpSub p m V) + Module.finrank (ZMod p) V = m := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let r := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let T : (Fin m → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) :=
    { toFun := fun x j => dotProduct (b j).1 x
      map_add' := fun x y => by funext j; exact dotProduct_add _ _ _
      map_smul' := fun c x => by funext j; exact dotProduct_smul _ _ _ }
  have hker : LinearMap.ker T = perpSub p m V := by
    ext x
    simp only [LinearMap.mem_ker, perpSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, funext_iff, Pi.zero_apply]
    constructor
    · intro hx v hv
      have hv_eq : v = ∑ j : Fin r, (b.repr ⟨v, hv⟩ j) • (b j).1 := by
        have h1 : (∑ j : Fin r, (b.repr ⟨v, hv⟩ j) • b j : V) = ⟨v, hv⟩ := b.sum_repr ⟨v, hv⟩
        have h2 := congrArg Subtype.val h1
        rw [AddSubmonoidClass.coe_finsetSum] at h2
        exact h2.symm
      rw [hv_eq, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hxj : dotProduct (b j).1 x = 0 := hx j
      rw [smul_dotProduct, hxj, smul_zero]
    · intro hx j
      exact hx (b j).1 (b j).2
  have hsurj : Function.Surjective T := by
    by_contra hns
    -- Any proper subspace of `Fin r → ZMod p` has a nonzero annihilator functional
    obtain ⟨f, hf_ne, hf_zero⟩ : ∃ f : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p,
        f ≠ 0 ∧ ∀ y ∈ LinearMap.range T, f y = 0 := by
      have hnt : Nontrivial ((Fin r → ZMod p) ⧸ LinearMap.range T) := by
        rw [Submodule.Quotient.nontrivial_iff]
        intro htop
        exact hns (LinearMap.range_eq_top.mp htop)
      have hpos : 0 < Module.finrank (ZMod p) ((Fin r → ZMod p) ⧸ LinearMap.range T) :=
        Module.finrank_pos
      let bQ := Module.finBasis (ZMod p) ((Fin r → ZMod p) ⧸ LinearMap.range T)
      let i0 : Fin (Module.finrank (ZMod p) ((Fin r → ZMod p) ⧸ LinearMap.range T)) := ⟨0, hpos⟩
      let g : ((Fin r → ZMod p) ⧸ LinearMap.range T) →ₗ[ZMod p] ZMod p := bQ.coord i0
      refine ⟨g.comp (LinearMap.range T).mkQ, ?_, fun y hy => ?_⟩
      · intro h0
        have h1 : g (bQ i0) = 1 := by simp [g]
        have h2 : g (bQ i0) = 0 := by
          obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (LinearMap.range T) (bQ i0)
          have hcomp := LinearMap.congr_fun h0 y
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply] at hcomp
          rw [hy] at hcomp
          exact hcomp
        rw [h1] at h2
        exact one_ne_zero h2
      · simp [(Submodule.Quotient.mk_eq_zero (LinearMap.range T)).mpr hy]
    let c : Fin r → ZMod p := fun j => f (Pi.single j 1)
    have hc_ne : c ≠ 0 := by
      intro hc
      apply hf_ne
      apply LinearMap.ext
      intro y
      have hy : y = ∑ j : Fin r, y j • Pi.single j (1 : ZMod p) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, show f (Pi.single j 1) = c j from rfl, hc, Pi.zero_apply, smul_zero]
    have hcomb : ∑ j : Fin r, c j • (b j).1 = 0 := by
      funext i
      have h0 : f (T (Pi.single i 1)) = 0 := hf_zero _ ⟨Pi.single i 1, rfl⟩
      have hT : T (Pi.single i 1) = ∑ j : Fin r, (b j).1 i • Pi.single j (1 : ZMod p) := by
        funext k
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp [Finset.sum_ite_eq]
      rw [hT, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa [c, Finset.sum_apply, mul_comm] using h0
    have hli := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have hc0 : ∀ j, c j = 0 :=
      hli c (Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]
        exact hcomb))
    exact hc_ne (funext hc0)
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun, hker] at hrn
  omega

private lemma perpSub_involutive (p m : ℕ) [hp : Fact p.Prime]
    (V : Submodule (ZMod p) (Fin m → ZMod p)) :
    perpSub p m (perpSub p m V) = V := by
  apply (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro v hv w hw
    rw [dotProduct_comm]
    exact hw v hv
  · have h1 := finrank_perpSub p m V
    have h2 := finrank_perpSub p m (perpSub p m V)
    omega

private lemma natCard_Gr_symm (p m r : ℕ) [hp : Fact p.Prime] (hr : r ≤ m) :
    Nat.card (Gr p m (m - r)) = Nat.card (Gr p m r) := by
  let e : Gr p m r ≃ Gr p m (m - r) :=
    { toFun := fun V => ⟨perpSub p m V.1, by
        have h := finrank_perpSub p m V.1
        rw [V.2] at h; omega⟩
      invFun := fun W => ⟨perpSub p m W.1, by
        have h := finrank_perpSub p m W.1
        rw [W.2] at h; omega⟩
      left_inv := fun V => Subtype.ext (perpSub_involutive p m V.1)
      right_inv := fun W => Subtype.ext (perpSub_involutive p m W.1) }
  exact (Nat.card_congr e).symm

/-! ### Part H: Master Higman Pigeonhole Theorem -/

private lemma not_hasGnu_of_counting (p d r : ℕ) [hp : Fact p.Prime]
    (hr : r ≤ d + Fintype.card (Idx d))
    (hineq : p ^ (d + r) * (∏ i : Fin d, (p ^ d - p ^ i.val)) *
      (∏ i : Fin r, (p ^ r - p ^ i.val)) <
      ∏ i : Fin r, (p ^ (d + Fintype.card (Idx d)) - p ^ i.val)) :
    ¬ OMA.S_mo_46444.HasGnu (p ^ (d + r)) (p ^ (d + r)) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  intro hgnu
  obtain ⟨G, hGgrp, hGcard, _, hGcov⟩ := hgnu
  let m := d + Fintype.card (Idx d)
  have hm_fr : Module.finrank (ZMod p) (WSpace p d) = Module.finrank (ZMod p) (Fin m → ZMod p) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi, Module.finrank_fin_fun]
  let eW : WSpace p d ≃ₗ[ZMod p] (Fin m → ZMod p) := LinearEquiv.ofFinrankEq _ _ hm_fr
  let SubM := {U : Submodule (ZMod p) (WSpace p d) // Module.finrank (ZMod p) U = m - r}
  have hSubM_card : Nat.card SubM = Nat.card (Gr p m (m - r)) := by
    let eSub : SubM ≃ Gr p m (m - r) :=
      { toFun := fun U => ⟨U.1.map eW.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq, U.2]⟩
        invFun := fun V => ⟨V.1.map eW.symm.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq, V.2]⟩
        left_inv := fun U => by
          apply Subtype.ext
          ext w
          simp
        right_inv := fun V => by
          apply Subtype.ext
          ext w
          simp }
    exact Nat.card_congr eSub
  have hcovU : ∀ U : SubM, ∃ t : Fin (p ^ (d + r)), Nonempty (QGrp p d U.1 ≃* G t) := fun U =>
    hGcov (QGrp p d U.1) (card_QGrp p d r U.1 hr U.2)
  choose idx hidx using hcovU
  have hfiber_le : ∀ t : Fin (p ^ (d + r)),
      (Finset.univ.filter (fun U : SubM => idx U = t)).card ≤
        Fintype.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := by
    intro t
    by_cases hne : (Finset.univ.filter (fun U : SubM => idx U = t)).Nonempty
    · obtain ⟨U₀, hU₀⟩ := hne
      have ht₀ : idx U₀ = t := (Finset.mem_filter.mp hU₀).2
      let cover : Matrix.GeneralLinearGroup (Fin d) (ZMod p) → Submodule (ZMod p) (WSpace p d) :=
        fun M => U₀.1.comap (psiMap p d M.1)
      have hsub : (Finset.univ.filter (fun U : SubM => idx U = t)).image Subtype.val ⊆
          Finset.univ.image cover := by
        intro V hV
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV
        have hUt : idx U = t := (Finset.mem_filter.mp hU).2
        have h1 : Nonempty (QGrp p d U.1 ≃* G t) := hUt ▸ hidx U
        have h2 : Nonempty (QGrp p d U₀.1 ≃* G t) := ht₀ ▸ hidx U₀
        obtain ⟨φ₁⟩ := h1
        obtain ⟨φ₂⟩ := h2
        obtain ⟨M, hM⟩ := comap_eq_of_iso p d U.1 U₀.1 (φ₁.trans φ₂.symm)
        exact Finset.mem_image.mpr ⟨M, Finset.mem_univ M, hM.symm⟩
      calc
        (Finset.univ.filter (fun U : SubM => idx U = t)).card
            = ((Finset.univ.filter (fun U : SubM => idx U = t)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (Finset.univ.image cover).card := Finset.card_le_card hsub
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = Fintype.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := Finset.card_univ
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have htotal : Nat.card SubM ≤
      p ^ (d + r) * Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hpart : Fintype.card SubM =
        ∑ t : Fin (p ^ (d + r)), (Finset.univ.filter (fun U : SubM => idx U = t)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    calc
      ∑ t : Fin (p ^ (d + r)), (Finset.univ.filter (fun U : SubM => idx U = t)).card
          ≤ ∑ _t : Fin (p ^ (d + r)), Fintype.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) :=
            Finset.sum_le_sum fun t _ => hfiber_le t
      _ = p ^ (d + r) * Fintype.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := by
            simp
  rw [hSubM_card, natCard_Gr_symm p m r hr] at htotal
  have hmul_le : Nat.card (Gr p m r) * Nat.card (LI p r r) ≤
      p ^ (d + r) * (∏ i : Fin d, (p ^ d - p ^ i.val)) * (∏ i : Fin r, (p ^ r - p ^ i.val)) := by
    rw [natCard_LI p r r]
    have hgl := card_GL_le p d
    have h1 : Nat.card (Gr p m r) ≤ p ^ (d + r) * ∏ i : Fin d, (p ^ d - p ^ i.val) :=
      le_trans htotal (Nat.mul_le_mul_left _ hgl)
    exact Nat.mul_le_mul_right _ h1
  rw [natCard_Gr_mul, natCard_LI p m r] at hmul_le
  exact not_lt_of_ge hmul_le hineq

/-! ### Part I: Arithmetic instantiation for `k ≥ 8` (all primes `p`) and `(p = 2, k = 7)` -/

theorem not_hasGnu_two_pow_seven :
    ¬ OMA.S_mo_46444.HasGnu (2 ^ 7) (2 ^ 7) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : 4 + Fintype.card (Idx 4) = 10 := by
    rw [d_add_card_idx 4]
  have hr : 3 ≤ 4 + Fintype.card (Idx 4) := by omega
  have hineq : 2 ^ (4 + 3) * (∏ i : Fin 4, (2 ^ 4 - 2 ^ i.val)) *
      (∏ i : Fin 3, (2 ^ 3 - 2 ^ i.val)) <
      ∏ i : Fin 3, (2 ^ (4 + Fintype.card (Idx 4)) - 2 ^ i.val) := by
    rw [hm]
    norm_num [Fin.prod_univ_four, Fin.prod_univ_three]
  exact not_hasGnu_of_counting 2 4 3 hr hineq

private lemma prod_sub_le_pow (p d : ℕ) :
    ∏ i : Fin d, (p ^ d - p ^ i.val) ≤ p ^ (d * d) := by
  calc
    ∏ i : Fin d, (p ^ d - p ^ i.val) ≤ ∏ _i : Fin d, p ^ d :=
      Finset.prod_le_prod' fun i _ => Nat.sub_le _ _
    _ = p ^ (d * d) := by
      simp [Finset.prod_const, ← pow_mul]

private lemma factor_ratio_gt (p m a : ℕ) (hp : 2 ≤ p) (ha3 : a ≤ 2) (hm : 4 ≤ m) :
    p ^ (m - 3) * (p ^ 3 - p ^ a) < p ^ m - p ^ a := by
  have h1 : 1 < p ^ (m - 3) := by
    have hpow : p ^ 1 ≤ p ^ (m - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : p ^ 1 = p := pow_one p
    omega
  have h2 : 0 < p ^ a := pow_pos (by omega) a
  have h3' : p ^ a ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : p ^ (m - 3) * p ^ 3 = p ^ m := by
    rw [← pow_add]; congr 1; omega
  have h5 : p ^ a ≤ p ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  zify [h3', h5]
  have h4z : ((p : ℤ) ^ (m - 3)) * ((p : ℤ) ^ 3) = (p : ℤ) ^ m := by exact_mod_cast h4
  have h1z : (1 : ℤ) < (p : ℤ) ^ (m - 3) := by exact_mod_cast h1
  have h2z : (0 : ℤ) < (p : ℤ) ^ a := by exact_mod_cast h2
  nlinarith

theorem not_hasGnu_of_eight_le (p k : ℕ) (hp : p.Prime) (hk : 8 ≤ k) :
    ¬ OMA.S_mo_46444.HasGnu (p ^ k) (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  let d := k - 3
  have hd : 5 ≤ d := by omega
  have hk_eq : d + 3 = k := by omega
  rw [← hk_eq]
  have hm_eq : d + Fintype.card (Idx d) = d * (d + 1) / 2 := d_add_card_idx d
  let m := d + Fintype.card (Idx d)
  have h2m : 2 * m = d * (d + 1) := by
    change 2 * (d + Fintype.card (Idx d)) = d * (d + 1)
    have h := card_idx_mul_two d
    have hsub : d * (d - 1) + 2 * d = d * (d + 1) := by
      cases d with
      | zero => omega
      | succ d' =>
        have : d' + 1 - 1 = d' := by omega
        rw [this]
        ring
    omega
  have hm15 : 15 ≤ m := by
    have : 30 ≤ d * (d + 1) := by nlinarith
    omega
  have hr : 3 ≤ m := by omega
  have hpow_exp : d + 3 + d * d ≤ 3 * (m - 3) := by
    have hle2 : 2 * (d + 3 + d * d) + 18 ≤ 6 * m := by nlinarith
    omega
  have hpow_le : p ^ (d + 3) * p ^ (d * d) ≤ p ^ (3 * (m - 3)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp.pos hpow_exp
  have h3prod : p ^ (3 * (m - 3)) * (∏ i : Fin 3, (p ^ 3 - p ^ i.val)) <
      ∏ i : Fin 3, (p ^ m - p ^ i.val) := by
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    have hf0 := factor_ratio_gt p m 0 hp.two_le (by omega) (by omega)
    have hf1 := factor_ratio_gt p m 1 hp.two_le (by omega) (by omega)
    have hf2 := factor_ratio_gt p m 2 hp.two_le (by omega) (by omega)
    have hsplit : p ^ (3 * (m - 3)) = p ^ (m - 3) * p ^ (m - 3) * p ^ (m - 3) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hsplit]
    have h12 : (p ^ (m - 3) * (p ^ 3 - p ^ 0)) * (p ^ (m - 3) * (p ^ 3 - p ^ 1)) <
        (p ^ m - p ^ 0) * (p ^ m - p ^ 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hf0 hf1
    have h123 : ((p ^ (m - 3) * (p ^ 3 - p ^ 0)) * (p ^ (m - 3) * (p ^ 3 - p ^ 1))) *
        (p ^ (m - 3) * (p ^ 3 - p ^ 2)) <
        ((p ^ m - p ^ 0) * (p ^ m - p ^ 1)) * (p ^ m - p ^ 2) :=
      Nat.mul_lt_mul_of_lt_of_lt h12 hf2
    calc
      p ^ (m - 3) * p ^ (m - 3) * p ^ (m - 3) * ((p ^ 3 - p ^ 0) * (p ^ 3 - p ^ 1) * (p ^ 3 - p ^ 2))
          = ((p ^ (m - 3) * (p ^ 3 - p ^ 0)) * (p ^ (m - 3) * (p ^ 3 - p ^ 1))) *
              (p ^ (m - 3) * (p ^ 3 - p ^ 2)) := by ring
      _ < (p ^ m - p ^ 0) * (p ^ m - p ^ 1) * (p ^ m - p ^ 2) := h123
  have hineq : p ^ (d + 3) * (∏ i : Fin d, (p ^ d - p ^ i.val)) *
      (∏ i : Fin 3, (p ^ 3 - p ^ i.val)) <
      ∏ i : Fin 3, (p ^ m - p ^ i.val) := by
    calc
      p ^ (d + 3) * (∏ i : Fin d, (p ^ d - p ^ i.val)) * (∏ i : Fin 3, (p ^ 3 - p ^ i.val))
          ≤ (p ^ (d + 3) * p ^ (d * d)) * (∏ i : Fin 3, (p ^ 3 - p ^ i.val)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (prod_sub_le_pow p d))
      _ ≤ p ^ (3 * (m - 3)) * (∏ i : Fin 3, (p ^ 3 - p ^ i.val)) :=
            Nat.mul_le_mul_right _ hpow_le
      _ < ∏ i : Fin 3, (p ^ m - p ^ i.val) := h3prod
  exact not_hasGnu_of_counting p d 3 hr hineq

end OMA.R_mo_46444_R2_H3_R1.Higman

namespace OMA.R_mo_46444_R2_H3_R1

/-- H1: no fourth power of a prime satisfies `gnu(p ^ 4) = p ^ 4` (Hoelder 1893). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ¬ OMA.S_mo_46444.HasGnu (p ^ 4) (p ^ 4)

/-- H2: no fifth power of a prime satisfies `gnu(p ^ 5) = p ^ 5` (Bagnera 1898 / Bender 1927). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ¬ OMA.S_mo_46444.HasGnu (p ^ 5) (p ^ 5)

/-- H3: no `p ^ 6` (any prime `p`) or `p ^ 7` (odd prime `p >= 3`) satisfies
`gnu(p ^ k) = p ^ k` (James 1980; O'Brien-Vaughan-Lee 2005). -/
def H3 : Prop :=
  ∀ p k : ℕ, p.Prime → (k = 6 ∨ (k = 7 ∧ 3 ≤ p)) → ¬ OMA.S_mo_46444.HasGnu (p ^ k) (p ^ k)

/-- Combining the proved cases `k = 3`, `(p = 2, k = 7)`, and `k >= 8` with the three
finite-exponent hypotheses `H1`, `H2`, `H3` implies `OMA.R_mo_46444_R2.H3`. -/
theorem main : H1 → H2 → H3 → OMA.R_mo_46444_R2.H3 := by
  intro h1 h2 h3 n _hn ⟨p, k, hp, hk3, hne⟩ _hnc
  subst hne
  by_cases hk8 : 8 ≤ k
  · exact Higman.not_hasGnu_of_eight_le p k hp hk8
  · interval_cases k
    · exact Cube.not_hasGnu_prime_cube p hp
    · exact h1 p hp
    · exact h2 p hp
    · exact h3 p 6 hp (Or.inl rfl)
    · by_cases hp2 : p = 2
      · subst hp2
        exact Higman.not_hasGnu_two_pow_seven
      · have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        exact h3 p 7 hp (Or.inr ⟨rfl, hp3⟩)

end OMA.R_mo_46444_R2_H3_R1
