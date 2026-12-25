import Mathlib

/-- Unnormalized symmetric mean: `∑ σ : Equiv.Perm (Fin n), ∏ i, z i ^ p (σ i)`. -/
noncomputable def symmMean {n : ℕ} (z p : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, z i ^ p (σ i)

/-- `Majorizes q p` means `p` majorizes `q` (`q ≺ p`):
    decreasing rearrangements `q↓`, `p↓` satisfy `∑_{i<k} q↓ i ≤ ∑_{i<k} p↓ i` for all `k`
    and `∑ i, q i = ∑ i, p i`. -/
def Majorizes {n : ℕ} (q p : Fin n → ℝ) : Prop :=
  ∃ (σp σq : Equiv.Perm (Fin n)),
    Antitone (p ∘ σp) ∧ Antitone (q ∘ σq) ∧
    (∀ k : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), q (σq i)) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), p (σp i))) ∧
    (∑ i : Fin n, q i = ∑ i : Fin n, p i)

def PermEq {n : ℕ} (q p : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), q = p ∘ σ

/-- **Muirhead's inequality (1903), full equivalence + equality characterization.** -/
theorem muirhead_full {n : ℕ} (q p : Fin n → ℝ) :
    ((∀ z : Fin n → ℝ, (∀ i, 0 < z i) → symmMean z q ≤ symmMean z p) ↔ Majorizes q p) ∧
    (Majorizes q p → ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      (symmMean z q = symmMean z p ↔ PermEq q p ∨ ∀ i j, z i = z j)) := by
  sorry
