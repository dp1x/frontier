import FormalConjectures.ErdosProblems.«961»

/-!
# Reduction: Erdős 961, Jutila–Ramachandra–Shorey upper bound

The target is the big-O upper bound

  `(fun k => (f k : ℝ)) =O[atTop] fun k => log (log (log k)) / log (log k) * (k / log k)`

where `f k` is the least `n` such that every `n` consecutive integers above `k`
contain an integer that is not `(k + 1)`-smooth (i.e. has a prime factor `> k`).

The reduction isolates two components.

* `H1` is the arithmetic core.  It states that eventually there is a length `n`,
  bounded by `k / (log k * log log k)`, such that every interval of `n`
  consecutive integers above `k` contains fewer than `n` numbers all of whose
  prime factors are below `k + 1`.  A counting estimate of this shape is exactly
  the smooth-numbers input of the Jutila–Ramachandra–Shorey argument.  Through
  the pigeonhole principle it gives `Erdos961Prop k n`, and hence `f k ≤ n` by
  the definition of `f` as an infimum.
* `H2` is the elementary asymptotic comparison of `k / (log k * log log k)`
  with the target comparison function.  It is a purely real-analysis statement
  about logarithms, independent of `f`.

The assembly below proves the target from these two components; every step of
the assembly is fully discharged.
-/

namespace OMA.R_Erdos961_erdos_961_variants_jutila_ramachandra_shorey_upper_bound.R1

open Filter Asymptotics

/-- Arithmetic core: eventually there is a length `n`, at most
`k / (log k * log log k)`, such that every interval of `n` consecutive integers
above `k` contains fewer than `n` numbers that are `(k + 1)`-smooth. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
    (n : ℝ) ≤ (k : ℝ) / Real.log k / Real.log (Real.log k) ∧
      ∀ m ≥ k + 1,
        ((Finset.Ico m (m + n)).filter (fun i => i ∈ Nat.smoothNumbers (k + 1))).card < n

/-- Elementary comparison: the intermediate length is big-O of the target
comparison function. -/
def H2 : Prop :=
  (fun k : ℕ => (k : ℝ) / Real.log k / Real.log (Real.log k)) =O[atTop]
    fun k : ℕ =>
      Real.log (Real.log (Real.log k)) / Real.log (Real.log k) * ((k : ℝ) / Real.log k)

/-- For `k > 0`, `f k` is at most any `n` satisfying `Erdos961Prop k n`. -/
lemma f_le_of_erdos961Prop {k n : ℕ} (hk : 0 < k) (h : Erdos961.Erdos961Prop k n) :
    Erdos961.f k ≤ n := by
  have hf : Erdos961.f k = sInf {n : ℕ | Erdos961.Erdos961Prop k n} := by
    simp only [Erdos961.f]
    rw [if_pos hk]
  rw [hf]
  exact Nat.sInf_le h

/-- If every interval of `n` consecutive integers above `k` contains fewer than
`n` smooth numbers, then `Erdos961Prop k n` holds. -/
lemma erdos961Prop_of_card {k n : ℕ}
    (h : ∀ m ≥ k + 1,
      ((Finset.Ico m (m + n)).filter (fun i => i ∈ Nat.smoothNumbers (k + 1))).card < n) :
    Erdos961.Erdos961Prop k n := by
  intro m hm
  by_contra hcon
  have hcon' : ∀ i, i ∈ Set.Ico m (m + n) → i ∈ Nat.smoothNumbers (k + 1) := by
    intro i hi
    by_contra hi'
    exact hcon ⟨i, hi, hi'⟩
  have hfilter : ((Finset.Ico m (m + n)).filter
      (fun i => i ∈ Nat.smoothNumbers (k + 1))) = Finset.Ico m (m + n) :=
    Finset.filter_true_of_mem fun i hi =>
      hcon' i (Set.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2⟩)
  have hcard : ((Finset.Ico m (m + n)).filter
      (fun i => i ∈ Nat.smoothNumbers (k + 1))).card = n := by
    rw [hfilter]
    simp
  omega

theorem main :
    H1 → H2 → type_of% @Erdos961.erdos_961.variants.jutila_ramachandra_shorey_upper_bound := by
  intro h1 h2
  have h1O : (fun k : ℕ => (Erdos961.f k : ℝ)) =O[atTop]
      fun k : ℕ => (k : ℝ) / Real.log k / Real.log (Real.log k) := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [h1, eventually_ge_atTop (1 : ℕ)] with k hk hk1
    obtain ⟨n, hn, hcount⟩ := hk
    have hkpos : 0 < k := by omega
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (Erdos961.f k))]
    exact (Nat.cast_le.mpr
      (f_le_of_erdos961Prop hkpos (erdos961Prop_of_card hcount))).trans hn
  exact h1O.trans h2

end OMA.R_Erdos961_erdos_961_variants_jutila_ramachandra_shorey_upper_bound.R1
