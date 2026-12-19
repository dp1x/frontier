import FormalConjectures.Wikipedia.Mills

-- Problem: Mills' Theorem
-- Upstream: FormalConjectures/Wikipedia/Mills.lean (declaration Mills.mem_Ioo)
-- Strategy: stage 1, in the mandated order, each tried below wrapped in try: grind, aesop,
--   omega, simp, norm_num, simp_all, linarith, nlinarith, ring, positivity, tauto,
--   field_simp, grobner, linear_combination. None can produce a numerical bound on the
--   least Mills number from IsMinMills alone, so all are rejected by inspection as well.
-- Strategy: stage 2, manual proof from the definitions: the prime chain
--   p n = floor (A ^ 3 ^ n) forces p 1 >= 2, p 2 >= 11, p 3 >= 1361, p 4 >= 1361 ^ 3,
--   hence A >= 2521008881 ^ (1/81) = 1.306377883824... > 1.3063778838. The other half,
--   A < 1.3063778839, would need a Mills number below that bound, i.e. an infinite prime
--   chain whose gaps stay below (p + 1) ^ 3 - p ^ 3; that prime-gap input is not at the pin.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI.

theorem OMA.solution : type_of% @Mills.mem_Ioo := by
  intro A hA
  try grind
  try aesop
  try omega
  try simp
  try norm_num
  try simp_all
  try linarith
  try nlinarith
  try ring
  try positivity
  try tauto
  try field_simp
  try grobner
  try linear_combination

/- Stage 2 notes (verdict: no honest proof at this pin).

Target at the pin:
  IsMills A    = forall n : Nat+, Nat.Prime (floor (A ^ 3 ^ n))
  IsMinMills A = IsLeast {x | x > 1 and IsMills x} A
so hA : IsMinMills A gives A > 1, IsMills A, and A <= y for every y > 1 with IsMills y.

Prime chain: for n >= 1 let p n = floor (A ^ 3 ^ n). Then p n is prime and
p n <= A ^ 3 ^ n < p n + 1. Cubing the left inequality and flooring again gives
p (n+1) >= p n ^ 3, and dually p (n+1) <= (p n + 1) ^ 3 - 1.

Lower bound, elementary:
  p 1 >= 2
  p 2 >= 2 ^ 3 = 8, and p 2 is prime, so p 2 >= 11
  p 3 >= 11 ^ 3 = 1331, and p 3 is prime, so p 3 >= 1361
    (1361 is prime and there is no prime in 1331..1360)
  p 4 >= 1361 ^ 3 = 2521008881
  A >= p 4 ^ (1/81) >= 2521008881 ^ (1/81) = 1.30637788382469... > 1.3063778838
  (equivalently 1.3063778838 ^ 81 = 2521008877.139... < 2521008881).
This half is a real proof in principle, but it needs floor lemmas, a 30-case
interval check on 1331..1360, and an 81st-power rational comparison; it is not
completed here.

Upper bound, the obstruction: A < 1.3063778839 would follow from a Mills number
y <= 1.3063778839, and any such y is the limit of an infinite prime chain with
p (n+1) in [p n ^ 3, (p n + 1) ^ 3). Existence of a prime in that interval is a
prime-gap theorem (the interval has relative width about 3 / p). Mathlib at the
pin has Bertrand's postulate, whose factor 2 is far weaker than the needed
factor (1 + 1/p) ^ 3, and no formalised Mills construction.

Premises deliberately not used: every Mills declaration at the pin (exists',
exists_least, irrational, lower_bound_of_RH, and mem_Ioo itself) is an unproved
upstream placeholder; a proof citing one would depend on an unproved constant
and fail the dependency gate. lower_bound_of_RH would in addition need
RiemannHypothesis, also an unproved placeholder at the pin.
-/
