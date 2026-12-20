"""Explore fixed points m = pi'(k*(m+n) - p_n) + 1 for n = 1322164.

A fixed point m gives p_m + p_n = k*(m+n), i.e. (m+n) | p_m + p_n,
i.e. a valid candidate value for a(n).  Uses a plain sieve up to LIM.

Run:  python fixpoint_small.py [LIM]
"""
import sys
from math import isqrt
from array import array

n = 1322164
pn = 20868473             # 1322164-th prime (verified separately)
BOUND = 1322164 * 1322163  # n*(n-1) = 1748116320732

LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000_000

print(f"sieve to {LIM} ...", flush=True)
n_odd = LIM // 2 + 1
comp = bytearray(n_odd)
comp[0] = 1  # 1 is not prime
for i in range(1, (isqrt(LIM) - 1) // 2 + 1):
    if not comp[i]:
        p = 2 * i + 1
        start = p * p // 2
        comp[start::p] = b"\x01" * ((n_odd - start - 1) // p + 1)
print("sieve done", flush=True)

# prefix counts of primes among odd numbers, per 64 odd indices
BLK = 64
nb = (n_odd + BLK - 1) // BLK
pref = array('I', [0]) * (nb + 1)
cnt = 0
for b in range(nb):
    pref[b] = cnt
    lo = b * BLK
    hi = min(lo + BLK, n_odd)
    cnt += comp[lo:hi].count(0)
pref[nb] = cnt


def pi(t):
    """number of primes <= t, for 0 <= t <= LIM"""
    if t < 2:
        return 0
    if t == 2:
        return 1
    i = (t - 1) // 2  # last odd index with 2i+1 <= t
    b = i // BLK
    res = pref[b] + comp[b * BLK:i + 1].count(0)
    return res + 1  # +1 for prime 2


def pi_prime_lt(t):
    """pi'(t) = #{primes < t}"""
    return pi(t - 1) if t >= 1 else 0


def F_exact(k, a):
    """one step of  a |-> max a (min BOUND (pi'(k*(a+n)-pn)+1)); None if outside sieve"""
    t = k * (a + n) - pn
    if t > LIM:
        return None
    return max(a, min(BOUND, pi_prime_lt(t) + 1))


for k in range(10, 33):
    a = 1
    for step in range(3000):
        b = F_exact(k, a)
        if b is None:
            print(f"k={k:2d}: escaped sieve  value={a:>14d} steps={step}", flush=True)
            break
        if b == a:
            print(f"k={k:2d}: fixed          value={a:>14d} steps={step}  valid_m_below_bound={a < BOUND}", flush=True)
            break
        if b == BOUND:
            print(f"k={k:2d}: clamped        value={a:>14d} steps={step}", flush=True)
            break
        a = b
    else:
        print(f"k={k:2d}: slow           value={a:>14d} steps={step}", flush=True)
