"""Compute the least set S closed under T -> 6*prod(T)+1 / 12*prod(T)+1.

If the closure is finite with a small product, the corresponding OMA step
hypothesis (which claims a product >= 10^(10^10) exists) is FALSE and an
OMA.disproof is possible.
"""
import random

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for _ in range(24):
        a = random.randrange(2, n - 1)
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def closure(mult: int, cap: int = 24):
    S = set()
    rounds = 0
    while True:
        rounds += 1
        elems = sorted(S)
        if len(elems) > cap:
            return S, rounds, "cap"
        added = set()
        # enumerate all subsets (bitmask)
        for mask in range(1 << len(elems)):
            prod = 1
            for i, q in enumerate(elems):
                if mask >> i & 1:
                    prod *= q
            cand = mult * prod + 1
            if cand not in S and cand not in added and is_prime(cand):
                added.add(cand)
        if not added:
            return S, rounds, "closed"
        S |= added

for mult in (6, 12, 18):
    S, rounds, why = closure(mult)
    print(f"mult={mult}: |S|={len(S)} rounds={rounds} ({why}) elems={sorted(S)[:12]}")
    prod = 1
    for q in S:
        prod *= q
    print(f"    product bits={prod.bit_length()} (10^10^10 has { (10**10)*3.32:.3e} bits)")
