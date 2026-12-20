"""For each k, check the bracket [F_k^850(1), G_k^850(B-1)] from the OMA reduction tree
for exact hits m with pi'(k*(m+n) - p_n) = m-1  (i.e. candidate solutions).

The bracket values are taken from R:\\firehose\\api-cache\\problem-OeisA247824.conjecture_2.json
(steps R2.H2 and R2.H3).  Any hit inside a bracket is a genuine solution m of
(m+n) | p_m + p_n  and hence refutes the alleged value a(1322164) = 2636932401176.
No hit => consistent with the alleged value (conditional on the brackets being right).
"""
import subprocess
from math import isqrt

n = 1322164
pn = 20868473
B = n * (n - 1)

# k -> (lower = F_k^850(1) threshold from R2.H2, upper = G_k^850(B-1) threshold from R2.H3)
brackets = {
    16: (1868322, 1868339),
    17: (5439831, 5440172),
    18: (13035616, 13035617),
    19: (30841311, 30841468),
    20: (74817962, 74817963),
    21: (186410819, 186410820),
    22: (473516362, 473516561),
    23: (1217243845, 1217243869),
    24: (3150831586, 3150831589),
    25: (8190661628, 8190661754),
    26: (21351698632, 21351698676),
    27: (55776385171, 55776385170),
    28: (145951135231, 145951135246),
    29: (382482495192, 382482495585),
    30: (1003670521498, 1003670521551),
}

PI = r"R:\firehose\phase11\agents\fin-a247824\pi.exe"


def pi(x):
    out = subprocess.run([PI, str(x)], capture_output=True, text=True, check=True).stdout
    return int(out.split('=')[1])


def base_primes(limit):
    c = bytearray([1]) * (limit + 1)
    c[0] = c[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if c[i]:
            c[i * i::i] = b'\x00' * len(c[i * i::i])
    return [i for i in range(2, limit + 1) if c[i]]


for k in sorted(brackets):
    lo, hi = brackets[k]
    if lo > hi:
        lo, hi = hi, lo
    t_lo = k * (lo + n) - pn
    t_hi = k * (hi + n) - pn
    pit = pi(t_lo - 1)  # exact pi'(t_lo)
    # sieve [t_lo, t_hi]
    length = t_hi - t_lo + 1
    seg = bytearray([1]) * length
    for p in base_primes(isqrt(t_hi)):
        s = max(p * p, ((t_lo + p - 1) // p) * p)
        for j in range(s, t_hi + 1, p):
            seg[j - t_lo] = 0
    hits = []
    cand = []
    pit = pit  # pi'(t_lo)
    for m in range(lo, hi + 1):
        t = k * (m + n) - pn
        # pi'(t) = pi'(t_lo) + #primes in [t_lo, t)
        extra = sum(seg[0:k * (m - lo)]) if m > lo else 0
        pip = pit + extra
        if pip == m - 1:
            tp = seg[k * (m - lo)] == 1
            cand.append((m, t, tp))
            if tp:
                hits.append((m, t))
    print(f'k={k:2d} bracket=[{lo},{hi}] width={hi-lo+1} prime-t candidates={cand} real_solutions={hits}', flush=True)
