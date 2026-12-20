import sys


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    # deterministic for n < 3.3e24
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


n = 1322164
m = 2636932401176
pn = 20868473  # prime(n)
cands = [31 * (m + n) - pn + d for d in (-2, -1, 0, 1, 2)]
for c in cands:
    print(c, "prime" if is_prime(c) else "composite")
print("check congruence for the prime candidate:")
c = 31 * (m + n) - pn
print("c + prime(n) =", c + pn, "= 31*(m+n)?", c + pn == 31 * (m + n))
