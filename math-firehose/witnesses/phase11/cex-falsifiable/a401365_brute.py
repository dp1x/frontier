import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
# smallest prime factor sieve
spf = list(range(N + 1))
i = 2
while i * i <= N:
    if spf[i] == i:
        for j in range(i * i, N + 1, i):
            if spf[j] == j:
                spf[j] = i
    i += 1
s = 0
first = None
for k in range(1, N + 1):
    x = k
    om = 0
    while x > 1:
        x //= spf[x]
        om += 1
    chi = 1 if k % 4 == 1 else (-1 if k % 4 == 3 else 0)
    if chi:
        s += (1 if (k - om) % 2 == 0 else -1) * chi
        if first is None and s >= 0:
            first = k
print("N=%d first_fail=%s final_S=%d" % (N, first, s))
