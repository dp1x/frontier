import sys

# exact large Schroeder numbers A006318 via (k+1)S(k) = (6k-3)S(k-1) - (k-2)S(k-2)
K = 10000
s = [0] * (K + 1)
s[0] = 1
s[1] = 2
for k in range(2, K + 1):
    s[k] = ((6 * k - 3) * s[k - 1] - (k - 2) * s[k - 2]) // (k + 1)
p = 378309887
print("S(%d) has bit length %d" % (K, s[K].bit_length()))
print("S(%d) mod %d = %d" % (K, p, s[K] % p))
