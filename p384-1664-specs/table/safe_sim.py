# Brute-force / simulate the safety of every addition of the (16,6,4) comb,
# by the formula of HCombJFacts.hsafe (Proof/Ecdsa/X86_64/Layout.lean).
import random, sys
sys.path.insert(0, '.')
import gen
n = gen.N_; t, s, nc = 6, 4, 16; N = 384
c0 = (2**N - 1 - n) // 2
def eps(B, p): return 1 if (B >> p) & 1 else -1
def hDig(B, c, i): return sum(eps(B, (c*t+j)*s+i) * 2**((c*t+j)*s) for j in range(t))
def hRound(B, i): return sum(hDig(B, c, i) for c in range(nc))
def hHi(B, r): return sum(2**x * hRound(B, r+x) for x in range(s-r))
def hPartT(B, i, j): return sum(hDig(B, j+x, i) for x in range(nc-j))
maxd = sum(2**(j*s) for j in range(t))
# 1. the last addition (i=0, j=1): n | z - d iff n | k - d (first digit); brute force both ranges
digf = lambda B: hDig(B, 0, 0)
bad = [k for k in range(maxd + 1) if (k - digf(k + c0)) % n == 0]
bad += [k for k in range(n - maxd - 1, n) if (k - digf(k + c0)) % n == 0]
print('last-addition failures among k <= maxd or k >= n - maxd - 1:', bad)
# 2. every addition, for random and edge scalars
ks = [0, 1, 2, n-1, n-2, (n-1)//2, (n+1)//2] + list(range(3, 200)) + [n-1-x for x in range(200)]
rnd = random.Random(7); ks += [rnd.randrange(n) for _ in range(300)]
fails = 0
for k in ks:
    B = (k + c0) % 2**N
    assert hHi(B, 0) == 2*B + 1 - 2**N == 2*k - n
    for i in range(s):
        hi = 2 * hHi(B, i+1) if i + 1 < s else 0
        for j in range(1, nc+1):
            if not (j < nc or i + 1 < s): continue
            z = hi + hPartT(B, i, j)
            d = hDig(B, j-1, i)
            if z % n == 0 or (z - d) % n == 0: fails += 1; print('FAIL', k, i, j)
print('scalars simulated:', len(ks), 'failures:', fails)
