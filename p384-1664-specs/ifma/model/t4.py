import sys
from iv import *
import iv
K = [int(x.split("=")[1]) for x in open("../k11.txt").read().split()]
Kl = [K[0], K[1], K[2]] + [K[1]] * 5
def test(lo_f, hi_f):
    iv.viol.clear()
    st = St()
    for k, v in CONSTS.items(): st.m[("rdi", 3296 + k)] = (v, v)
    for o, k in zip((304, 312, 320), K): st.m[("rdi", 3296 + o)] = (k, k)
    for r in range(16): st.r[r] = [(lo_f(r % 8), hi_f(r % 8))] * 8
    m = Machine({}, None); m.run(lines("../mul8n.s"), st, "m8n")
    return len(iv.viol), sorted(set(k[0] for k in iv.viol)), max(max(abs(x[0]), abs(x[1])) for x in st.r[0] + st.r[1] + st.r[7]).bit_length()
print("full [-K, 2^52-K):", test(lambda i: -Kl[i], lambda i: 2**52 - Kl[i] - 1))
for e in (50, 50.5, 50.9):
    print(f"+-2^{e}:", test(lambda i: -int(2**e), lambda i: int(2**e)))
