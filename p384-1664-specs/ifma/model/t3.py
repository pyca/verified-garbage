from sim import *
import sys
C[304], C[312], C[320] = [int(x.split("=")[1]) for x in open("../k11.txt").read().split()]
prog = parse("/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/mul8n.s")
K = [C[304], C[312], C[320]] + [C[312]] * 5
def trial(lo, hi, n=3000, seed=3):
    random.seed(seed); bad = 0
    for t in range(n):
        a = [random.choice([random.randrange(lo, hi), lo, hi - 1]) for i in range(8)]
        b = [random.choice([random.randrange(lo, hi), lo, hi - 1]) for i in range(8)]
        R = [0] * 32
        for i in range(8): R[i] = a[i] & M64; R[8 + i] = b[i] & M64
        run(prog, R)
        if val([s64(R[i]) for i in range(8)]) % P != val(a) * val(b) % P: bad += 1
    return bad
for e in (48, 49, 50, 50.5, 51):
    print(e, trial(-int(2**e), int(2**e)))
