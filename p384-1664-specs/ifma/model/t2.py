from sim import *
C[304], C[312], C[320] = [int(x.split("=")[1]) for x in open("../k11.txt").read().split()]
prog = parse("/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/mul8n.s")
K = [C[304], C[312], C[320]] + [C[312]] * 5
random.seed(2); mx = -1; mn = 1
for t in range(5000):
    a = [random.choice([random.randrange(-K[i], 2**52 - K[i]), -K[i], 2**52 - K[i] - 1]) for i in range(8)]
    b = [random.choice([random.randrange(-K[i], 2**52 - K[i]), -K[i], 2**52 - K[i] - 1]) for i in range(8)]
    R = [0] * 32
    for i in range(8): R[i] = a[i] & M64; R[8 + i] = b[i] & M64
    run(prog, R)
    out = [s64(R[i]) for i in range(8)]
    assert val(out) % P == val(a) * val(b) % P, t
    mx = max(mx, *out); mn = min(mn, *out)
print("mul8n exact ok on full input range; outputs in", mn, mx, hex(mx))
