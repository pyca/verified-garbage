from sim import *
prog = parse("/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/mul8.s")
# check the vpshufb constant comes from r10+208 each time
random.seed(1); mx = 0; mn = 0
for t in range(3000):
    a = [random.randrange(-2**60, 2**60) for _ in range(8)]; b = [random.randrange(-2**60, 2**60) for _ in range(8)]
    R = [0] * 32
    for i in range(8): R[i] = a[i] & M64; R[8 + i] = b[i] & M64
    run(prog, R)
    out = [R[i] for i in range(8)]
    assert val(out) % P == val(a) * val(b) % P, t
    for x in out: mx = max(mx, s64(x)); mn = min(mn, s64(x))
print("ok; output limb range seen", mn, mx, (mx).bit_length())
