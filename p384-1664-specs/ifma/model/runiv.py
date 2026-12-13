import sys, re
sys.setrecursionlimit(10000)
from iv import *
D = "/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/"
mb, m8 = sys.argv[1], sys.argv[2]
extra = {int(k): int(v, 0) for k, v in (x.split("=") for x in sys.argv[3:])}
def pm(st):
    st.r[0:8] = [[(0, M48), (-M48, M48), (0, 0), (0, 0)] + [(0, 0)] * 4 for _ in range(8)]
    for r in (17, 27, 28, 29, 30): st.r[r] = [TOP] * 8
st = St()
for k, v in CONSTS.items(): st.m[("rdi", 3296 + k)] = (v, v)
for k, v in extra.items(): st.m[("rdi", 3296 + k)] = (v, v)
for base in (4096, 7040):
    for i in range(8): st.m[("rdi", base + 8 * i)] = (0, M48)
mach = Machine({"vg_p384_mul8_ifma": lines(m8)}, pm)
L = lines(mb)
st = mach.run(L, st, "mb", stop=next(l for l in L if l.startswith("vextracti64x4") or l == "mov eax, 204"))
for k, v in sorted(viol.items(), key=lambda kv: kv[0][1])[:30]: print(k, [hex(x) if abs(x) > 1000 else x for x in v])
print(len(viol), "violations")
# report accumulator slot SA ranges at the end
sa = [st.m.get(("rdi", 4160 + 512 + 64 * i + 8 * q)) for i in range(8) for q in range(8)]
print("SA lane bits:", max(max(abs(x[0]), abs(x[1])).bit_length() for x in sa if x))
