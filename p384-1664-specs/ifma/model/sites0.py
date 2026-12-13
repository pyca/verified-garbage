import sys, math, collections
from iv import *
import iv
D = "/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/"
mb = sys.argv[1]
K = [int(x.split("=")[1]) for x in open(D + "k11.txt").read().split()]
def pm(st):
    st.r[0:8] = [[(0, M48), (-M48, M48), (0, 0), (0, 0)] + [(0, 0)] * 4 for _ in range(8)]
    for r in (17, 27, 28, 29, 30): st.r[r] = [TOP] * 8
st = St()
for k, v in CONSTS.items(): st.m[("rdi", 3296 + k)] = (v, v)
for o, k in zip((304, 312, 320), K): st.m[("rdi", 3296 + o)] = (k, k)
st.m[("rdi", 8112)] = (1, 1)
for q in range(1, 8): st.m[("rdi", 8112 + 8 * q)] = (0, 0)
for base in (4096, 7040):
    for i in range(8): st.m[("rdi", base + 8 * i)] = (0, M48)
sites = collections.OrderedDict()
cur = [None]
orig_step = Machine.step
def step(self, l, s, w):
    if l == "call {vg_p384_mul8_ifma}": cur[0] = w
    return orig_step(self, l, s, w)
Machine.step = step
orig_run = Machine.run
def run(self, L, s, where, stop=None):
    if where == "vg_p384_mul8_ifma":
        key = cur[0]
        a = [[s.r[r][q] for q in range(8)] for r in range(8)]; b = [[s.r[8 + r][q] for q in range(8)] for r in range(8)]
        out = orig_run(self, L, s, where, stop)
        o = [[s.r[r][q] for q in range(8)] for r in range(8)]
        prev = sites.get(key)
        cur_v = (a, b, o)
        if prev: cur_v = tuple([[ [j(x, y) for x, y in zip(r1, r2)] for r1, r2 in zip(m1, m2)] for m1, m2 in zip(prev, cur_v)])
        sites[key] = cur_v
        return out
    return orig_run(self, L, s, where, stop)
Machine.run = run
import os
for row, k in zip((2944, 2976, 3008), K):
    for q in range(4): st.m[("rdi", row + 8 * q)] = (k, k)
mach = Machine({"vg_p384_mul8_ifma": lines(os.environ.get("M8", D + "mul8n.s"))}, pm)
L = lines(mb)
mach.run(L, st, "mb", stop=next(l for l in L if l.startswith("vextracti64x4") or l == "mov eax, 204"))
def f(iv_):
    lo, hi = iv_
    g = lambda x: ("-" if x < 0 else "") + (f"2^{math.log2(abs(x)):.3f}" if abs(x) > 1 else str(abs(x)))
    return f"[{g(lo)}, {g(hi)}]"
print(f"violations: {len(iv.viol)}")
def absline(w):
    import re
    m = re.match(r"mb(?:/loop(\d+))?:(\d+)$", w)
    if not m.group(1): return int(m.group(2))
    return L.index(m.group(1) + ":") + 1 + int(m.group(2))
for key, (a, b, o) in sites.items():
    key = absline(key)
    print(f"\n### mul8 call at line {key} of {mb.split('/')[-2]}/vg_p384_mul_base_ifma.s (0-based, comment-free lines)")
    print("| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |")
    print("|---|---|---|---|")
    for i in range(8):
        J = lambda v: (min(x[0] for x in v), max(x[1] for x in v))
        print(f"| {i} | {f(J(a[i]))} | {f(J(b[i]))} | {f(J(o[i]))} |")
