"""Per-call-site worst-case intervals of mul4n/sqr4n operands and results over the whole comb (spec/ texts).
usage: python3 sites.py spec > spec/sites.json ; prints a markdown table to stderr"""
import sys, json, math, re
sys.path.insert(0, '/tmp/claude-0/s/046297993360/scratchpad/agent-avx2alt-scratch'); import iv
d = sys.argv[1]
FN = ['vg_p384_mul_base_avx2_noadx', 'vg_p384_hcomb4_step_avx2', 'vg_p384_hcomb4_steptail_avx2', 'vg_p384_hcomb4_dbl2_avx2']
LEAF = {'vg_p384_mul4n_avx2': iv.clean(f'{d}/vg_p384_mul4n_avx2.s'), 'vg_p384_sqr4n_avx2': iv.clean(f'{d}/vg_p384_sqr4n_avx2.s')}
F = dict(LEAF); site = {}
def load(n):
    out = []
    for ln, l in enumerate(open(f'{d}/{n}.s'), 1):
        m = re.search(r'call \{(vg_p384_(?:mul4n|sqr4n)_avx2)\}', l)
        if m:
            k = f'S{len(site)}'; site[k] = (n, ln, m.group(1)); F[k] = LEAF[m.group(1)]
            l = f'call {{{k}}}'
        out.append(l)
    tmp = f'/tmp/claude-0/s/046297993360/scratchpad/agent-avx2alt-scratch/.{n}.tmp'
    open(tmp, 'w').write(''.join(x if x.endswith('\n') else x + '\n' for x in out)); return iv.clean(tmp)
for n in FN[1:]: F[n] = load(n)
mb = load(FN[0])
rec = {}
orig = iv.M.run
def J(a, b): return (min(a[0], b[0]), max(a[1], b[1]))
def run(self, L, st, where):
    if where in site:
        x = [st.y[i] for i in range(8)]
        y = [[st.m.get(992 + 32 * i + 8 * k, iv.TOP) for k in range(4)] for i in range(8)]
    r = orig(self, L, st, where)
    if where in site:
        o = [r.y[i] for i in range(8)]
        cur = rec.get(where)
        new = (x, y, o)
        rec[where] = new if cur is None else tuple([[J(a, b) for a, b in zip(r1, r2)] for r1, r2 in zip(c, nn)] for c, nn in zip(cur, new))
    return r
iv.M.run = run
mm = iv.M(F, iv.point_model); mm.run(mb, iv.St(), 'mb')
print('violations', len(iv.viol), file=sys.stderr)
def lg(v):
    s = lambda t: ('-' if t < 0 else '') + (f'2^{math.log2(abs(t)):.2f}' if abs(t) > 1 else str(abs(t)))
    return f'[{s(v[0])}, {s(v[1])}]'
def U(lanes): return (min(a for a, _ in lanes), max(b for _, b in lanes))
J_ = {}
for k, (n, ln, f) in sorted(site.items(), key=lambda t: (FN.index(t[1][0]), t[1][1])):
    if k not in rec: continue
    x, y, o = rec[k]
    J_[f'{n}.s:{ln}'] = {'callee': f, 'x': x, 'y': y, 'out': o}
    print(f'\n#### {n}.s line {ln}: {f}', file=sys.stderr)
    print('| limb | x (ymm_i, all lanes) | y (YS+32i, all lanes) | result (ymm_i) |\n|---|---|---|---|', file=sys.stderr)
    for i in range(8):
        print(f'| {i} | {lg(U(x[i]))} | {lg(U(y[i])) if f.endswith("mul4n_avx2") else "(unused)"} | {lg(U(o[i]))} |', file=sys.stderr)
print(json.dumps(J_, indent=0))
