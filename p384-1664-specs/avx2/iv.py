"""Worst-case interval model of the AVX2 comb's vector code (mul_base, step, dbl2, mul4 texts).
Each 64-bit lane is an interval of true integers. Checks: vpmuludq operands in [0,2^32); no logical right
shift of a possibly negative value; adds/subs stay in [-2^63, 2^64)."""
import re, sys
M64 = 2**64
TOP = (-(2**63), M64 - 1)
KC = 3296
def J(a, b): return (min(a[0], b[0]), max(a[1], b[1]))
def num(s): return int(s, 16) if s.startswith('0x') else int(s)
def clean(path):
    out = []
    for l in open(path):
        l = l.strip()
        if not l or l.startswith('//') or l.startswith('.p2align') or l.endswith(':') and not re.match(r'^\d+:$', l): continue
        if l in ('ret', 'naked_asm!(', ')', '}') or l.startswith('vg_p384') or l.startswith('r#'): continue
        out.append(re.sub(r'\s+', ' ', l.replace(', ', ',')))
    return out
viol = {}
def flag(kind, where, iv):
    k = (kind, where); viol[k] = J(viol[k], iv) if k in viol else iv
class St:
    def __init__(s): s.y = [[TOP] * 4 for _ in range(16)]; s.m = {}; s.g = {}
    def copy(s): t = St(); t.y = [list(x) for x in s.y]; t.m = dict(s.m); t.g = dict(s.g); return t
    def join(s, o):
        t = St(); t.y = [[J(a, b) for a, b in zip(x, z)] for x, z in zip(s.y, o.y)]
        t.m = {k: J(s.m.get(k, TOP), o.m.get(k, TOP)) for k in set(s.m) | set(o.m)}
        t.g = {k: v for k, v in s.g.items() if o.g.get(k) == v}; return t
    def eq(s, o): return s.y == o.y and s.m == o.m
def yreg(a):
    m = re.fullmatch(r'[xy]mm(\d+)', a); return int(m.group(1)) if m else None
def mem(a):
    m = re.search(r'\[(r\w+)(?:\+(0x[0-9a-f]+|\d+))?\]', a)
    if not m: return None
    b, o = m.group(1), num(m.group(2)) if m.group(2) else 0
    if b == 'rdi': return o
    if b == 'r10': return KC + o
    return ('other', b, o)
G64 = {'eax': 'rax', 'ecx': 'rcx', 'edx': 'rdx', 'ebx': 'rbx', 'r8d': 'r8', 'r9d': 'r9', 'r12d': 'r12', 'r13d': 'r13'}
def gname(r): return G64.get(r, r)
class M:
    def __init__(s, funcs, point): s.f = funcs; s.point = point; s.stop = False
    def ld(s, st, a, where):
        if isinstance(a, tuple): return [TOP] * 4
        return [st.m.get(a + 8 * k, TOP) for k in range(4)]
    def src(s, st, a, where):
        r = yreg(a)
        if r is not None: return st.y[r]
        return s.ld(st, mem(a), where)
    def add(s, x, y, where, sub=False):
        out = []
        for a, b in zip(x, y):
            v = (a[0] - b[1], a[1] - b[0]) if sub else (a[0] + b[0], a[1] + b[1])
            if v[0] < -(2**63) or v[1] > M64 - 1: flag('overflow', where, v); v = TOP
            out.append(v)
        return out
    def run(s, L, st, where):
        i = 0
        while i < len(L):
            if s.stop: return st
            l = L[i]; w = f'{where}:{i}:{l}'
            m = re.match(r'^(\d+):$', l)
            if m:
                lab = m.group(1)
                end = next((k for k in range(i + 1, len(L)) if L[k] == f'jne {lab}b'), None)
                if end is not None:
                    body = L[i + 1:end]
                    if all(not (x.startswith('v') or x.startswith('call')) for x in body):
                        i = end + 1; continue
                    S = st
                    for it in range(80):
                        out = s.run(body, S.copy(), f'{where}/L{lab}')
                        S2 = st.join(out)
                        if S2.eq(S): break
                        S = S2
                    else: flag('nofixpoint', where + lab, (0, 0))
                    st = s.run(body, S.copy(), f'{where}/L{lab}')
                    i = end + 1; continue
                i += 1; continue
            m = re.match(r'^je (\d+)f$', l)
            if m:
                lab = m.group(1); end = L.index(f'{lab}:', i)
                taken = st.copy(); st = s.run(L[i + 1:end], st, where).join(taken); i = end + 1; continue
            op, _, rest = l.partition(' ')
            a = rest.split(',') if rest else []
            if op == 'call':
                n = re.search(r'\{(\w+)\}', rest).group(1)
                if n == 'vg_p384_hcomb_point_avx2': st = s.point(st)
                elif n in s.f: st = s.run(s.f[n], st, n)
                else: flag('unknowncall', n, (0, 0))
            elif op == 'vzeroupper': s.stop = True; return st
            elif op in ('vmovdqu', 'vmovdqa'):
                if yreg(a[0]) is not None: st.y[yreg(a[0])] = list(s.src(st, a[1], w))
                else:
                    ad = mem(a[0])
                    if not isinstance(ad, tuple):
                        for k in range(4): st.m[ad + 8 * k] = st.y[yreg(a[1])][k]
            elif op == 'vpbroadcastq':
                if yreg(a[1]) is not None: v = st.y[yreg(a[1])][0]
                else: v = s.ld(st, mem(a[1]), w)[0]
                st.y[yreg(a[0])] = [v] * 4
            elif op in ('vpaddq', 'vpsubq'):
                st.y[yreg(a[0])] = s.add(s.src(st, a[1], w), s.src(st, a[2], w), w, op == 'vpsubq')
            elif op == 'vpand':
                x, y = s.src(st, a[1], w), s.src(st, a[2], w); out = []
                for p, q in zip(x, y):
                    if q[0] == q[1] and q[0] >= 0 and (q[0] + 1) & q[0] == 0: mask, v = q[0], p
                    elif p[0] == p[1] and p[0] >= 0 and (p[0] + 1) & p[0] == 0: mask, v = p[0], q
                    else: out.append((0, M64 - 1)); continue
                    out.append(v if 0 <= v[0] and v[1] <= mask else (0, mask))
                st.y[yreg(a[0])] = out
            elif op == 'vpxor':
                if a[1] == a[2]: st.y[yreg(a[0])] = [(0, 0)] * 4
                else: st.y[yreg(a[0])] = [TOP] * 4
            elif op == 'vpsrlq':
                n = num(a[2]); out = []
                for v in st.y[yreg(a[1])]:
                    if v[0] < 0: flag('shr-neg', w, v); out.append((0, (M64 - 1) >> n))
                    else: out.append((v[0] >> n, v[1] >> n))
                st.y[yreg(a[0])] = out
            elif op == 'vpsllq':
                n = num(a[2]); out = []
                for v in st.y[yreg(a[1])]:
                    if 0 <= v[0] and v[1] < 2 ** (64 - n): out.append((v[0] << n, v[1] << n))
                    elif v[0] >= 0: out.append((0, M64 - 1))
                    else: out.append(TOP)
                st.y[yreg(a[0])] = out
            elif op == 'vpermq':
                x = s.src(st, a[1], w); im = num(a[2])
                st.y[yreg(a[0])] = [x[(im >> (2 * k)) & 3] for k in range(4)]
            elif op == 'vbroadcasti128':
                v = s.ld(st, mem(a[1]), w)[:2]; st.y[yreg(a[0])] = list(v) + list(v)
            elif op == 'vperm2i128':
                x, y = s.src(st, a[1], w), s.src(st, a[2], w); im = num(a[3])
                halves = [x[0:2], x[2:4], y[0:2], y[2:4]]
                st.y[yreg(a[0])] = list(halves[im & 3]) + list(halves[(im >> 4) & 3])
            elif op == 'vpshufd' and num(a[2]) == 0x4e:
                x = s.src(st, a[1], w); st.y[yreg(a[0])] = [x[1], x[0], x[3], x[2]]
            elif op == 'vpblendd':
                x, y = s.src(st, a[1], w), s.src(st, a[2], w); im = num(a[3]); out = []
                for k in range(4):
                    b = (im >> (2 * k)) & 3
                    out.append(y[k] if b == 3 else x[k] if b == 0 else TOP)
                    if b in (1, 2): flag('halfblend', w, (0, 0))
                st.y[yreg(a[0])] = out
            elif op == 'vpmuludq':
                x, y = s.src(st, a[1], w), s.src(st, a[2], w); out = []
                for p, q in zip(x, y):
                    if p[0] < 0 or p[1] >= 2**32: flag('mul-operand', w, p)
                    if q[0] < 0 or q[1] >= 2**32: flag('mul-operand', w, q)
                    p = (max(p[0], 0), min(p[1], 2**32 - 1)); q = (max(q[0], 0), min(q[1], 2**32 - 1))
                    out.append((p[0] * q[0], p[1] * q[1]))
                st.y[yreg(a[0])] = out
            elif op in ('mov', 'movabs'):
                d = a[0]
                if '[' in d:
                    ad = mem(d)
                    if not isinstance(ad, tuple) and ad is not None:
                        v = st.g.get(gname(a[1]))
                        st.m[ad] = (v, v) if v is not None else TOP
                else:
                    try: st.g[gname(d)] = num(a[1]) % M64
                    except ValueError: st.g.pop(gname(d), None)
            elif op == 'xor' and len(a) == 2 and a[0] == a[1]: st.g[gname(a[0])] = 0
            elif op.startswith('v'): flag('unmodelled', op, (0, 0))
            else:
                if a: st.g.pop(gname(a[0]), None)
            i += 1
        return st
def point_model(st):
    E = 2**48 - 1
    for i in range(8):
        for k in range(4): st.m[2240 + 32 * i + 8 * k] = (-E, E) if k < 2 else (0, 0)
    for r in range(16): st.y[r] = [TOP] * 4
    return st
if __name__ == '__main__':
    d = sys.argv[1]; mul4 = sys.argv[2]
    F = {n: clean(f'{d}/{n}.s') for n in ('vg_p384_hcomb4_step_avx2', 'vg_p384_hcomb4_dbl2_avx2')}
    F['vg_p384_mul4_avx2'] = clean(mul4)
    mb = clean(f'{d}/vg_p384_mul_base_avx2_noadx.s')
    mm = M(F, point_model); st = mm.run(mb, St(), 'mb')
    for (k, wh), iv in sorted(viol.items(), key=lambda x: str(x)):
        print(k, wh[:110], [hex(iv[0]) if iv[0] >= 0 else '-' + hex(-iv[0]), hex(iv[1])])
    print('violations:', len(viol))
