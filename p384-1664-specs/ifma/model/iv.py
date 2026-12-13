"""Interval (worst-case) model of the vector code of vg_p384_mul_base_ifma with a given mul8 text.
Every 64-bit lane holds an interval of true integer values. Checks: every vpmadd52 operand in [0, 2^52),
no logical right shift of a possibly negative value, no value outside [-2^63, 2^64)."""
import re, json, sys
M64 = 2**64 - 1; M48 = 2**48 - 1
TOP = (-(2**63), M64)
CONSTS = {int(k): v for k, v in json.load(open("/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/consts.json")).items()}
def j(a, b): return (min(a[0], b[0]), max(a[1], b[1]))
def lines(path):
    out = []
    for l in open(path):
        l = l.strip()
        if l and not l.startswith("//") and not l.startswith(".p2align") and l != "ret" and not l.endswith("_ifma:"): out.append(l)
    return out
class St:
    def __init__(s): s.r = [[(0, 0)] * 8 for _ in range(32)]; s.m = {}
    def copy(s): t = St(); t.r = [list(x) for x in s.r]; t.m = dict(s.m); return t
    def join(s, o):
        t = St(); t.r = [[j(a, b) for a, b in zip(x, y)] for x, y in zip(s.r, o.r)]
        t.m = {k: j(s.m.get(k, TOP), o.m.get(k, TOP)) for k in set(s.m) | set(o.m)}; return t
    def __eq__(s, o): return s.r == o.r and s.m == o.m
viol = {}
def flag(kind, where, iv):
    k = (kind, where)
    if k not in viol: viol[k] = iv
    else: viol[k] = j(viol[k], iv)
def reg(a): m = re.match(r"([xyz])mm(\d+)", a); return m.group(1), int(m.group(2))
def addr(a):
    m = re.search(r"\[(\w+)(?:\+(\d+))?\]", a); b, n = m.group(1), int(m.group(2) or 0)
    if b == "r10": return ("rdi", 3296 + n)
    return (b, n)
def chk(iv, where):
    if iv[0] < -(2**63) or iv[1] > M64: flag("overflow", where, iv)
    return iv
class Machine:
    def __init__(s, funcs, pointmodel):
        s.funcs = funcs; s.pm = pointmodel
    def run(s, L, st, where, stop=None):
        labels = {}
        i = 0
        pending = {}   # forward label -> state
        while i < len(L):
            l = L[i]
            m = re.match(r"^(\d+):$", l)
            if m:
                lab = m.group(1)
                if lab in pending: st = st.join(pending.pop(lab))
                # loop head? find matching jne
                end = None
                for k in range(i + 1, len(L)):
                    if L[k] == f"jne {lab}b": end = k; break
                if end is not None and not s.isgpr(L, i + 1, end):
                    body = L[i + 1:end]
                    S = st
                    for it in range(60):
                        out = s.run(body, S.copy(), f"{where}/loop{lab}")
                        S2 = st.join(out)
                        if S2 == S: break
                        S = S2
                    else: flag("nofixpoint", f"{where}/loop{lab}", (0, 0))
                    st = out
                    i = end + 1; continue
                i += 1; continue
            m = re.match(r"^j\w+ (\d+)f$", l)
            if m:
                lab = m.group(1); pending[lab] = st.copy() if lab not in pending else pending[lab].join(st); i += 1; continue
            if stop and l == stop: return st
            s.step(l, st, f"{where}:{i}")
            i += 1
        return st
    def isgpr(s, L, a, b): return not any(x.startswith("v") or x.startswith("call") for x in L[a:b])
    def step(s, l, st, w):
        op = l.split()[0]; rest = l[len(op):].strip(); a = [x.strip() for x in rest.split(",")] if rest else []
        R = st.r
        if op == "call":
            f = re.match(r"call \{(\w+)\}", l).group(1)
            if f.startswith("vg_p384_hcomb_point_ifma"): s.pm(st); return
            if f in s.funcs: s.run(s.funcs[f], st, f); return
            raise Exception("call " + f)
        if not op.startswith("v") and op not in ("kmovw",):
            m = re.match(r"mov QWORD PTR \[(\w+)\+?(\d*)\], (r\w+)", l)
            if m:
                ad = addr(l)
                if ad[0] == 'rdi' and 3296 + 240 <= ad[1] < 3296 + 304: st.m[ad] = TOP
            return
        if op == "vzeroupper":
            for r in range(16): R[r] = R[r][:4] + [(0, 0)] * 4
            return
        def src(x):
            if "PTR" in x:
                b, n = addr(x)
                if "{1to8}" in x: v = st.m.get((b, n), TOP); return [v] * 8
                w = 8 if "ZMMWORD" in x else 4 if "YMMWORD" in x else 2
                return [st.m.get((b, n + 8 * k), TOP) for k in range(w)] + [(0, 0)] * (8 - w)
            k, r = reg(x); v = R[r]
            return v if k == "z" else v[:4] + [(0, 0)] * 4 if k == "y" else v[:2] + [(0, 0)] * 6
        def dst(x, v):
            k, r = reg(x)
            R[r] = v if k == "z" else v[:4] + [(0, 0)] * 4 if k == "y" else v[:2] + [(0, 0)] * 6
        if op in ("vmovdqu64", "vmovdqu32", "vmovdqa64", "vmovdqu"):
            if "PTR" in a[0]:
                b, n = addr(a[0]); k, r = reg(a[1]); w = 8 if k == "z" else 4 if k == "y" else 2
                for q in range(w): st.m[(b, n + 8 * q)] = R[r][q]
            else: dst(a[0], src(a[1]))
            return
        if op == "vbroadcasti64x4":
            b, n = addr(a[1]); v = [st.m.get((b, n + 8 * k), TOP) for k in range(4)]; dst(a[0], v + v); return
        if op == "vpbroadcastq":
            if "PTR" in a[1]: b, n = addr(a[1]); dst(a[0], [st.m.get((b, n), TOP)] * 8)
            else: dst(a[0], [TOP] * 8)
            return
        if op == "vinserti64x4":
            x = src(a[1]); y = src(a[2]); dst(a[0], x[:4] + y[:4]); return
        if op == "vpermq":
            x = src(a[1]); im = int(a[2]); v = [x[h * 4 + ((im >> (2 * jj)) & 3)] for h in range(2) for jj in range(4)]; dst(a[0], v); return
        if op == "vpternlogq" and a[3] == "216":
            d = src(a[0]); x = src(a[1]); mk = src(a[2]); v = []
            for q in range(8):
                if mk[q] == (M64, M64) or mk[q] == (-1, -1): v.append(x[q])
                elif mk[q] == (0, 0): v.append(d[q])
                else: v.append(j(x[q], d[q]))
            dst(a[0], v); return
        if op == "vpxorq":
            if a[1] == a[2]: dst(a[0], [(0, 0)] * 8); return
            dst(a[0], [TOP] * 8); return
        if op in ("vpaddq", "vpsubq"):
            x = src(a[1]); y = src(a[2])
            v = [chk((p[0] + q[0], p[1] + q[1]) if op == "vpaddq" else (p[0] - q[1], p[1] - q[0]), w) for p, q in zip(x, y)]
            dst(a[0], v); return
        if op == "vpandq":
            x = src(a[1]); y = src(a[2]); v = []
            for p, q in zip(x, y):
                if q[0] == q[1] and q[0] >= 0:
                    mask = q[0]
                    if mask == 0: v.append((0, 0))
                    elif p[0] >= 0 and p[1] <= mask and (mask & (mask + 1)) == 0: v.append(p)
                    else: v.append((0, mask))
                else: v.append((0, M64))
            dst(a[0], v); return
        if op == "vpsrlq":
            x = src(a[1]); n = int(a[2]); v = []
            for p in x:
                if p[0] < 0: flag("srl-negative", w, p); v.append((0, M64 >> n))
                else: v.append((p[0] >> n, p[1] >> n))
            dst(a[0], v); return
        if op == "vpsraq":
            x = src(a[1]); n = int(a[2]); dst(a[0], [(p[0] >> n, p[1] >> n) for p in x]); return
        if op == "vpsllq":
            x = src(a[1]); n = int(a[2]); dst(a[0], [chk((p[0] << n, p[1] << n), w) for p in x]); return
        if op == "vpshufb":
            x = src(a[1]); v = []
            for p in x:
                if p[0] >= 0 and p[1] < 2**16: v.append((p[0] << 32, p[1] << 32))
                else: v.append((0, 0xffff << 32))
            dst(a[0], v); return
        if op in ("vpmadd52luq", "vpmadd52huq"):
            d = src(a[0]); x = src(a[1]); y = src(a[2]); v = []
            for dd, p, q in zip(d, x, y):
                for t in (p, q):
                    if t[0] < 0 or t[1] >= 2**52: flag("madd-operand", w, t)
                pc = (max(p[0], 0), min(p[1], 2**52 - 1)); qc = (max(q[0], 0), min(q[1], 2**52 - 1))
                if op.endswith("luq"): add = (0, min(2**52 - 1, pc[1] * qc[1]))
                else: add = ((pc[0] * qc[0]) >> 52, (pc[1] * qc[1]) >> 52)
                v.append(chk((dd[0] + add[0], dd[1] + add[1]), w))
            dst(a[0], v); return
        raise Exception("unhandled: " + l)
