"""Prototype generator (bench only): v6 + aligned chains in the comb step, one sqr4n per step.
Writes text asm (.s, for the interval tool) and .rs (naked_asm text) for:
  vg_p384_sqr4n_avx2 (sqr4 with mul4n's lazy input split and output carry pass),
  vg_p384_hcomb4_step_avx2 (new aligned step),
  vg_p384_mul_base_avx2_noadx (v6's, with the phase starts and tails changed).
usage: gen.py <outdir> [variant]"""
import sys, re, os
S = os.path.dirname(os.path.abspath(__file__))
MAIN = '/home/user/verified-garbage/crates/verified-garbage-asm-x86_64/assembly/internal'
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
VAR = sys.argv[2] if len(sys.argv) > 2 else 'a'
NOTCB = VAR.endswith('n'); VAR = VAR.rstrip('n') or 'a'
def notcb(L):
    """Rewrite the memory-source forms the x86-64 model lacks (vpermq/vpblendd/vperm2i128 with m256)."""
    out = []
    for l in L:
        mm = re.fullmatch(r'vpermq (ymm\d+), (YMMWORD PTR \[[^]]+\]), (\w+)', l)
        if mm: out += [f'vmovdqu ymm15, {mm.group(2)}', f'vpermq {mm.group(1)}, ymm15, {mm.group(3)}']; continue
        mm = re.fullmatch(r'vpblendd (ymm\d+), (ymm\d+), (YMMWORD PTR \[[^]]+\]), (\w+)', l)
        if mm: out += [f'vmovdqu ymm15, {mm.group(3)}', f'vpblendd {mm.group(1)}, {mm.group(2)}, ymm15, {mm.group(4)}']; continue
        mm = re.fullmatch(r'vperm2i128 (ymm\d+), (ymm\d+), YMMWORD PTR (\[[^]]+\]), 0x20', l)
        if mm:
            assert mm.group(2) != 'ymm15'
            out += [f'vbroadcasti128 ymm15, XMMWORD PTR {mm.group(3)}', f'vpblendd {mm.group(1)}, {mm.group(2)}, ymm15, 0xf0']; continue
        assert not re.search(r'^(vpermq|vpblendd|vperm2i128) .*PTR', l), l
        out.append(l)
    return out

NB = lambda i: f'YMMWORD PTR [r10+{256 if i == 0 else 320 if i == 2 else 288}]'

def car():
    c = [f'vpaddq ymm{i}, ymm{i}, {NB(i)}' for i in range(8)]
    c += ['vpsrlq ymm8, ymm7, 48', 'vpsllq ymm9, ymm8, 32', 'vpaddq ymm0, ymm0, ymm8', 'vpsubq ymm0, ymm0, ymm9',
          'vpaddq ymm2, ymm2, ymm8', 'vpaddq ymm2, ymm2, ymm9', 'vmovdqu ymm15, YMMWORD PTR [r10]']
    for j in range(7):
        k = 7 - j
        c += [f'vpand ymm{k}, ymm{k}, ymm15', f'vpsrlq ymm10, ymm{k-1}, 48', f'vpaddq ymm{k}, ymm{k}, ymm10']
    c += ['vpand ymm0, ymm0, ymm15']
    return c

def sqr4n():
    L = [l.strip() for l in open(f'{MAIN}/vg_p384_sqr4_avx2.s') if l.startswith('\t')]
    L = [l for l in L if l != 'ret' and not l.startswith('.p2align')]
    first = next(i for i, l in enumerate(L) if l.startswith('vpmuludq'))
    split, body = L[:first], L[first:]
    assert split[0] == 'vmovdqu ymm15, YMMWORD PTR [r10+32]'
    s = [split[0]] + [f'vpaddq ymm{i}, ymm{i}, {NB(i)}' for i in range(8)]
    rest = split[9:]
    # drop the limb-7 fold (6 lines)
    assert rest[0] == 'vpsrlq ymm8, ymm7, 48' and rest[5] == 'vpaddq ymm2, ymm2, ymm9', rest[:6]
    rest = rest[6:]
    # per-limb blocks start at 'vpsrlq ymm12, ymmK, 24'
    blocks = []
    for l in rest:
        if re.match(r'vpsrlq ymm12, ymm\d+, 24$', l): blocks.append([])
        blocks[-1].append(l)
    for b in blocks:
        xk = re.match(r'vpsrlq ymm12, (ymm\d+), 24', b[0]).group(1)
        assert b[1] == f'vpand ymm13, {xk}, ymm15', b
        H = re.match(r'vpand (ymm\d+), ymm12, ymm15', b[2]).group(1)
        if b[3].startswith('vpsrlq ymm14'):
            Lr = re.match(r'vpaddq (ymm\d+), ymm13, ymm14', b[4]).group(1); tail = b[5:]
        else:
            assert b[3] == 'vmovdqa ymm0, ymm13', b; Lr = 'ymm0'; tail = b[4:]
        assert H != xk and (Lr != xk or Lr == 'ymm0')
        s += [f'vpsrlq {H}, {xk}, 24', f'vpand {Lr}, {xk}, ymm15'] + tail
    return s + body + car()

# ---- the step ----
SE, SA, SB, ST, U0, U1, U3, YS = 0x8c0, 0x9c0, 0xac0, 0xbc0, 0x1000, 0x1100, 0x1300, 0x3e0
def m(base, i, k=0, w='YMMWORD'): return f'{w} PTR [rdi+{hex(base + 32 * i + 8 * k)}]'
def q(base, i, k): return m(base, i, k, 'QWORD')
def pm(i0, i1, i2, i3): return hex(i0 + 4 * i1 + 16 * i2 + 64 * i3)
LN = [0x03, 0x0c, 0x30, 0xc0]
def ln(*ks): return hex(sum(LN[k] for k in ks))

def per(f): return [l for i in range(8) for l in f(i, f'ymm{i}')]
def g0(i, x):
    return [f'vmovdqu ymm8, {m(SE,i)}', f'vperm2i128 ymm9, ymm8, {m(U3,i)}, 0x20', f'vmovdqu {m(YS,i)}, ymm9',
            f'vmovdqu ymm10, {m(SA,i)}', f'vperm2i128 {x}, ymm10, {m(SB,i)}, 0x20']
def g1(i, x):
    if NOTCB:
        return [f'vbroadcasti128 ymm8, XMMWORD PTR [rdi+{hex(SA + 32 * i + 16)}]', f'vmovdqu ymm15, {m(SB,i)}', 'vpblendd ymm8, ymm8, ymm15, 0xf0',
                'vpshufd ymm8, ymm8, 0x4e', f'vpsubq {x}, {x}, ymm8', f'vmovdqu {m(ST,i)}, {x}']
    return [f'vmovdqu ymm8, {m(SA,i)}', f'vperm2i128 ymm8, ymm8, {m(SB,i)}, 0x31', 'vpshufd ymm8, ymm8, 0x4e',
            f'vpsubq {x}, {x}, ymm8', f'vmovdqu {m(ST,i)}, {x}']
def g2(i, x):
    return [f'vmovdqu {m(U0,i)}, {x}', f'vpermq ymm8, {x}, {pm(0,0,0,2)}', f'vmovdqu {m(YS,i)}, ymm8',
            f'vpermq ymm9, {m(SA,i)}, {pm(0,3,0,0)}', f'vpermq ymm10, {m(ST,i)}, {pm(0,0,0,2)}', f'vpblendd {x}, ymm10, ymm9, {ln(1,2)}']
def g3(i, x):
    return [f'vmovdqu {m(U1,i)}, {x}',
            f'vpermq ymm8, {x}, 0x55', f'vpermq ymm9, {x}, 0x0', f'vpbroadcastq ymm10, {q(U0,i,1)}',
            'vpsubq ymm10, ymm10, ymm9', 'vpsubq ymm10, ymm10, ymm8', 'vpsubq ymm10, ymm10, ymm8', 'vpsubq ymm11, ymm8, ymm10',
            f'vpbroadcastq ymm12, {q(U0,i,2)}', f'vpblendd ymm12, ymm12, ymm9, {ln(2,3)}', f'vmovdqu {m(YS,i)}, ymm12',
            f'vpermq ymm13, {m(SB,i)}, {pm(3,0,0,0)}', f'vpermq ymm14, {m(SA,i)}, {pm(0,0,1,2)}',
            f'vpermq ymm9, {x}, 0xaa', f'vpblendd ymm9, ymm9, ymm11, {ln(1)}', f'vpblendd ymm9, ymm9, ymm10, {ln(3)}', f'vmovdqu {m(SA,i)}, ymm9',
            f'vpblendd {x}, ymm13, ymm14, {ln(2,3)}']
def g4(i, x):
    return [f'vpbroadcastq ymm10, {q(U0,i,3)}', f'vpbroadcastq ymm9, {q(U1,i,3)}', f'vpermq ymm8, {x}, 0x0',
            'vpsubq ymm10, ymm10, ymm9', 'vpsubq ymm10, ymm10, ymm8', 'vpsubq ymm10, ymm10, ymm8', 'vpsubq ymm11, ymm8, ymm10',
            f'vpermq ymm12, {m(ST,i)}, {pm(1,0,0,3)}', f'vpblendd ymm12, ymm12, {m(SB,i)}, {ln(1,2)}',
            f'vpbroadcastq ymm13, {q(SA,i,1)}', f'vpblendd ymm13, ymm9, ymm13, {ln(0)}', f'vpblendd ymm13, ymm13, ymm11, {ln(3)}', f'vmovdqu {m(YS,i)}, ymm13',
            f'vpermq ymm14, {x}, 0x55', f'vpblendd ymm14, ymm14, ymm10, {ln(3)}', f'vmovdqu {m(SB,i)}, ymm14',
            f'vpermq ymm8, {x}, {pm(0,2,3,0)}', f'vpblendd ymm8, ymm8, {m(SA,i)}, {ln(0,3)}', f'vmovdqu {m(SA,i)}, ymm8',
            f'vmovdqa {x}, ymm12']
def g5(i, x):
    return [f'vmovdqu ymm8, {m(SA,i)}', f'vpermq ymm9, {x}, 0x0', 'vpsubq ymm9, ymm9, ymm8', f'vpblendd ymm8, ymm8, ymm9, {ln(2)}',
            f'vmovdqu {m(SA,i)}, ymm8',
            f'vpermq ymm10, {x}, 0xff', f'vpsubq ymm10, ymm10, {x}', f'vpblendd ymm10, {x}, ymm10, {ln(2)}',
            f'vpblendd ymm10, ymm10, {m(SB,i)}, {ln(0,3)}', f'vmovdqu {m(SB,i)}, ymm10']
def copyB(i, x): return [f'vmovdqu ymm8, {m(SE,i)}', f'vmovdqu {m(U3,i)}, ymm8']
CALL = lambda n: f'call {{vg_p384_{n}_avx2}}'
def step():
    s = ['sub rbx, 0x10', CALL('hcomb_point'), 'add rbx, 0x10'] + per(copyB) + [CALL('hcomb_point')]
    s += per(g0) + [CALL('mul4n')] + ([CALL('hcomb4_steptail'), 'ret'] if VAR == 'b' else []) + per(g1) + [CALL('sqr4n')] + per(g2) + [CALL('mul4n')] + per(g3) + [CALL('mul4n')]
    s += per(g4) + [CALL('mul4n')] + per(g5) + ['sub rbx, 0x1']
    return s
def acc1(base):  # slot base = [1, 1, y, x] from SE = [x, y, ., .]
    return lambda i, x: [f'vpermq ymm8, {m(SE,i)}, {pm(0,0,1,0)}', f'vpbroadcastq ymm9, QWORD PTR [rdi+{hex(0x1e00+8*i)}]',
                         f'vpblendd ymm8, ymm8, ymm9, {ln(0,1)}', f'vmovdqu {m(base,i)}, ymm8']

# ---- mul_base ----
def norm(l): return re.sub(r'\s+', ' ', l.strip().replace(', ', ','))
def mul_base():
    src = [l.rstrip('\n') for l in open(f'{S}/v6/vg_p384_mul_base_avx2_noadx.s')]
    body = src[src.index('naked_asm!(') + 1: next(i for i, l in enumerate(src) if l.startswith('.p2align'))]
    body = [l.strip() for l in body if l.strip()]
    N = [norm(l) for l in body]
    # phase 1: from 'add rbx,0x2f' to the riOne ('mov eax,0x1' followed by mov [rdi+0x1780])
    a = N.index('add rbx,0x2f')
    b = next(k for k in range(a, len(N)) if N[k] == 'mov eax,0x1' and N[k + 1] == 'mov QWORD PTR [rdi+0x1780],rax')
    ph1 = ['add rbx, 0x2f', CALL('hcomb_point')] + per(acc1(SB)) + ['add rbx, 0x10', CALL('hcomb_point')] + per(acc1(SA))
    if VAR == 'b':
        first = lambda i, x: [f'vmovdqu ymm8, {m(SE,i)}', f'vperm2i128 {x}, ymm8, {m(U3,i)}, 0x20']
        ph1 += ['sub rbx, 0x1', 'sub rbx, 0x10', CALL('hcomb_point'), 'add rbx, 0x10'] + per(copyB) + [CALL('hcomb_point')] + per(first) + [CALL('hcomb4_steptail')]
    else: ph1 += ['sub rbx, 0x1']
    ph1 += ['21:', CALL('hcomb4_step'), 'cmp rbx, 0x2f', 'jne 21b']
    body = body[:a] + ph1 + body[b:]
    N = [norm(l) for l in body]
    c = N.index('mov ebx,0x3f')
    j = N.index('jne 22b')
    # l0f: vpxor + 8 x 5 lines, then dbl3 starts with vpxor
    assert N[j + 1] == 'vpxor ymm15,ymm15,ymm15' and N[j + 42] == 'vpxor ymm15,ymm15,ymm15', (N[j + 1], N[j + 42])
    body = body[:c] + ['mov ebx, 0x3f', '22:', CALL('hcomb4_step'), 'cmp rbx, 0x2f', 'jne 22b'] + body[j + 42:]
    return body

HDR = {}
def rs(name, lines, syms, like):
    orig = open(f'{S}/wt6/crates/verified-garbage-asm-x86_64/src/internal/{like}.rs').read()
    head = orig[:orig.index('    core::arch::naked_asm!(')]
    head = head.replace(like, name)
    txt = '\n'.join(lines)
    sy = ''.join(f'        vg_p384_{n} = sym crate::ec_p384::vg_p384_{n}::vg_p384_{n},\n' if not n.startswith('VG_') else n for n in syms)
    return head + '    core::arch::naked_asm!(\n        r#"' + txt + '\n.p2align 6"#,\n' + sy + '    )\n}\n'

def symsof(lines):
    return sorted(set(re.findall(r'\{(vg_p384_\w+)\}', '\n'.join(lines))))

if VAR == 'b':
    full = step()
    k = full.index('ret')
    funcs0 = {'vg_p384_hcomb4_step_avx2': (full[:k + 1], 'vg_p384_hcomb4_step_avx2'),
              'vg_p384_hcomb4_steptail_avx2': (full[k + 1:] + ['ret'], 'vg_p384_hcomb4_step_avx2')}
else: funcs0 = {}
funcs = {'vg_p384_sqr4n_avx2': (sqr4n() + ['ret'], 'vg_p384_mul4n_avx2'),
         'vg_p384_hcomb4_step_avx2': (step() + ['ret'], 'vg_p384_hcomb4_step_avx2'),
         'vg_p384_mul_base_avx2_noadx': (mul_base(), 'vg_p384_mul_base_avx2_noadx')}
funcs.update(funcs0)
if NOTCB:
    funcs = {k: (notcb(L) if k != 'vg_p384_sqr4n_avx2' else L, like) for k, (L, like) in funcs.items()}
for name, (L, like) in funcs.items():
    open(f'{out}/{name}.s', 'w').write('\n'.join(L) + '\n')
    syms = [s[len('vg_p384_'):] for s in symsof(L)]
    r = rs(name, L, syms, like)
    if name == 'vg_p384_mul_base_avx2_noadx':
        # keep the original sym list (includes the table symbol etc.)
        orig = open(f'{S}/wt6/crates/verified-garbage-asm-x86_64/src/internal/{like}.rs').read()
        tail = orig[orig.index('.p2align 6"#,') + len('.p2align 6"#,'):]
        for n in syms:
            if f'vg_p384_{n} = sym' not in tail:
                tail = f'\n        vg_p384_{n} = sym crate::ec_p384::vg_p384_{n}::vg_p384_{n},' + tail
        r = r[:r.index('.p2align 6"#,') + len('.p2align 6"#,')] + tail
    open(f'{out}/{name}.rs', 'w').write(r)
    nins = sum(1 for l in L if l and not l.endswith(':') and l != 'ret')
    print(name, nins, 'instructions')
