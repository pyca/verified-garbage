# gen.py: the P-384 inversion of inv52.c (bench prototype), hand-scheduled, as Intel-syntax assembly on stdout.
# ABI as vg_inv6: rdi = ws; m at 880, x at 928, start at 1504, -1/m mod 2^64 at 4048, result at 1456;
# rdi kept, rbx rbp r12-r15 kept, zmm6..26 and k1..k3 kept.
import sys
def d32(r): return r + 'd' if r[1:].isdigit() else 'e' + r[1:]
import os
PASSES = int(os.environ.get('PASSES', 18))
DUMP = os.environ.get('DUMP')
DOIT = os.environ.get('DOIT')
out = []
def e(*ls):
    for l in ls: out.append(l)
# frame
OLDSP, GSAVE, KSAVE = 0, 8, 56
MASK, BIASC, MINV, CNT, CSAVE = 80, 88, 96, 104, 112
G0, FH, GH, FI, GAM64, GAM128, G0B, FIB, U1, Q1, V1, R1, AOLD, BOLD = range(120, 232, 8)
NEG = 232; MV = 448; ND, NC, X0, X1, X2 = 512, 544, 576, 608, 640; STG = 704; ZSAVE = 1024; FRAME = 2432
def f(o): return f"QWORD PTR [rsp+{o}]"
def bc(o): return f"QWORD PTR [rsp+{o}]{{1to4}}"
W = lambda off: f"QWORD PTR [rdi+{off}]"
X = [0, 2, 3, 4, 5, 6, 7, 8]; NX = list(range(9, 17))
DIAG, ACR, UNB, TT, CAR, SUM, O, ON, ZERO = 17, 18, 19, 20, 21, 22, 23, 24, 25
y = lambda i: f"ymm{i}"
SAVEDZ = list(range(6, 26))
# ---------------------------------------------------------------- prologue
e("mov rax, rsp", "and rsp, -64", f"sub rsp, {FRAME}", f"mov {f(OLDSP)}, rax")
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {f(GSAVE + 8 * k)}, {r}")
for k in range(3): e(f"kmovq {f(KSAVE + 8 * k)}, k{k + 1}")
for j, r in enumerate(SAVEDZ): e(f"vmovdqu64 ZMMWORD PTR [rsp+{ZSAVE + 64 * j}], zmm{r}")
e("mov r15, 0xfffffffffffff", f"mov {f(MASK)}, r15", "mov rax, 0x8000000000000", f"mov {f(BIASC)}, rax",
  f"mov rax, {W(4048)}", "and rax, r15", f"mov {f(MINV)}, rax", f"mov QWORD PTR [rsp+{CNT}], {PASSES}",
  "mov eax, 12", "kmovb k3, eax", f"vpxorq {y(ZERO)}, {y(ZERO)}, {y(ZERO)}")
# limbs of m into MV; -m, -x, -start into NEG (7 words each)
def limbs6(base, dst, neg7=None):
    for j in range(8):
        at = 52 * j; i, s = at >> 6, at & 63
        src = (lambda k: f(neg7 + 8 * k)) if neg7 is not None else (lambda k: W(base + 8 * k))
        n = 7 if neg7 is not None else 6
        e(f"mov rax, {src(i)}")
        if s and i + 1 < n:
            e(f"mov rdx, {src(i + 1)}", f"shrd rax, rdx, {s}")
        elif s: e(f"shr rax, {s}")
        if not (neg7 is not None and j == 7): e("and rax, r15")
        e(f"mov {dst(j)}, rax")
limbs6(880, lambda j: f(MV + 8 * j))
for k, base in enumerate([880, 928, 1504]):
    e("xor ecx, ecx")
    for i in range(6): e(f"mov rax, 0", f"sbb rax, {W(base + 8 * i)}" if i else f"sub rax, {W(base)}", f"mov {f(NEG + 56 * k + 8 * i)}, rax")
    e("sbb rax, rax", f"mov {f(NEG + 56 * k + 48)}, rax")
# fix: the mov rax,0 / sub-sbb chain: mov doesn't touch flags, so the borrow carries.
lane = {0: 0, 1: 1, 2: 3}  # f = -m, g = -x, e = -start; d = 0
for k in range(3): limbs6(None, lambda j, k=k: f(STG + 32 * j + 8 * lane[k]), neg7=NEG + 56 * k)
for j in range(8): e(f"mov QWORD PTR [rsp+{STG + 32 * j + 16}], 0")
for j in range(8): e(f"vmovdqu64 {y(X[j])}, YMMWORD PTR [rsp+{STG + 32 * j}]")
e(f"vpaddq {y(X[7])}, {y(X[7])}, {bc(BIASC)}")
e("mov rax, -0x10000000000000")
for o in (0, 8, 16, 24): e(f"mov QWORD PTR [rsp+{ND + o}], rax", f"mov QWORD PTR [rsp+{NC + o}], 0")
# first low words
e(f"mov r9, {W(880)}", "mov r12, r9", "and r12d, 0x3ffffff", "mov rax, r9", "shr rax, 26", f"mov {f(FH)}, rax",
  "shl r9, 38", "shr r9, 32",
  f"mov rbx, {W(928)}", "mov eax, ebx", "and eax, 0x3ffffff", f"mov {f(G0)}, rax", "mov rax, rbx", "shr rax, 26", f"mov {f(GH)}, rax",
  "shl rbx, 38", "shr rbx, 31", "bts rbx, 60", "xor ebp, ebp", "mov r10d, 0" if DOIT else "mov r10d, 1", "mov r11d, 63")
# ---------------------------------------------------------------- the update, in pieces
def upd_start():
    return [f"vmovdqu64 {y(DIAG)}, YMMWORD PTR [rsp+{ND}]", f"vmovdqu64 {y(ACR)}, YMMWORD PTR [rsp+{NC}]",
            f"vpmovq2m k1, {y(DIAG)}", f"vpmovq2m k2, {y(ACR)}",
            f"vpaddq {y(UNB)}, {y(DIAG)}, {y(ACR)}", f"vpsraq {y(UNB)}, {y(UNB)}, 1", f"vpsubq {y(UNB)}, {y(UNB)}, {bc(BIASC)}",
            f"vpandq {y(DIAG)}, {y(DIAG)}, {bc(MASK)}", f"vpandq {y(ACR)}, {y(ACR)}, {bc(MASK)}",
            f"vpshufd {y(O)}, {y(X[0])}, 0x4e",
            f"vpxorq {y(SUM)}, {y(SUM)}, {y(SUM)}", f"vpmadd52luq {y(SUM)}, {y(DIAG)}, {y(X[0])}", f"vpmadd52luq {y(SUM)}, {y(ACR)}, {y(O)}",
            f"vpandq {y(CAR)}, {y(SUM)}, {bc(MASK)}", f"vpxorq {y(TT)}, {y(TT)}, {y(TT)}", f"vpmadd52luq {y(TT)}, {y(CAR)}, {bc(MINV)}",
            f"vmovdqa64 {y(TT)}{{k3}}{{z}}, {y(TT)}", f"vpmadd52luq {y(SUM)}, {y(TT)}, {bc(MV)}", f"vpsrlq {y(CAR)}, {y(SUM)}, 52"]
def upd_limb(j, dump=True):
    o, on = (O, ON) if j % 2 == 0 else (ON, O)
    s = [f"vpsubq {y(SUM)}{{k1}}{{z}}, {y(ZERO)}, {y(X[j])}", f"vpsubq {y(SUM)}{{k2}}, {y(SUM)}, {y(o)}",
         f"vpmadd52huq {y(SUM)}, {y(DIAG)}, {y(X[j])}", f"vpmadd52huq {y(SUM)}, {y(ACR)}, {y(o)}", f"vpmadd52huq {y(SUM)}, {y(TT)}, {bc(MV + 8 * j)}"]
    if j < 7:
        s += [f"vpshufd {y(on)}, {y(X[j + 1])}, 0x4e", f"vpmadd52luq {y(SUM)}, {y(DIAG)}, {y(X[j + 1])}", f"vpmadd52luq {y(SUM)}, {y(ACR)}, {y(on)}",
              f"vpmadd52luq {y(SUM)}, {y(TT)}, {bc(MV + 8 * j + 8)}", f"vpaddq {y(SUM)}, {y(SUM)}, {y(CAR)}", f"vpsraq {y(CAR)}, {y(SUM)}, 52",
              f"vpandq {y(NX[j])}, {y(SUM)}, {bc(MASK)}"]
        if dump and j < 3: s.append(f"vmovdqu64 YMMWORD PTR [rsp+{X0 + 32 * j}], {y(NX[j])}")
    else:
        s += [f"vpsubq {y(SUM)}, {y(SUM)}, {y(UNB)}", f"vpaddq {y(NX[7])}, {y(SUM)}, {y(CAR)}"]
    return s
# ---------------------------------------------------------------- steps with a register rotation
class St:
    def __init__(s): s.B, s.c, s.F = "rbx", "rbp", ["rax", "rcx", "rdx", "rsi", "r8"]
st = St()
def step():
    T, H, z, i, m = st.F
    if DOIT:  # only instructions on Intel's DOIT list: no bzhi, no sarx
        e(f"mov {T}, r9", f"test {st.B}, 128", f"cmovz {T}, r10", f"mov {H}, {st.B}", f"sar {H}, 1", f"mov {z}, {st.c}", f"sar {z}, 63",
          f"lea {i}, [{st.c}+1]", f"mov {m}, {st.c}", f"neg {m}", f"cmp {z}, {T}", f"cmovc r9, {H}", f"cmovc {i}, {m}", f"xor {T}, {z}", f"sub {H}, {T}")
    else:
        e(f"bzhi {T}, r9, {st.B}", f"sarx {H}, {st.B}, r10", f"sarx {z}, {st.c}, r11", f"lea {i}, [{st.c}+1]", f"mov {m}, {st.c}", f"neg {m}",
          f"cmp {z}, {T}", f"cmovc r9, {H}", f"cmovc {i}, {m}", f"xor {T}, {z}", f"sub {H}, {T}")
    st.F = [st.B, st.c, T, z, m]; st.B, st.c = H, i
def group(n, side):
    side = list(side)
    for s in range(n):
        step()
        k = len(side) // (n - s) if n - s else len(side)
        k = max(k, 1) if side else 0
        for l in side[:k]: e(*l) if isinstance(l, list) else e(l)
        side = side[k:]
    assert not side
# side work: lists of instruction groups (one group = list, kept together)
newton = lambda fr, x, t: [[f"lea {x}, [{fr}+{fr}*2]", f"xor {x}, 2"]] + [[f"mov {t}, {fr}", f"imul {t}, {x}", f"neg {t}", f"add {t}, 2", f"imul {x}, {t}"] for _ in range(3)]
def side1():
    v = [upd_start() + upd_limb(0)] + [upd_limb(j) for j in range(1, 8)]
    sc = newton("r12", "r13", "r14") + [[f"mov {f(FI)}, r13"],
          [f"mov r14, {f(G0)}", "imul r14, r13", f"imul r14, {f(FH)}"], [f"mov r15, {f(GH)}", "sub r15, r14", "and r15d, 0x1ffffff"],
          ["shl r15, 6", f"mov {f(GAM64)}, r15", "add r15, r15", f"mov {f(GAM128)}, r15"]]
    # merge: vector piece every 3 steps beginning at step 1, scalar in between
    m = []
    for k in range(26):
        g = []
        if k % 3 == 1 and k // 3 < 8: g += v[k // 3]
        if sc: g += sc.pop(0)
        m.append(g)
    assert not sc
    return m
def handover():
    B = st.B; nb = st.F[0]
    e("mov r12, 0x100000000", "lea r13, [r9+r12]", "sar r13, 33", f"lea r14, [{B}+r12*2]", "sar r14, 34",
      f"mov {f(AOLD)}, r9", f"mov {f(BOLD)}, {B}",
      "mov r15, r13", f"imul r15, {f(GAM64)}", "add r15, r9", "and r15d, 0x7fffffc0",
      "mov r12, r14", f"imul r12, {f(GAM128)}", f"add r12, {B}", "and r12d, 0xffffff80",
      "mov r9, r15", f"mov {nb}, r12", f"bts {nb}, 60", "shr r15, 6", "shr r12, 7", f"mov {f(G0B)}, r12")
    st.F = st.F[1:] + [B]; st.B = nb
def side2():
    sc = [["lea r12, [r13+r13]", "neg r12", f"mov {f(V1)}, r12"], ["lea r12, [r14+r14]", "neg r12", f"mov {f(R1)}, r12"],
          [f"imul r13, {f(G0)}", f"mov r12, {f(AOLD)}", "and r12, -64", "shl r12, 20", "sub r12, r13"], [f"imul r12, {f(FI)}", "movsxd r12, r12d", "add r12, r12", "neg r12", f"mov {f(U1)}, r12"],
          [f"imul r14, {f(G0)}", f"mov r12, {f(BOLD)}", "and r12, -128", "shl r12, 19", "sub r12, r14"], [f"imul r12, {f(FI)}", "movsxd r12, r12d", "add r12, r12", "neg r12", f"mov {f(Q1)}, r12"]]
    sc += newton("r15", "r13", "r14") + [[f"mov {f(FIB)}, r13"]]
    sc += [[f"vmovdqa64 {y(X[j])}, {y(NX[j])}" for j in range(8)]]
    return sc + [[] for _ in range(25 - len(sc))]
def boundary():
    B, c = st.B, st.c
    e(f"mov {f(CSAVE)}, {c}")
    free = [r for r in ["rax", "rbx", "rcx", "rdx", "rsi", "rbp", "r8"] if r not in (B, "rax", "rdx")]
    a1, a2, a3, a4, t = "r12", "r15", free[0], free[1], free[2]
    e("mov r12, 0x200000000", "lea r13, [r9+r12]", "sar r13, 34", f"lea r14, [{B}+r12*2]", "sar r14, 35",
      f"mov r15, r13", f"imul r15, {f(G0B)}", "and r9, -64", "shl r9, 19", "sub r9, r15", f"imul r9, {f(FIB)}", "movsxd r9, r9d",
      f"mov r15, r14", f"imul r15, {f(G0B)}", f"and {B}, -128", f"shl {B}, 18", f"sub {B}, r15", f"imul {B}, {f(FIB)}", f"movsxd {B}, {d32(B)}")
    if DUMP: e("mov QWORD PTR [rdi+2400], r14", f"mov QWORD PTR [rdi+2408], {B}", f"mov rax, {f(G0B)}", "mov QWORD PTR [rdi+2416], rax", f"mov rax, {f(FIB)}", "mov QWORD PTR [rdi+2424], rax", "mov QWORD PTR [rdi+2432], r13", "mov QWORD PTR [rdi+2440], r9")
    def n(dst, u, v, P, Q): e(f"mov {dst}, {u}", f"imul {dst}, {f(P)}", f"mov {t}, {v}", f"imul {t}, {f(Q)}", f"add {dst}, {t}")
    n(a1, "r9", "r13", U1, Q1); n(a2, "r9", "r13", V1, R1); n(a3, B, "r14", U1, Q1); n(a4, B, "r14", V1, R1)
    for o, r in ((0, a1), (8, a4), (16, a1), (24, a4)): e(f"mov QWORD PTR [rsp+{ND + o}], {r}")
    for o, r in ((0, a2), (8, a3), (16, a2), (24, a3)): e(f"mov QWORD PTR [rsp+{NC + o}], {r}")
    s0, s1, t2 = "r9", "r13", "r14"
    def low(p, q, dst):
        e(f"mov rax, {f(X0)}", f"imul {p}", f"mov {s0}, rax", f"mov {s1}, rdx", f"mov rax, {f(X0 + 8)}", f"imul {q}", f"add {s0}, rax", f"adc {s1}, rdx",
          f"shrd {s0}, {s1}, 52", f"mov {t}, {f(X1)}", f"imul {t}, {p}", f"add {s0}, {t}", f"mov {t}, {f(X1 + 8)}", f"imul {t}, {q}", f"add {s0}, {t}",
          f"mov {t}, {f(X2)}", f"imul {t}, {p}", f"mov {t2}, {f(X2 + 8)}", f"imul {t2}, {q}", f"add {t}, {t2}", f"shl {t}, 52", f"add {s0}, {t}", f"mov {dst}, {s0}")
    fl, gl = free[3], B
    low(a1, a2, fl); low(a3, a4, gl)
    # A, B, f0, g0, fh, gh
    e(f"mov r9, {fl}", "shl r9, 38", "shr r9, 32", f"mov r12, {fl}", "and r12d, 0x3ffffff", f"shr {fl}, 26", f"mov {f(FH)}, {fl}",
      f"mov eax, {d32(gl)}", "and eax, 0x3ffffff", f"mov {f(G0)}, rax",
      f"mov rax, {gl}", "shr rax, 26", f"mov {f(GH)}, rax")
    if gl != "rbx": e(f"mov rbx, {gl}")
    e("shl rbx, 38", "shr rbx, 31", "bts rbx, 60", f"mov rbp, {f(CSAVE)}")
    st.B, st.c, st.F = "rbx", "rbp", ["rax", "rcx", "rdx", "rsi", "r8"]
# ---------------------------------------------------------------- the passes
e(".p2align 5", "20:")
group(26, side1()); handover(); group(25, side2()); boundary()
e(f"sub QWORD PTR [rsp+{CNT}], 1", "jne 20b")
if DUMP:
    for j in range(8): e(f"vmovdqu64 YMMWORD PTR [rdi+{2048 + 32 * j}], {y(X[j])}")
    e(f"vmovdqu64 {y(SUM)}, YMMWORD PTR [rsp+{ND}]", f"vmovdqu64 YMMWORD PTR [rdi+2304], {y(SUM)}",
      f"vmovdqu64 {y(SUM)}, YMMWORD PTR [rsp+{NC}]", f"vmovdqu64 YMMWORD PTR [rdi+2336], {y(SUM)}",
      "mov QWORD PTR [rdi+2368], rbp", "mov QWORD PTR [rdi+2376], r9", "mov QWORD PTR [rdi+2384], rbx")
# ---------------------------------------------------------------- the last update
e(*upd_start()); e(*upd_limb(0, False))
for j in range(1, 8): e(*upd_limb(j, False))
for j in range(8): e(f"vmovdqu64 YMMWORD PTR [rsp+{STG + 32 * j}], {y(NX[j])}")
# ---------------------------------------------------------------- d to words, sign, +32m, REDC by 2^64 and 2^11, subtract
dl = lambda j: f"QWORD PTR [rsp+{STG + 32 * j + 16}]"
w = ["r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
e(f"mov r8, {dl(1)}", "mov r9, r8", "shl r8, 52", f"or r8, {dl(0)}",
  "shr r9, 12", f"mov rax, {dl(2)}", "mov r10, rax", "shl rax, 40", "or r9, rax",
  "shr r10, 24", f"mov rax, {dl(3)}", "mov r11, rax", "shl rax, 28", "or r10, rax",
  "shr r11, 36", f"mov rax, {dl(4)}", "mov r12, rax", "shl rax, 16", "or r11, rax",
  "shr r12, 48", f"mov rax, {dl(5)}", "shl rax, 4", "or r12, rax", f"mov rax, {dl(6)}", "mov r13, rax", "shl rax, 56", "or r12, rax",
  "shr r13, 8", f"mov r14, {dl(7)}", f"sub r14, {f(BIASC)}", "mov rax, r14", "shl rax, 44", "or r13, rax", "sar r14, 20")
# sign of f: bit 1 of limb 0 of f
e(f"mov rcx, QWORD PTR [rsp+{STG}]", "shr ecx, 1", "and ecx, 1", "mov rdx, rcx", "neg rdx")
for r in w[:7]: e(f"xor {r}, rdx")
e(f"add r8, rcx"); [e(f"adc {r}, 0") for r in w[1:7]]
# + 32 m: words of m shifted by 5, made before the carry chain (shld writes the flags)
mr = ["rax", "rbx", "rcx", "rdx", "rsi", "rbp", "r15"]
e(f"mov rax, {W(880)}", "shl rax, 5")
for i in range(1, 6): e(f"mov {mr[i]}, {W(880 + 8 * i)}", f"mov r15, {W(880 + 8 * i - 8)}", f"shld {mr[i]}, r15, 5")
e(f"mov r15, {W(920)}", "shr r15, 59")
e("add r8, rax"); [e(f"adc {w[i]}, {mr[i]}") for i in range(1, 7)]
# REDC 64: q = r8 * minv; (w + q m) / 2^64 -> r9..r15 (7 words)
e(f"mov rdx, r8", f"imul rdx, {W(4048)}", "xor r15d, r15d")
for i in range(6):
    e(f"mulx rcx, rax, {W(880 + 8 * i)}", f"adcx {w[i]}, rax", f"adox {w[i + 1]}, rcx")
e("mov eax, 0", "adcx r14, rax", "adox r15, rax", "adcx r15, rax")
# REDC 11 on r9..r15: q = (r9 * minv) mod 2^11
e(f"mov rdx, r9", f"imul rdx, {W(4048)}", "and edx, 0x7ff", "xor eax, eax")
for i in range(6):
    e(f"mulx rcx, rax, {W(880 + 8 * i)}", f"adcx {w[i + 1]}, rax", f"adox {w[i + 2]}, rcx")
e("mov eax, 0", "adcx r15, rax")
for i in range(1, 7): e(f"shrd {w[i]}, {w[i + 1]}, 11")
# now r9..r14 (and r15>>11 = 0 or small) < 2m; subtract m
e("shr r15, 11")
for i, r in enumerate(["rax", "rbx", "rcx", "rdx", "rsi", "rbp"]): e(f"mov {r}, {w[i + 1]}", (f"sub" if i == 0 else "sbb") + f" {r}, {W(880 + 8 * i)}")
e("sbb r15, 0")
for i, r in enumerate(["rax", "rbx", "rcx", "rdx", "rsi", "rbp"]): e(f"cmovc {r}, {w[i + 1]}", f"mov {W(1456 + 8 * i)}, {r}")
# ---------------------------------------------------------------- epilogue
for j, r in enumerate(SAVEDZ): e(f"vmovdqu64 zmm{r}, ZMMWORD PTR [rsp+{ZSAVE + 64 * j}]")
for k in range(3): e(f"kmovq k{k + 1}, {f(KSAVE + 8 * k)}")
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {r}, {f(GSAVE + 8 * k)}")
e(f"mov rsp, {f(OLDSP)}", "ret")
print("\n".join(out))
