# gen_avx2c.py: bench/ only, unproven. gen_avx2b.py's AVX2 inversion with only instructions the x86-64 model has
# (no vpinsrq, shrd, movsxd, bts by an immediate, imul from memory) and structured control flow (a do-while loop and
# an if, no jump into the loop), as the Lean definition will state it. Same ABI as vg_inv6.
#
# The inversion: half-delta divsteps on packed words (gen.py's DOIT step), passes of 26 + 25 steps; the first pass
# begins at its second group, so the loop body is: group 2, the boundary, and, but in the last turn, group 1 and the
# hand-over (18 x 25 + 17 x 26 = 892 >= 885 steps). The update of (f, g, d, e) by each pass's matrix runs in the
# 64-bit lanes [f, g, d, e] of 13 limbs of 30 bits (crypto-notes' "lanes", note 2, invert.h): the matrix (scale 2^51)
# scaled to 2^60 as lo + 2^30 hi, products by vpmuldq, sums held 2^62 larger, d and e made divisible by t m.
N = 13
NP = N + 1
out = []
def e(*ls): out.extend(ls)
def d32(r): return r + 'd' if r[1:].isdigit() else 'e' + r[1:]
# ---------------------------------------------------------------- frame
OLDSP, GSAVE, WS, CNT = 0, 8, 56, 72
G0, FH, GH, FI, GAM64, GAM128, G0B, FIB, U1, Q1, V1, R1, AOLD, BOLD = range(96, 208, 8)
LL, J64, J128, MASK33, C60 = 208, 216, 224, 232, 240
CA, CB, CAS, CBS = 256, 272, 288, 304
BIASV, NEXTB, MASKV, MASKDE, INVDE = 320, 352, 384, 416, 448
XV = 512
MV = XV + 32 * N
YSAVE = MV + 32 * N
FRAME = YSAVE + 32 * 10
def f(o): return f"QWORD PTR [rsp+{o}]"
def Y(o): return f"YMMWORD PTR [rsp+{o}]"
def X(o): return f"XMMWORD PTR [rsp+{o}]"
W = lambda off: f"QWORD PTR [rdi+{off}]"
y = lambda i: f"ymm{i}"
LO0, LO1, HI0, HI1, T0, T1, SUM, NXT, XX, YY, P, Q, MASK, R = range(14)
XL = lambda j, lane: f"QWORD PTR [rsp+{XV + 32 * j + 8 * lane}]"
# ---------------------------------------------------------------- the update: piece p of 0..13
def piece(p):
    """sum_p = (sum_{p-1} >> 30) + [next_{p-1} + x lo0 + y lo1 + t0 M_p + t1 M_{p-1}]; limb p - 2 of the result"""
    s = []
    if p < N:
        s += [f"vmovdqu {y(XX)}, {Y(XV + 32 * p)}", f"vpshufd {y(YY)}, {y(XX)}, 0x4e",
              f"vpmuldq {y(P)}, {y(XX)}, {y(LO0)}", f"vpmuldq {y(Q)}, {y(YY)}, {y(LO1)}", f"vpaddq {y(P)}, {y(P)}, {y(Q)}"]
        if p: s += [f"vpmuldq {y(R)}, {y(T0)}, {Y(MV + 32 * p)}", f"vpaddq {y(P)}, {y(P)}, {y(R)}"]
    else:
        s += [f"vpxor {y(P)}, {y(P)}, {y(P)}"]
    if p > 1: s += [f"vpmuldq {y(R)}, {y(T1)}, {Y(MV + 32 * (p - 1))}", f"vpaddq {y(P)}, {y(P)}, {y(R)}"]
    if p: s += [f"vpaddq {y(P)}, {y(P)}, {y(NXT)}"]
    if p < N:
        s += [f"vpmuldq {y(NXT)}, {y(XX)}, {y(HI0)}", f"vpmuldq {y(Q)}, {y(YY)}, {y(HI1)}",
              f"vpaddq {y(NXT)}, {y(NXT)}, {y(Q)}", f"vpaddq {y(NXT)}, {y(NXT)}, {Y(NEXTB)}"]
    if p == 0: s.append(f"vpaddq {y(SUM)}, {y(P)}, {Y(BIASV)}")
    else: s += [f"vpsrlq {y(SUM)}, {y(SUM)}, 30", f"vpaddq {y(SUM)}, {y(SUM)}, {y(P)}"]
    if p < 2:
        t = T0 if p == 0 else T1
        s += [f"vpmuludq {y(t)}, {y(SUM)}, {Y(INVDE)}", f"vpand {y(t)}, {y(t)}, {Y(MASKDE)}",
              f"vpmuldq {y(R)}, {y(t)}, {Y(MV)}", f"vpaddq {y(SUM)}, {y(SUM)}, {y(R)}"]
    else:
        s += [f"vpand {y(Q)}, {y(SUM)}, {y(MASK)}", f"vmovdqu {Y(XV + 32 * (p - 2))}, {y(Q)}"]
    if p == N:
        s += [f"vpsrlq {y(Q)}, {y(SUM)}, 30", f"vmovdqu {Y(XV + 32 * (N - 1))}, {y(Q)}"]
    return s
# ---------------------------------------------------------------- steps with a register rotation; r9 = A, r10 = 0
class St: pass
st = St()
def reset(): st.B, st.c, st.F = "rbx", "rbp", ["rcx", "r11", "rsi", "r8", "rdi"]
def step():
    T, H, z, i, m = st.F
    e(f"mov {T}, r9", f"test {st.B}, 128", f"cmovz {T}, r10", f"mov {H}, {st.B}", f"sar {H}, 1", f"mov {z}, {st.c}", f"sar {z}, 63",
      f"lea {i}, [{st.c}+1]", f"mov {m}, {st.c}", f"neg {m}", f"cmp {z}, {T}", f"cmovc r9, {H}", f"cmovc {i}, {m}", f"xor {T}, {z}", f"sub {H}, {T}")
    st.F = [st.B, st.c, T, z, m]; st.B, st.c = H, i
def group(n, sched):
    for s in range(n):
        step()
        for l in sched.get(s, []): e(*l)
newton = lambda fr, x, t: [[f"lea {x}, [{fr}+{fr}*2]", f"xor {x}, 2"]] + [[f"mov {t}, {fr}", f"imul {t}, {x}", f"neg {t}", f"add {t}, 2", f"imul {x}, {t}"] for _ in range(3)]
def side1():
    """f0 in r12 from the boundary: fi = 1/f0; fh, gh = (f, g) >> 26 from the limbs 0..3 of the update (pieces 2..5);
    gamma = gh - g0 fi fh"""
    s = newton("r12", "r13", "r14") + [[f"mov {f(FI)}, r13"]]
    lows = []
    for lane, dst in ((0, FH), (1, GH)):
        lows += [[f"mov r14, {XL(1, lane)}", "shl r14, 30", f"or r14, {XL(0, lane)}", f"mov rax, {XL(2, lane)}", "mov rdx, rax", "shl rdx, 60", "or r14, rdx"],
                 ["shr rax, 4", f"mov rdx, {XL(3, lane)}", "shl rdx, 26", "or rax, rdx", "shld rax, r14, 38", f"mov {f(dst)}, rax"]]
    gam = [[f"mov r14, {f(G0)}", "imul r14, r13", f"mov r12, {f(FH)}", "imul r14, r12"],
           [f"mov r12, {f(GH)}", "sub r12, r14", "and r12d, 0x1ffffff"],
           ["shl r12, 6", f"mov {f(GAM64)}, r12", "add r12, r12", f"mov {f(GAM128)}, r12"]]
    return s, lows, gam
def handover():
    B = st.B; nb = st.F[0]
    e("mov r12, 0x100000000", "lea r13, [r9+r12]", "sar r13, 33", f"lea r14, [{B}+r12*2]", "sar r14, 34",
      f"mov {f(AOLD)}, r9", f"mov {f(BOLD)}, {B}",
      f"mov r15, {f(GAM64)}", "imul r15, r13", "add r15, r9", "and r15d, 0x7fffffc0",
      f"mov r12, {f(GAM128)}", "imul r12, r14", f"add r12, {B}", "and r12d, 0xffffff80",
      "mov r9, r15", f"mov {nb}, r12", f"or {nb}, {f(C60)}", "shr r15, 6", "shr r12, 7", f"mov {f(G0B)}, r12")
    st.F = st.F[1:] + [B]; st.B = nb
def side2():
    """v1, r1 in r13, r14 and f0b in r15 from the hand-over: u1, q1; the matrix's columns as vectors; fib = 1/f0b;
    f after the first group = f1 + u1 fh + v1 gh, fh1 = that >> 25 (g likewise); K = fib fh1, L = 1 + 2^25 K,
    J = gh1 - g0b K, for the boundary"""
    sc = [[f"mov {f(V1)}, r13"], [f"mov {f(R1)}, r14"],
          [f"mov rax, {f(G0)}", "imul r13, rax", f"mov r12, {f(AOLD)}", "and r12, -64", "shl r12, 20", "sub r12, r13"],
          [f"mov rax, {f(FI)}", "imul r12, rax", "shl r12, 32", "sar r12, 32", f"mov {f(U1)}, r12"],
          [f"mov rax, {f(G0)}", "imul r14, rax", f"mov r12, {f(BOLD)}", "and r12, -128", "shl r12, 19", "sub r12, r14"],
          [f"mov rax, {f(FI)}", "imul r12, rax", "shl r12, 32", "sar r12, 32", f"mov {f(Q1)}, r12"],
          [f"vmovq xmm14, {f(U1)}", f"vmovq xmm15, {f(V1)}", "vpunpcklqdq xmm14, xmm14, xmm15", f"vmovdqu {X(CA)}, xmm14",
           "vpshufd xmm14, xmm14, 0x4e", f"vmovdqu {X(CAS)}, xmm14"],
          [f"vmovq xmm14, {f(Q1)}", f"vmovq xmm15, {f(R1)}", "vpunpcklqdq xmm14, xmm14, xmm15", f"vmovdqu {X(CB)}, xmm14",
           "vpshufd xmm14, xmm14, 0x4e", f"vmovdqu {X(CBS)}, xmm14"]]
    sc += newton("r15", "r13", "r14") + [[f"mov {f(FIB)}, r13"]]
    sc += [[f"mov r12, {f(AOLD)}", "sar r12, 6", f"mov r14, {f(V1)}", "shl r14, 27", "sub r12, r14"],
           [f"mov r14, {f(U1)}", f"mov rax, {f(FH)}", "imul r14, rax", "add r12, r14", f"mov r14, {f(V1)}", f"mov rax, {f(GH)}", "imul r14, rax",
            "add r12, r14", "sar r12, 25"],
           ["imul r12, r13", "mov r14, r12", "shl r14, 25", "inc r14", f"mov {f(LL)}, r14", f"mov r14, {f(G0B)}", "imul r14, r12"],
           [f"mov r15, {f(BOLD)}", "sar r15, 7", f"mov rax, {f(R1)}", "shl rax, 27", "sub r15, rax"],
           [f"mov rax, {f(Q1)}", f"mov rdx, {f(FH)}", "imul rax, rdx", "add r15, rax", f"mov rax, {f(R1)}", f"mov rdx, {f(GH)}", "imul rax, rdx",
            "add r15, rax", "sar r15, 25"],
           ["sub r15, r14", "shl r15, 6", f"mov {f(J64)}, r15", "add r15, r15", f"mov {f(J128)}, r15"]]
    return sc
def boundary():
    """v2, r2; the next A = 64 (f2 + u2 fh1 + v2 gh1 mod 2^26) = (A L + 64 v2 J) mod 2^32 and B likewise mod 2^33 with its
    marker (the critical path); then u2, q2 and the update's matrix M = M2 M1 in vector lanes"""
    B, c = st.B, st.c
    e("mov r12, 0x200000000", "lea r13, [r9+r12]", "sar r13, 34", f"lea r14, [{B}+r12*2]", "sar r14, 35",
      "mov r15, r9", f"mov rax, {B}")
    if c != "rbp": e(f"mov rbp, {c}")
    e(f"mov rcx, {f(LL)}", "and r9, -64", "imul r9, rcx", f"mov rdx, {f(J64)}", "imul rdx, r13", "add r9, rdx", "mov r9d, r9d",
      "mov rbx, rax", "and rbx, -128", "imul rbx, rcx", f"mov rdx, {f(J128)}", "imul rdx, r14", "add rbx, rdx",
      f"and rbx, {f(MASK33)}", f"or rbx, {f(C60)}",
      "mov r12, r9", "shr r12, 6", "mov rdx, rbx", "shr rdx, 7", "and edx, 0x3ffffff", f"mov {f(G0)}, rdx")
    e(f"mov rcx, {f(G0B)}", "mov rsi, rcx", "imul rcx, r13", "and r15, -64", "shl r15, 19", "sub r15, rcx", f"mov rdx, {f(FIB)}",
      "imul r15, rdx", "shl r15, 32", "sar r15, 32",
      "imul rsi, r14", "and rax, -128", "shl rax, 18", "sub rax, rsi", "imul rax, rdx", "shl rax, 32", "sar rax, 32")
    # (M11, M22) = (u2, q2) (U1, V1) + (v2, r2) (Q1, R1); (M12, M21) = (u2, q2) (V1, U1) + (v2, r2) (R1, Q1)
    e("vmovq xmm14, r15", f"vmovq xmm{R}, rax", f"vpunpcklqdq xmm14, xmm14, xmm{R}",
      "vmovq xmm15, r13", f"vmovq xmm{R}, r14", f"vpunpcklqdq xmm15, xmm15, xmm{R}",
      f"vpmuldq xmm{P}, xmm14, {X(CA)}", f"vpmuldq xmm{Q}, xmm15, {X(CB)}", f"vpaddq xmm{P}, xmm{P}, xmm{Q}",
      f"vpmuldq xmm{R}, xmm14, {X(CAS)}", f"vpmuldq xmm{Q}, xmm15, {X(CBS)}", f"vpaddq xmm{R}, xmm{R}, xmm{Q}",
      f"vinserti128 {y(P)}, {y(P)}, xmm{P}, 1", f"vinserti128 {y(R)}, {y(R)}, xmm{R}, 1")
    for src, lo, hi in ((P, LO0, HI0), (R, LO1, HI1)):
        e(f"vpsllq {y(lo)}, {y(src)}, 9", f"vpand {y(lo)}, {y(lo)}, {y(MASK)}", f"vpsrlq {y(hi)}, {y(src)}, 21")
    reset()
# ---------------------------------------------------------------- a pass's schedule
P1 = [1, 4, 7, 10, 13, 16]          # pieces 0..5 in group 1
LOWAT = 17                          # fh, gh and gamma after them
rest = list(range(len(P1), NP))
rat = [LOWAT + 1 + (51 - LOWAT - 1) * i // len(rest) for i in range(len(rest))]   # the rest over steps 18..50
g1, g2 = {}, {}
for p, s in zip(range(len(P1)), P1): g1.setdefault(s, []).append(piece(p))
s1, lows, gam = side1()
for k, l in enumerate(s1): g1.setdefault(k, []).append(l)
for k, l in enumerate(lows + gam): g1.setdefault(LOWAT + k, []).append(l)
for p, s in zip(rest, rat): (g1 if s < 26 else g2).setdefault(s if s < 26 else s - 26, []).append(piece(p))
for k, l in enumerate(side2()): g2.setdefault(k, []).append(l)
KF = min(p for p, s in zip(rest, rat) if s >= 26)     # the first piece of group 2
# ---------------------------------------------------------------- prologue
e("mov rax, rsp", "and rsp, -64", f"sub rsp, {FRAME}", f"mov {f(OLDSP)}, rax", f"mov {f(WS)}, rdi")
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {f(GSAVE + 8 * k)}, {r}")
for k in range(10): e(f"vmovdqu {Y(YSAVE + 32 * k)}, ymm{6 + k}")
e(f"mov QWORD PTR [rsp+{CNT}], 18", "mov rax, 0x1ffffffff", f"mov {f(MASK33)}, rax", "mov rax, 0x1000000000000000", f"mov {f(C60)}, rax")
def bcast(reg, slot, de=False):
    e(f"vmovq xmm0, {reg}", "vpbroadcastq ymm0, xmm0")
    if de: e("vpxor xmm1, xmm1, xmm1", "vinserti128 ymm0, ymm1, xmm0, 1")
    e(f"vmovdqu {Y(slot)}, ymm0")
e("mov rax, 0x4000000000000000"); bcast("rax", BIASV)
e("mov rax, 0x3fffffff00000000"); bcast("rax", NEXTB)
e("mov edx, 0x3fffffff"); bcast("rdx", MASKV); bcast("rdx", MASKDE, True)
e(f"mov rax, {W(4048)}", "and rax, rdx"); bcast("rax", INVDE, True)
e(f"vmovdqu {y(MASK)}, {Y(MASKV)}")
# the words of m, x, 0, start in the lanes of ymm6..11, then each limb by shifts; MV: m's limbs in every lane
WR = [6, 7, 8, 9, 10, 11]
for i in range(6):
    e(f"vmovq xmm0, {W(880 + 8 * i)}", f"vmovq xmm2, {W(928 + 8 * i)}", "vpunpcklqdq xmm0, xmm0, xmm2",
      f"vmovq xmm1, {W(1504 + 8 * i)}", "vpxor xmm2, xmm2, xmm2", "vpunpcklqdq xmm1, xmm2, xmm1", f"vinserti128 ymm{WR[i]}, ymm0, xmm1, 1")
for j in range(N):
    at = 30 * j; i, sh = at >> 6, at & 63
    if sh == 0: e(f"vpand ymm0, ymm{WR[i]}, {y(MASK)}")
    else:
        e(f"vpsrlq ymm0, ymm{WR[i]}, {sh}")
        if i + 1 < 6 and sh > 34: e(f"vpsllq ymm1, ymm{WR[i + 1]}, {64 - sh}", "vpor ymm0, ymm0, ymm1")
        e(f"vpand ymm0, ymm0, {y(MASK)}")
    e(f"vmovdqu {Y(XV + 32 * j)}, ymm0", "vpermq ymm1, ymm0, 0", f"vmovdqu {Y(MV + 32 * j)}, ymm1")
# the identity, scaled to 2^60
e(f"vpxor {y(LO0)}, {y(LO0)}, {y(LO0)}", f"vpxor {y(LO1)}, {y(LO1)}, {y(LO1)}", f"vpxor {y(HI1)}, {y(HI1)}, {y(HI1)}",
  "mov eax, 0x40000000", f"vmovq xmm{HI0}, rax", f"vpbroadcastq {y(HI0)}, xmm{HI0}")
# the code of group 1 and the hand-over, from the rotation's start, ending where group 2 begins (S21)
reset()
pre = out; out = []
group(26, g1); handover()
B21, C21 = st.B, st.c
g1code = out; out = pre
# the state where group 2 begins, as if the first group had run no steps (M1 = 2^26 I)
e(f"mov rax, {W(880)}", f"mov rdx, {W(928)}", "mov r12, rax", "and r12d, 0x3ffffff")
for l in newton("r12", "r13", "r14"): e(*l)
e(f"mov {f(FI)}, r13", "mov r14, r12", "shl r14, 6", f"mov {f(AOLD)}, r14",
  "mov r14, rdx", "and r14d, 0x3ffffff", f"mov {f(G0)}, r14", "shl r14, 7", f"or r14, {f(C60)}", f"mov {f(BOLD)}, r14",
  f"mov r14, {W(888)}", "shld r14, rax, 38", f"mov {f(FH)}, r14",
  f"mov r14, {W(936)}", "shld r14, rdx, 38", f"mov {f(GH)}, r14",
  "mov r15, rax", "and r15d, 0x1ffffff", "mov r9, r15", "shl r9, 6",
  "mov r14, rdx", "and r14d, 0x1ffffff", f"mov {f(G0B)}, r14", "shl r14, 7", f"or r14, {f(C60)}", f"mov {B21}, r14",
  f"xor {d32(C21)}, {d32(C21)}", "xor r13d, r13d", "mov r14d, 0x4000000", "xor r10d, r10d")
# the pieces before KF ran under the identity: their state
e(f"vpxor {y(T0)}, {y(T0)}, {y(T0)}", f"vpxor {y(T1)}, {y(T1)}, {y(T1)}",
  f"vmovdqu {y(P)}, {Y(XV + 32 * (KF - 2))}", f"vpsllq {y(P)}, {y(P)}, 30", f"vpaddq {y(P)}, {y(P)}, {Y(XV + 32 * (KF - 3))}",
  f"vpaddq {y(SUM)}, {y(P)}, {Y(BIASV)}",
  f"vmovdqu {y(P)}, {Y(XV + 32 * (KF - 1))}", f"vpsllq {y(P)}, {y(P)}, 30", f"vpaddq {y(NXT)}, {y(P)}, {Y(NEXTB)}")
# ---------------------------------------------------------------- the loop: { group 2; boundary; if (--count) { group 1; hand-over } } while count
st.B, st.c, st.F = B21, C21, None
pre = out; out = []
# the rotation at group 2's start: B21, C21 and the others free
reset(); group(26, {}); handover(); F21 = st.F          # replay only to learn the free registers (code discarded)
out = []
st.B, st.c, st.F = B21, C21, F21
group(25, g2); boundary()
body2 = out; out = pre
e("20:"); e(*body2); e(f"sub QWORD PTR [rsp+{CNT}], 1", "je 22f"); e(*g1code); e(f"cmp QWORD PTR [rsp+{CNT}], 0", "jne 20b"); e("22:")
# ---------------------------------------------------------------- the last update; d to 7 words
for p in range(NP): e(*piece(p))
w = ["r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
DL = lambda j: f"QWORD PTR [rsp+{XV + 32 * j + 16}]"
for i in range(7): e(f"xor {d32(w[i])}, {d32(w[i])}")
for j in range(N):
    at_ = 30 * j
    for i in range(7):
        sh = at_ - 64 * i
        if j == N - 1:
            if sh >= 64 or sh <= -64: continue
        elif sh >= 64 or sh <= -30: continue
        e(f"mov rax, {DL(j)}")
        if j == N - 1: e("shl rax, 32", "sar rax, 32")
        if sh > 0: e(f"shl rax, {sh}")
        elif sh < 0: e(("sar" if j == N - 1 else "shr") + f" rax, {-sh}")
        e(f"or {w[i]}, rax")
e(f"mov rdi, {f(WS)}")
# ---------------------------------------------------------------- f d, +32 m, REDC by 2^64 and 2^11 (mul), subtract
e(f"mov rcx, {f(XV)}", "shr ecx, 1", "and ecx, 1", "mov rdx, rcx", "neg rdx")
for r in w[:7]: e(f"xor {r}, rdx")
e("add r8, rcx"); [e(f"adc {r}, 0") for r in w[1:7]]
mr = ["rax", "rbx", "rcx", "rdx", "rsi", "rbp", "r15"]
e(f"mov rax, {W(880)}", "shl rax, 5")
for i in range(1, 6): e(f"mov {mr[i]}, {W(880 + 8 * i)}", f"mov r15, {W(880 + 8 * i - 8)}", f"shld {mr[i]}, r15, 5")
e(f"mov r15, {W(920)}", "shr r15, 59")
e("add r8, rax"); [e(f"adc {w[i]}, {mr[i]}") for i in range(1, 7)]
def redc(lo, bits):
    e(f"mov rsi, {W(4048)}", f"imul rsi, {w[lo]}")
    if bits: e(f"shl rsi, {64 - bits}", f"shr rsi, {64 - bits}")
    e("xor ebx, ebx")
    for i in range(6):
        e(f"mov rax, {W(880 + 8 * i)}", "mul rsi", "add rax, rbx", "adc rdx, 0", f"add {w[lo + i]}, rax", "adc rdx, 0", "mov rbx, rdx")
    e(f"add {w[lo + 6]}, rbx")
    if lo + 7 < 8: e(f"adc {w[lo + 7]}, 0")
e("xor r15d, r15d"); redc(0, None); redc(1, 11)
for i in range(1, 7): e(f"mov rax, {w[i + 1]}", f"shld rax, {w[i]}, 53", f"mov {w[i]}, rax")   # w_i = shrd(w_i, w_i+1, 11)
e("shr r15, 11")
for i, r in enumerate(["rax", "rbx", "rcx", "rdx", "rsi", "rbp"]): e(f"mov {r}, {w[i + 1]}", (f"sub" if i == 0 else "sbb") + f" {r}, {W(880 + 8 * i)}")
e("sbb r15, 0")
for i, r in enumerate(["rax", "rbx", "rcx", "rdx", "rsi", "rbp"]): e(f"cmovc {r}, {w[i + 1]}", f"mov {W(1456 + 8 * i)}, {r}")
for k in range(10): e(f"vmovdqu ymm{6 + k}, {Y(YSAVE + 32 * k)}")
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {r}, {f(GSAVE + 8 * k)}")
e(f"mov rsp, {f(OLDSP)}", "ret")
print(".intel_syntax noprefix\n.text\n.globl inv52\ninv52:\n" + "\n".join(out))
