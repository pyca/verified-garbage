# gen_avx2.py: bench/ only, unproven. The inversion of inv52.c / gen.py (DOIT steps, 18 passes of 26 + 25) with the
# per-pass update of (f, g, d, e) in AVX2, after crypto-notes (note 2, chapter 7, bench/ablations/methods/invert.h,
# the form "lanes"): the four numbers in the 64-bit lanes [f, g, d, e] of 13 limbs of 30 bits (the top one signed),
# the pass's matrix M (scale 2^51) scaled to 2^60 and split as lo + 2^30 hi (lo in [0, 2^30), hi signed), so that the
# division drops two limbs; d and e made divisible by t m, t = t0 + 2^30 t1. Products by vpmuldq (signed 32 x 32: an
# MCDT instruction, which vg runs under vg_mcdt_enter: not done here). Sums are held 2^62 larger, for logical shifts.
# Needs AVX2 only (no BMI2, ADX). Generic in the modulus, as vg_inv6.
# ABI as vg_inv6: rdi = ws; m at 880, x at 928, start at 1504, -1/m mod 2^64 at 4048, result at 1456; callee-saved
# GPRs and ymm6-15 kept.
import os
PASSES = int(os.environ.get('PASSES', 18))
SPREAD = os.environ.get('SPREAD', 'even')
out = []
def e(*ls): out.extend(ls)
def d32(r): return r + 'd' if r[1:].isdigit() else 'e' + r[1:]
N = 13                                   # limbs
OLDSP, GSAVE, WS, MINV, CNT, CSAVE = 0, 8, 56, 64, 72, 80
G0, FH, GH, FI, GAM64, GAM128, G0B, FIB, U1, Q1, V1, R1, AOLD, BOLD = range(96, 208, 8)
MAT = 224                                # [u r u r] [v q v q], 64 bytes
CB = 320                                 # constants, 32 bytes each
BIASV, NEXTB, MASKV, MASKDE, INVDE = (CB + 32 * k for k in range(5))
XV = 512                                 # 13 limbs x 32
MV = XV + 32 * N                         # 13 limbs of m, broadcast
YSAVE = MV + 32 * N                      # ymm6-15
FRAME = YSAVE + 32 * 10
def f(o): return f"QWORD PTR [rsp+{o}]"
def Y(o): return f"YMMWORD PTR [rsp+{o}]"
W = lambda off: f"QWORD PTR [rdi+{off}]"
y = lambda i: f"ymm{i}"
LO0, LO1, HI0, HI1, T0, T1, SUM, NXT, XX, YY, P, Q, MASK = range(13)
# ---------------------------------------------------------------- prologue
e("mov rax, rsp", "and rsp, -64", f"sub rsp, {FRAME}", f"mov {f(OLDSP)}, rax", f"mov {f(WS)}, rdi")
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {f(GSAVE + 8 * k)}, {r}")
for k in range(10): e(f"vmovdqu {Y(YSAVE + 32 * k)}, ymm{6 + k}")
e(f"mov rax, {W(4048)}", f"mov {f(MINV)}, rax", f"mov QWORD PTR [rsp+{CNT}], {PASSES}")
# constants, each built in a register and stored whole (so that later loads are forwarded)
def bcast(reg, slot, de=False):
    e(f"vmovq xmm0, {reg}", "vpbroadcastq ymm0, xmm0")
    if de: e("vpxor xmm1, xmm1, xmm1", "vinserti128 ymm0, ymm1, xmm0, 1")
    e(f"vmovdqa {Y(slot)}, ymm0")
e("mov rax, 0x1ffffffff", f"mov {f(312)}, rax")
e("mov rax, 0x4000000000000000"); bcast("rax", BIASV)
e("mov rax, 0x3fffffff00000000"); bcast("rax", NEXTB)
e("mov edx, 0x3fffffff"); bcast("rdx", MASKV); bcast("rdx", MASKDE, True)
e(f"mov rax, {W(4048)}", "and rax, rdx"); bcast("rax", INVDE, True)
# limbs of m (lane f, and broadcast into MV), x (lane g), 0 (lane d), start (lane e): the words in lanes, then shifts
e(f"vmovdqa {y(MASK)}, {Y(MASKV)}")
WR = [6, 7, 8, 9, 10, 11]
for i in range(6):
    e(f"vmovq xmm0, {W(880 + 8 * i)}", f"vpinsrq xmm0, xmm0, {W(928 + 8 * i)}, 1", f"vmovq xmm1, {W(1504 + 8 * i)}",
      "vpslldq xmm1, xmm1, 8", f"vinserti128 ymm{WR[i]}, ymm0, xmm1, 1")
for j in range(N):
    at = 30 * j; i, sh = at >> 6, at & 63
    if sh == 0: e(f"vpand ymm0, ymm{WR[i]}, {y(MASK)}")
    else:
        e(f"vpsrlq ymm0, ymm{WR[i]}, {sh}")
        if i + 1 < 6 and sh > 34: e(f"vpsllq ymm1, ymm{WR[i + 1]}, {64 - sh}", "vpor ymm0, ymm0, ymm1")
        e(f"vpand ymm0, ymm0, {y(MASK)}")
    e(f"vmovdqa {Y(XV + 32 * j)}, ymm0", "vpermq ymm1, ymm0, 0", f"vmovdqa {Y(MV + 32 * j)}, ymm1")
e(f"vmovdqa {y(MASK)}, {Y(MASKV)}")
# the identity, scaled to 2^60: lo = 0, hi = 2^30 on the diagonal
e(f"vpxor {y(LO0)}, {y(LO0)}, {y(LO0)}", f"vpxor {y(LO1)}, {y(LO1)}, {y(LO1)}", f"vpxor {y(HI1)}, {y(HI1)}, {y(HI1)}",
  "mov eax, 0x40000000", f"vmovq xmm{HI0}, rax", f"vpbroadcastq {y(HI0)}, xmm{HI0}")
ENTRY = os.environ.get('ENTRY', '1') == '1'
if not ENTRY:
    # first low words, as gen.py
    e(f"mov r9, {W(880)}", "mov r12, r9", "and r12d, 0x3ffffff", "mov rax, r9", "shr rax, 26", f"mov {f(FH)}, rax",
      "shl r9, 38", "shr r9, 32",
      f"mov rbx, {W(928)}", "mov eax, ebx", "and eax, 0x3ffffff", f"mov {f(G0)}, rax", "mov rax, rbx", "shr rax, 26", f"mov {f(GH)}, rax",
      "shl rbx, 38", "shr rbx, 31", "bts rbx, 60", "xor ebp, ebp", "xor r10d, r10d")
# ---------------------------------------------------------------- the update: piece p of 0..13
R = 13
def piece(p):
    """sum_p = (sum_{p-1} >> 30) + [next_{p-1} + x lo0 + y lo1 + t0 M_p + t1 M_{p-1}]: the bracket off the chain"""
    s = []
    if p < N:
        s += [f"vmovdqa {y(XX)}, {Y(XV + 32 * p)}", f"vpshufd {y(YY)}, {y(XX)}, 0x4e",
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
        s += [f"vpand {y(Q)}, {y(SUM)}, {y(MASK)}", f"vmovdqa {Y(XV + 32 * (p - 2))}, {y(Q)}"]
    if p == N:
        s += [f"vpsrlq {y(Q)}, {y(SUM)}, 30", f"vmovdqa {Y(XV + 32 * (N - 1))}, {y(Q)}"]
    return s
NP = N + 1
# ---------------------------------------------------------------- steps with a register rotation
class St: pass
st = St()
def reset(): st.B, st.c, st.F = "rbx", "rbp", ["rcx", "r11", "rsi", "r8", "rdi"]
reset()
def step():
    T, H, z, i, m = st.F
    e(f"mov {T}, r9", f"test {st.B}, 128", f"cmovz {T}, r10", f"mov {H}, {st.B}", f"sar {H}, 1", f"mov {z}, {st.c}", f"sar {z}, 63",
      f"lea {i}, [{st.c}+1]", f"mov {m}, {st.c}", f"neg {m}", f"cmp {z}, {T}", f"cmovc r9, {H}", f"cmovc {i}, {m}", f"xor {T}, {z}", f"sub {H}, {T}")
    st.F = [st.B, st.c, T, z, m]; st.B, st.c = H, i
LL, J64, J128, MASK33 = 288, 296, 304, 312            # the boundary's constants: L = 1 + 2^25 K, J = gh1 - g0b K (times 64, 128)
def group(n, sched):
    """sched: {step: [instruction lists]} run after that step, in order"""
    for s in range(n):
        step()
        for l in sched.get(s, []): e(*l)
newton = lambda fr, x, t: [[f"lea {x}, [{fr}+{fr}*2]", f"xor {x}, 2"]] + [[f"mov {t}, {fr}", f"imul {t}, {x}", f"neg {t}", f"add {t}, 2", f"imul {x}, {t}"] for _ in range(3)]
XL = lambda j, lane: f"QWORD PTR [rsp+{XV + 32 * j + 8 * lane}]"
def side1():
    # f0 in r12 from the boundary; fi = 1/f0; then fh, gh = (f, g) >> 26 from the limbs 0..3 the update wrote (pieces 2..5),
    # and gamma = gh - g0 fi fh
    s = newton("r12", "r13", "r14") + [[f"mov {f(FI)}, r13"]]
    lows = []
    for lane, dst in ((0, FH), (1, GH)):
        lows += [[f"mov r14, {XL(1, lane)}", "shl r14, 30", f"or r14, {XL(0, lane)}", f"mov rax, {XL(2, lane)}", "mov rdx, rax", "shl rdx, 60", "or r14, rdx"],
                 ["shr rax, 4", f"mov rdx, {XL(3, lane)}", "shl rdx, 26", "or rax, rdx", "shrd r14, rax, 26", f"mov {f(dst)}, r14"]]
    gam = [[f"mov r14, {f(G0)}", "imul r14, r13", f"imul r14, {f(FH)}"], [f"mov r12, {f(GH)}", "sub r12, r14", "and r12d, 0x1ffffff"],
           ["shl r12, 6", f"mov {f(GAM64)}, r12", "add r12, r12", f"mov {f(GAM128)}, r12"]]
    return s, lows, gam
def handover():
    B = st.B; nb = st.F[0]
    e("mov r12, 0x100000000", "lea r13, [r9+r12]", "sar r13, 33", f"lea r14, [{B}+r12*2]", "sar r14, 34",
      f"mov {f(AOLD)}, r9", f"mov {f(BOLD)}, {B}",
      "mov r15, r13", f"imul r15, {f(GAM64)}", "add r15, r9", "and r15d, 0x7fffffc0",
      "mov r12, r14", f"imul r12, {f(GAM128)}", f"add r12, {B}", "and r12d, 0xffffff80",
      "mov r9, r15", f"mov {nb}, r12", f"bts {nb}, 60", "shr r15, 6", "shr r12, 7", f"mov {f(G0B)}, r12")
    st.F = st.F[1:] + [B]; st.B = nb
def side2():
    sc = [[f"mov {f(V1)}, r13"], [f"mov {f(R1)}, r14"],
          [f"imul r13, {f(G0)}", f"mov r12, {f(AOLD)}", "and r12, -64", "shl r12, 20", "sub r12, r13"], [f"imul r12, {f(FI)}", "movsxd r12, r12d", f"mov {f(U1)}, r12"],
          [f"imul r14, {f(G0)}", f"mov r12, {f(BOLD)}", "and r12, -128", "shl r12, 19", "sub r12, r14"], [f"imul r12, {f(FI)}", "movsxd r12, r12d", f"mov {f(Q1)}, r12"]]
    sc += newton("r15", "r13", "r14") + [[f"mov {f(FIB)}, r13"]]
    # f after the first group = f1 + u1 fh + v1 gh (mod 2^64), fh1 = that >> 25; K = fib fh1; L = 1 + 2^25 K; J = gh1 - g0b K
    sc += [[f"mov r12, {f(AOLD)}", "sar r12, 6", f"mov r14, {f(V1)}", "shl r14, 27", "sub r12, r14"],
           [f"mov r14, {f(U1)}", f"imul r14, {f(FH)}", "add r12, r14", f"mov r14, {f(V1)}", f"imul r14, {f(GH)}", "add r12, r14", "sar r12, 25"],
           ["imul r12, r13", "mov r14, r12", "shl r14, 25", "inc r14", f"mov {f(LL)}, r14", f"mov r14, {f(G0B)}", "imul r14, r12"],
           [f"mov r15, {f(BOLD)}", "sar r15, 7", f"mov rax, {f(R1)}", "shl rax, 27", "sub r15, rax"],
           [f"mov rax, {f(Q1)}", f"imul rax, {f(FH)}", "add r15, rax", f"mov rax, {f(R1)}", f"imul rax, {f(GH)}", "add r15, rax", "sar r15, 25"],
           ["sub r15, r14", "shl r15, 6", f"mov {f(J64)}, r15", "add r15, r15", f"mov {f(J128)}, r15"]]
    return sc
def boundary():
    B, c = st.B, st.c
    if os.environ.get('CMEM'): e(f"mov {f(CSAVE)}, {c}")
    elif c != "rbp": e(f"mov rbp, {c}")
    e("mov r12, 0x200000000", "lea r13, [r9+r12]", "sar r13, 34", f"lea r14, [{B}+r12*2]", "sar r14, 35",   # v2, r2
      "mov r15, r9", f"mov rax, {B}")
    # the next A = 64 (f2 + u2 fh1 + v2 gh1 mod 2^26) = A L + 64 v2 J mod 2^32; B likewise mod 2^33, with its marker
    e("and r9, -64", f"imul r9, {f(LL)}", "mov rdx, r13", f"imul rdx, {f(J64)}", "add r9, rdx", "mov r9d, r9d",
      "mov rbx, rax", "and rbx, -128", f"imul rbx, {f(LL)}", "mov rdx, r14", f"imul rdx, {f(J128)}", "add rbx, rdx", *(["shl rbx, 31", "shr rbx, 31"] if os.environ.get('SHL') else [f"and rbx, {f(MASK33)}"]), "bts rbx, 60",
      "mov r12, r9", "shr r12, 6", "mov rdx, rbx", "shr rdx, 7", "and edx, 0x3ffffff", f"mov {f(G0)}, rdx", *([f"mov rbp, {f(CSAVE)}"] if os.environ.get('CMEM') else []))
    # off the critical path: u2, q2, the matrix M = M2 M1 for the update
    e("mov rcx, r13", f"imul rcx, {f(G0B)}", "and r15, -64", "shl r15, 19", "sub r15, rcx", f"imul r15, {f(FIB)}", "movsxd r15, r15d",
      "mov rcx, r14", f"imul rcx, {f(G0B)}", "and rax, -128", "shl rax, 18", "sub rax, rcx", f"imul rax, {f(FIB)}", "movsxd rax, eax")
    def n(dst, u, v, P_, Q_): e(f"mov {dst}, {u}", f"imul {dst}, {f(P_)}", f"mov r8, {v}", f"imul r8, {f(Q_)}", f"add {dst}, r8")
    n("rcx", "r15", "r13", U1, Q1); n("rsi", "r15", "r13", V1, R1); n("rdi", "rax", "r14", U1, Q1); n("r11", "rax", "r14", V1, R1)
    # [u r u r] and [v q v q] built in registers (a store of quadwords would not forward to a load of 256 bits)
    for k, ((a_, b_), (lo, hi)) in enumerate(((("rcx", "r11"), (LO0, HI0)), (("rsi", "rdi"), (LO1, HI1)))):
        e(f"vmovq xmm{P}, {a_}", f"vpinsrq xmm{P}, xmm{P}, {b_}, 1", f"vinserti128 {y(P)}, {y(P)}, xmm{P}, 1",
          f"vpsllq {y(lo)}, {y(P)}, 9", f"vpand {y(lo)}, {y(lo)}, {y(MASK)}", f"vpsrlq {y(hi)}, {y(P)}, 21")
    reset()
# the schedule of a pass. PIECES1: steps of group 1 after which pieces 0.. go; the rest spread over the remaining steps
P1 = [int(x) for x in os.environ.get('PIECES1', '1,4,7,10,13,16').split(',')]
LOWAT = int(os.environ.get('LOWAT', 17))
rest = list(range(len(P1), NP))
REST = os.environ.get('REST')
if REST: rat = [int(x) for x in REST.split(',')]
else:
    lo_, hi_ = LOWAT + 1, 51
    rat = [lo_ + (hi_ - lo_) * i // len(rest) for i in range(len(rest))]
noupd = os.environ.get('NOUPD')
def pc(p): return [] if noupd else piece(p)
g1, g2 = {}, {}
for p, s in zip(range(len(P1)), P1): g1.setdefault(s, []).append(pc(p))
s1, lows, gam = side1()
NOSIDE = os.environ.get('NOSIDE', '')   # timing only: 1 drops group 1's side work, 2 group 2's (wrong results)
for k, l in enumerate(s1 if '1' not in NOSIDE else []): g1.setdefault(k, []).append(l)
for k, l in enumerate(lows + gam if '1' not in NOSIDE else []): g1.setdefault(LOWAT + k, []).append(l)
assert LOWAT + len(lows + gam) <= 26 and max(P1) < LOWAT
for p, s in zip(rest, rat): (g1 if s < 26 else g2).setdefault(s if s < 26 else s - 26, []).append(pc(p))
for k, l in enumerate(side2() if '2' not in NOSIDE else []): g2.setdefault(k, []).append(l)
# ---------------------------------------------------------------- the passes
pre = out; out = []
e(".p2align 5", "20:")
group(26, g1); handover()
B21, C21 = st.B, st.c
e("21:")
group(25, g2)
for _ in range(int(os.environ.get('EXTRA', 0))): step()   # EXTRA: timing only, wrong results
e(*['nop'] * int(os.environ.get('NOPS', 0)))
boundary()
e(f"sub QWORD PTR [rsp+{CNT}], 1", "jne 20b")
loop = out; out = pre
if ENTRY:
    # the first pass begins at its second group, as if its first group had run no steps (M1 = 2^26 I): 25 + 17 x 51 steps
    k = min(p for p, s_ in zip(rest, rat) if s_ >= 26)
    assert all(s_ >= 26 for p, s_ in zip(rest, rat) if p >= k) and k >= 3
    e(f"mov rax, {W(880)}", f"mov rdx, {W(928)}", "mov r12, rax", "and r12d, 0x3ffffff")
    for l in newton("r12", "r13", "r14"): e(*l)
    e(f"mov {f(FI)}, r13", "mov r14, r12", "shl r14, 6", f"mov {f(AOLD)}, r14",
      "mov r14, rdx", "and r14d, 0x3ffffff", f"mov {f(G0)}, r14", "shl r14, 7", "bts r14, 60", f"mov {f(BOLD)}, r14",
      "mov r14, rax", f"mov rcx, {W(888)}", "shrd r14, rcx, 26", f"mov {f(FH)}, r14",
      "mov r14, rdx", f"mov rcx, {W(936)}", "shrd r14, rcx, 26", f"mov {f(GH)}, r14",
      "mov r15, rax", "and r15d, 0x1ffffff", "mov r9, r15", "shl r9, 6",
      "mov r14, rdx", "and r14d, 0x1ffffff", f"mov {f(G0B)}, r14", "shl r14, 7", "bts r14, 60", f"mov {B21}, r14",
      f"xor {d32(C21)}, {d32(C21)}", "xor r13d, r13d", "mov r14d, 0x4000000", "xor r10d, r10d")
    # the pieces before k ran under the identity: their state
    e(f"vpxor {y(T0)}, {y(T0)}, {y(T0)}", f"vpxor {y(T1)}, {y(T1)}, {y(T1)}",
      f"vmovdqa {y(P)}, {Y(XV + 32 * (k - 2))}", f"vpsllq {y(P)}, {y(P)}, 30", f"vpaddq {y(P)}, {y(P)}, {Y(XV + 32 * (k - 3))}",
      f"vpaddq {y(SUM)}, {y(P)}, {Y(BIASV)}",
      f"vmovdqa {y(P)}, {Y(XV + 32 * (k - 1))}", f"vpsllq {y(P)}, {y(P)}, 30", f"vpaddq {y(NXT)}, {y(P)}, {Y(NEXTB)}",
      "jmp 21f")
out += loop
R2 = 11   # the result is x^-1 start 2^-75 whatever the number of steps: f start = d x (mod m) holds throughout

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
        e(f"movsxd rax, DWORD PTR [rsp+{XV + 32 * j + 16}]" if j == N - 1 else f"mov rax, {DL(j)}")
        if sh > 0: e(f"shl rax, {sh}")
        elif sh < 0: e(("sar" if j == N - 1 else "shr") + f" rax, {-sh}")
        e(f"or {w[i]}, rax")
e(f"mov rdi, {f(WS)}")
# ---------------------------------------------------------------- f d, +32 m, REDC by 2^64 and 2^11 (mul), subtract
e(f"mov rcx, {f(XV)}", "shr ecx, 1", "and ecx, 1", "mov rdx, rcx", "neg rdx")
for r in w[:7]: e(f"xor {r}, rdx")
e(f"add r8, rcx"); [e(f"adc {r}, 0") for r in w[1:7]]
mr = ["rax", "rbx", "rcx", "rdx", "rsi", "rbp", "r15"]
e(f"mov rax, {W(880)}", "shl rax, 5")
for i in range(1, 6): e(f"mov {mr[i]}, {W(880 + 8 * i)}", f"mov r15, {W(880 + 8 * i - 8)}", f"shld {mr[i]}, r15, 5")
e(f"mov r15, {W(920)}", "shr r15, 59")
e("add r8, rax"); [e(f"adc {w[i]}, {mr[i]}") for i in range(1, 7)]
def redc(lo, bits):
    e(f"mov rsi, {w[lo]}", f"imul rsi, {W(4048)}")
    if bits: e(f"shl rsi, {64 - bits}", f"shr rsi, {64 - bits}")
    e("xor ebx, ebx")
    for i in range(6):
        e(f"mov rax, {W(880 + 8 * i)}", "mul rsi", "add rax, rbx", "adc rdx, 0", f"add {w[lo + i]}, rax", "adc rdx, 0", "mov rbx, rdx")
    e(f"add {w[lo + 6]}, rbx")
    if lo + 7 < 8: e(f"adc {w[lo + 7]}, 0")
e("xor r15d, r15d"); redc(0, None); redc(1, R2)
for i in range(1, 7): e(f"shrd {w[i]}, {w[i + 1]}, {R2}")
e(f"shr r15, {R2}")
for i, r in enumerate(["rax", "rbx", "rcx", "rdx", "rsi", "rbp"]): e(f"mov {r}, {w[i + 1]}", (f"sub" if i == 0 else "sbb") + f" {r}, {W(880 + 8 * i)}")
e("sbb r15, 0")
for i, r in enumerate(["rax", "rbx", "rcx", "rdx", "rsi", "rbp"]): e(f"cmovc {r}, {w[i + 1]}", f"mov {W(1456 + 8 * i)}, {r}")
for k in range(10): e(f"vmovdqu ymm{6 + k}, {Y(YSAVE + 32 * k)}")
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {r}, {f(GSAVE + 8 * k)}")
e(f"mov rsp, {f(OLDSP)}", "ret")
print(".intel_syntax noprefix\n.text\n.globl inv52\ninv52:\n" + "\n".join(out))
