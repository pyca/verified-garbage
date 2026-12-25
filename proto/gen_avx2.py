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
# constants
e("mov rax, 0x4000000000000000", "mov rcx, 0x3fffffff00000000", "mov edx, 0x3fffffff", "xor esi, esi",
  f"mov r8, {W(4048)}", "and r8, rdx")
for l in range(4):
    e(f"mov {f(BIASV + 8 * l)}, rax", f"mov {f(NEXTB + 8 * l)}, rcx", f"mov {f(MASKV + 8 * l)}, rdx",
      f"mov {f(MASKDE + 8 * l)}, {'rdx' if l >= 2 else 'rsi'}", f"mov {f(INVDE + 8 * l)}, {'r8' if l >= 2 else 'rsi'}")
# limbs of m (into MV, every lane, and lane f), x (lane g), 0 (lane d), start (lane e)
def limbs(base, store):
    for j in range(N):
        at = 30 * j; i, s = at >> 6, at & 63
        e(f"mov rax, {W(base + 8 * i)}")
        if s and i + 1 < 6: e(f"mov rcx, {W(base + 8 * i + 8)}", f"shrd rax, rcx, {s}")
        elif s: e(f"shr rax, {s}")
        e("and rax, rdx"); store(j)
limbs(880, lambda j: e(*[f"mov {f(MV + 32 * j + 8 * l)}, rax" for l in range(4)], f"mov {f(XV + 32 * j)}, rax"))
limbs(928, lambda j: e(f"mov {f(XV + 32 * j + 8)}, rax", f"mov {f(XV + 32 * j + 16)}, rsi"))
limbs(1504, lambda j: e(f"mov {f(XV + 32 * j + 24)}, rax"))
e(f"vmovdqa {y(MASK)}, {Y(MASKV)}")
# the identity, scaled to 2^60: lo = 0, hi = 2^30 on the diagonal
e(f"vpxor {y(LO0)}, {y(LO0)}, {y(LO0)}", f"vpxor {y(LO1)}, {y(LO1)}, {y(LO1)}", f"vpxor {y(HI1)}, {y(HI1)}, {y(HI1)}",
  "mov eax, 0x40000000", f"vmovq xmm{HI0}, rax", f"vpbroadcastq {y(HI0)}, xmm{HI0}")
# first low words, as gen.py
e(f"mov r9, {W(880)}", "mov r12, r9", "and r12d, 0x3ffffff", "mov rax, r9", "shr rax, 26", f"mov {f(FH)}, rax",
  "shl r9, 38", "shr r9, 32",
  f"mov rbx, {W(928)}", "mov eax, ebx", "and eax, 0x3ffffff", f"mov {f(G0)}, rax", "mov rax, rbx", "shr rax, 26", f"mov {f(GH)}, rax",
  "shl rbx, 38", "shr rbx, 31", "bts rbx, 60", "xor ebp, ebp", "xor r10d, r10d")
# ---------------------------------------------------------------- the update: piece p of 0..13
def piece(p):
    s = []
    if p == 0: s.append(f"vmovdqa {y(SUM)}, {Y(BIASV)}")
    else: s += [f"vpsrlq {y(SUM)}, {y(SUM)}, 30", f"vpaddq {y(SUM)}, {y(SUM)}, {y(NXT)}"]
    if p < N:
        s += [f"vmovdqa {y(XX)}, {Y(XV + 32 * p)}", f"vpshufd {y(YY)}, {y(XX)}, 0x4e",
              f"vpmuldq {y(P)}, {y(XX)}, {y(LO0)}", f"vpmuldq {y(Q)}, {y(YY)}, {y(LO1)}",
              f"vpaddq {y(SUM)}, {y(SUM)}, {y(P)}", f"vpaddq {y(SUM)}, {y(SUM)}, {y(Q)}",
              f"vpmuldq {y(NXT)}, {y(XX)}, {y(HI0)}", f"vpmuldq {y(Q)}, {y(YY)}, {y(HI1)}",
              f"vpaddq {y(NXT)}, {y(NXT)}, {y(Q)}", f"vpaddq {y(NXT)}, {y(NXT)}, {Y(NEXTB)}"]
        if p: s += [f"vpmuldq {y(P)}, {y(T0)}, {Y(MV + 32 * p)}", f"vpaddq {y(SUM)}, {y(SUM)}, {y(P)}"]
    if p > 1: s += [f"vpmuldq {y(P)}, {y(T1)}, {Y(MV + 32 * (p - 1))}", f"vpaddq {y(SUM)}, {y(SUM)}, {y(P)}"]
    if p < 2:
        t = T0 if p == 0 else T1
        s += [f"vpmuludq {y(t)}, {y(SUM)}, {Y(INVDE)}", f"vpand {y(t)}, {y(t)}, {Y(MASKDE)}",
              f"vpmuldq {y(P)}, {y(t)}, {Y(MV)}", f"vpaddq {y(SUM)}, {y(SUM)}, {y(P)}"]
    else:
        s += [f"vpand {y(P)}, {y(SUM)}, {y(MASK)}", f"vmovdqa {Y(XV + 32 * (p - 2))}, {y(P)}"]
    if p == N:
        s += [f"vpsrlq {y(P)}, {y(SUM)}, 30", f"vmovdqa {Y(XV + 32 * (N - 1))}, {y(P)}"]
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
def group(n, side, pieces):
    side = list(side)
    for s in range(n):
        step()
        if side: e(*side.pop(0))
        for p in pieces.get(s, []):
            if not os.environ.get('NOUPD'): e(*piece(p))   # NOUPD: timing only, wrong results
    assert not side
newton = lambda fr, x, t: [[f"lea {x}, [{fr}+{fr}*2]", f"xor {x}, 2"]] + [[f"mov {t}, {fr}", f"imul {t}, {x}", f"neg {t}", f"add {t}, 2", f"imul {x}, {t}"] for _ in range(3)]
def side1():
    return newton("r12", "r13", "r14") + [[f"mov {f(FI)}, r13"],
        [f"mov r14, {f(G0)}", "imul r14, r13", f"imul r14, {f(FH)}"], [f"mov r12, {f(GH)}", "sub r12, r14", "and r12d, 0x1ffffff"],
        ["shl r12, 6", f"mov {f(GAM64)}, r12", "add r12, r12", f"mov {f(GAM128)}, r12"]]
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
    return sc + newton("r15", "r13", "r14") + [[f"mov {f(FIB)}, r13"]]
def boundary():
    B, c = st.B, st.c
    e(f"mov {f(CSAVE)}, {c}")
    e("mov r12, 0x200000000", "lea r13, [r9+r12]", "sar r13, 34", f"lea r14, [{B}+r12*2]", "sar r14, 35",
      f"mov r15, r13", f"imul r15, {f(G0B)}", "and r9, -64", "shl r9, 19", "sub r9, r15", f"imul r9, {f(FIB)}", "movsxd r9, r9d",
      f"mov r15, r14", f"imul r15, {f(G0B)}", f"and {B}, -128", f"shl {B}, 18", f"sub {B}, r15", f"imul {B}, {f(FIB)}", f"movsxd rax, {d32(B)}")
    def n(dst, u, v, P_, Q_): e(f"mov {dst}, {u}", f"imul {dst}, {f(P_)}", f"mov r8, {v}", f"imul r8, {f(Q_)}", f"add {dst}, r8")
    n("r12", "r9", "r13", U1, Q1); n("r15", "r9", "r13", V1, R1); n("rcx", "rax", "r14", U1, Q1); n("rsi", "rax", "r14", V1, R1)
    # the next update's matrix: [u r u r], [v q v q], scaled to 2^60 and split
    for o, r in ((0, "r12"), (8, "rsi"), (16, "r12"), (24, "rsi"), (32, "r15"), (40, "rcx"), (48, "r15"), (56, "rcx")):
        e(f"mov QWORD PTR [rsp+{MAT + o}], {r}")
    for k, (lo, hi) in enumerate(((LO0, HI0), (LO1, HI1))):
        e(f"vmovdqa {y(P)}, {Y(MAT + 32 * k)}", f"vpsllq {y(lo)}, {y(P)}, 9", f"vpand {y(lo)}, {y(lo)}, {y(MASK)}", f"vpsrlq {y(hi)}, {y(P)}, 21")
    e("mov r8, 0x8000000000000", "add r12, r8", "add r15, r8", "add rcx, r8", "add rsi, r8")
    # f and g mod 2^115 in two words, from their limbs 0..3; then the low 64 bits of (a f + b g) >> 51 by biased products
    def words(lane, w0, w1, t):
        L = lambda j: f"QWORD PTR [rsp+{XV + 32 * j + 8 * lane}]"
        e(f"mov {w0}, {L(1)}", f"shl {w0}, 30", f"or {w0}, {L(0)}", f"mov {w1}, {L(2)}", f"mov {t}, {w1}", f"shl {t}, 60", f"or {w0}, {t}",
          f"shr {w1}, 4", f"mov {t}, {L(3)}", f"shl {t}, 26", f"or {w1}, {t}")
    words(0, "rbx", "rbp", "r9"); words(1, "rdi", "r11", "r9")
    e("mov r14, rbx", "add r14, rdi", f"mov {f(CSAVE + 8)}, r14")      # f0 + g0
    def low(p, q, dst):
        e("mov rax, rbx", f"mul {p}", f"mov {dst}, rax", "mov r9, rdx", "mov r14, rbp", f"imul r14, {p}", "add r9, r14",
          "mov rax, rdi", f"mul {q}", "mov r13, rax", "mov rax, rdx", "mov r14, r11", f"imul r14, {q}", "add rax, r14",
          f"add {dst}, r13", "adc r9, rax", f"shrd {dst}, r9, 51", f"sub {dst}, {f(CSAVE + 8)}")
    low("r12", "r15", "r10"); low("rcx", "rsi", "r8")
    e("mov r13, r10", "xor r10d, r10d")
    e("mov r9, r13", "shl r9, 38", "shr r9, 32", "mov r12d, r13d", "and r12d, 0x3ffffff", "shr r13, 26", f"mov {f(FH)}, r13",
      "mov eax, r8d", "and eax, 0x3ffffff", f"mov {f(G0)}, rax", "mov rax, r8", "shr rax, 26", f"mov {f(GH)}, rax",
      "mov rbx, r8", "shl rbx, 38", "shr rbx, 31", "bts rbx, 60", f"mov rbp, {f(CSAVE)}")
    reset()
# pieces over the 51 steps: piece p after step p * 51 // 14 (group 1: 0..25, group 2: 26..50)
if SPREAD == 'even': at = [p * 51 // NP for p in range(NP)]
else: at = [int(x) for x in SPREAD.split(',')]
g1 = {}; g2 = {}
for p, s in enumerate(at): (g1 if s < 26 else g2).setdefault(s if s < 26 else s - 26, []).append(p)
# ---------------------------------------------------------------- the passes
e(".p2align 5", "20:")
group(26, side1(), g1); handover(); group(25, side2(), g2); boundary()
e(f"sub QWORD PTR [rsp+{CNT}], 1", "jne 20b")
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
def redc(lo, q_and):
    e(f"mov rsi, {w[lo]}", f"imul rsi, {W(4048)}")
    if q_and: e(f"and esi, {q_and}")
    e("xor ebx, ebx")
    for i in range(6):
        e(f"mov rax, {W(880 + 8 * i)}", "mul rsi", "add rax, rbx", "adc rdx, 0", f"add {w[lo + i]}, rax", "adc rdx, 0", "mov rbx, rdx")
    e(f"add {w[lo + 6]}, rbx")
    if lo + 7 < 8: e(f"adc {w[lo + 7]}, 0")
e("xor r15d, r15d"); redc(0, None); redc(1, "0x7ff")
for i in range(1, 7): e(f"shrd {w[i]}, {w[i + 1]}, 11")
e("shr r15, 11")
for i, r in enumerate(["rax", "rbx", "rcx", "rdx", "rsi", "rbp"]): e(f"mov {r}, {w[i + 1]}", (f"sub" if i == 0 else "sbb") + f" {r}, {W(880 + 8 * i)}")
e("sbb r15, 0")
for i, r in enumerate(["rax", "rbx", "rcx", "rdx", "rsi", "rbp"]): e(f"cmovc {r}, {w[i + 1]}", f"mov {W(1456 + 8 * i)}, {r}")
for k in range(10): e(f"vmovdqu ymm{6 + k}, {Y(YSAVE + 32 * k)}")
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {r}, {f(GSAVE + 8 * k)}")
e(f"mov rsp, {f(OLDSP)}", "ret")
print(".intel_syntax noprefix\n.text\n.globl inv52\ninv52:\n" + "\n".join(out))
