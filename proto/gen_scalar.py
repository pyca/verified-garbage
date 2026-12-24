# gen_scalar.py: bench/ only. The inversion of inv52.c / gen.py (DOIT steps, 18 passes of 26 + 25), with the per-pass
# update of (f, g, d, e) in scalar 64-bit words instead of AVX-512 IFMA lanes.
#   MUL=mulx (default): BMI2 + ADX (mulx, adcx, adox), as vg's ADX variant.
#   MUL=mul: baseline x86-64 (mul, imul, add, adc).
# ABI as vg_inv6: rdi = ws; m at 880, x at 928, start at 1504, -1/m mod 2^64 at 4048, result at 1456; callee-saved kept.
#
# f, g, d, e are 7-word two's complement integers. A pass's matrix M = (u v; q r), |u| + |v| <= 2^51, is stored biased,
# a = u + 2^51 in [0, 2^52], so that every product is unsigned (mod 2^448), and
#   f' = (a f + b g) >> 51 - f - g,   d' = (a d + b e + t m) >> 51 - d - e,   t = (a d + b e) (-1/m) mod 2^51 in [0, 2^51).
# |d| < (passes + 1) m < 2^389. The update of the previous pass's matrix runs among this pass's steps; the steps need
# only the low 64 bits of the next f and g, which the boundary computes from the low 128 bits and the new matrix.
import os
MUL = os.environ.get('MUL', 'mulx')
PASSES = int(os.environ.get('PASSES', 18)); assert PASSES % 2 == 0
# where the four pieces of the update go: (group, step) for f', g', d', e'
PLACE = [tuple(map(int, p.split(':'))) for p in os.environ.get('PLACE', '1:8,1:13,1:18,1:23').split(',')]
out = []
def e(*ls): out.extend(ls)
def d32(r): return r + 'd' if r[1:].isdigit() else 'e' + r[1:]
OLDSP, GSAVE, WS, MINV, CNT, CSAVE = 0, 8, 56, 64, 72, 80
G0, FH, GH, FI, GAM64, GAM128, G0B, FIB, U1, Q1, V1, R1, AOLD, BOLD = range(96, 208, 8)
MAT = 208; MW = 240; BUF = (320, 576); FRAME = 832
FO, GO, DO, EO = 0, 56, 112, 168
def f(o): return f"QWORD PTR [rsp+{o}]"
W = lambda off: f"QWORD PTR [rdi+{off}]"
POOL = ["rbx", "rbp", "rcx", "r11", "rsi", "r8", "rdi"]   # the steps' registers (B, c and 5 temps); r9 = A, r10 = 0
# ---------------------------------------------------------------- prologue
e("mov rax, rsp", "and rsp, -64", f"sub rsp, {FRAME}", f"mov {f(OLDSP)}, rax", f"mov {f(WS)}, rdi")
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {f(GSAVE + 8 * k)}, {r}")
e(f"mov rax, {W(4048)}", f"mov {f(MINV)}, rax", f"mov QWORD PTR [rsp+{CNT}], {PASSES // 2}")
for i in range(6): e(f"mov rax, {W(880 + 8 * i)}", f"mov {f(MW + 8 * i)}, rax", f"mov {f(BUF[0] + FO + 8 * i)}, rax")
for i in range(6): e(f"mov rax, {W(928 + 8 * i)}", f"mov {f(BUF[0] + GO + 8 * i)}, rax")
for i in range(6): e(f"mov rax, {W(1504 + 8 * i)}", f"mov {f(BUF[0] + EO + 8 * i)}, rax")
e("xor eax, eax")
for i in range(7): e(f"mov {f(BUF[0] + DO + 8 * i)}, rax")
for o in (FO, GO, EO): e(f"mov {f(BUF[0] + o + 48)}, rax")
e("mov rax, 0x10000000000000", "mov rcx, 0x8000000000000")   # the identity: u = r = 2^51, v = q = 0, biased
for o, r in ((0, "rax"), (8, "rcx"), (16, "rcx"), (24, "rax")): e(f"mov QWORD PTR [rsp+{MAT + o}], {r}")
# first low words, as gen.py
e(f"mov r9, {W(880)}", "mov r12, r9", "and r12d, 0x3ffffff", "mov rax, r9", "shr rax, 26", f"mov {f(FH)}, rax",
  "shl r9, 38", "shr r9, 32",
  f"mov rbx, {W(928)}", "mov eax, ebx", "and eax, 0x3ffffff", f"mov {f(G0)}, rax", "mov rax, rbx", "shr rax, 26", f"mov {f(GH)}, rax",
  "shl rbx, 38", "shr rbx, 31", "bts rbx, 60", "xor ebp, ebp", "xor r10d, r10d")
# ---------------------------------------------------------------- the update, one output per piece
def piece(cur, nxt, which, regs):
    """which: 0 f', 1 g', 2 d', 3 e'. regs: 9 registers besides rdx (and rax for MUL=mul)."""
    mont = which >= 2
    X, Y = (cur + FO, cur + GO) if not mont else (cur + DO, cur + EO)
    a, b = (MAT, MAT + 8) if which % 2 == 0 else (MAT + 16, MAT + 24)
    O = nxt + [FO, GO, DO, EO][which]
    A, l, h = regs[:7], regs[7], regs[8]
    s = []
    if MUL == 'mulx':
        s += [f"mov rdx, {f(a)}", f"mulx {A[1]}, {A[0]}, {f(X)}"]
        for j in range(1, 6): s += [f"mulx {A[j + 1]}, {l}, {f(X + 8 * j)}", ("add" if j == 1 else "adc") + f" {A[j]}, {l}"]
        s += [f"mulx {h}, {l}, {f(X + 48)}", f"adc {A[6]}, {l}"]
        def row(c, Z, n, top):
            r = [f"mov rdx, {c}", f"xor {l}, {l}"]
            for j in range(n): r += [f"mulx {h}, {l}, {f(Z + 8 * j)}", f"adcx {A[j]}, {l}", f"adox {A[j + 1]}, {h}"]
            r += [f"mulx {h}, {l}, {f(Z + 48)}", f"adcx {A[6]}, {l}"] if top else [f"adc {A[6]}, 0"]
            return r
        s += row(f(b), Y, 6, True)
        if mont:
            s += [f"mov {h}, {A[0]}", f"imul {h}, {f(MINV)}", f"shl {h}, 13", f"shr {h}, 13"]
            s += row(h, MW, 6, False)
    else:
        # baseline: mul (rax, rdx) and add/adc; a carry word in h
        s += [f"mov rax, {f(X)}", f"mul {f(a)}", f"mov {A[0]}, rax", f"mov {A[1]}, rdx"]
        for j in range(1, 6): s += [f"mov rax, {f(X + 8 * j)}", f"mul {f(a)}", f"add {A[j]}, rax", "adc rdx, 0", f"mov {A[j + 1]}, rdx"]
        s += [f"mov rax, {f(X + 48)}", f"imul rax, {f(a)}", f"add {A[6]}, rax"]
        def row(c, Z, top):
            r = []
            for j in range(6):
                r += [f"mov rax, {f(Z + 8 * j)}", f"mul {c}", f"add {A[j]}, rax", "adc rdx, 0"]
                r += ([f"mov {l}, rdx"] if j == 0 else [f"add {A[j]}, {l}", "adc rdx, 0", f"mov {l}, rdx"])
            r += [f"add {A[6]}, {l}"]
            if top: r += [f"mov rax, {f(Z + 48)}", f"imul rax, {c}", f"add {A[6]}, rax"]
            return r
        s += row(f(b), Y, True)
        if mont:
            s += [f"mov {h}, {A[0]}", f"imul {h}, {f(MINV)}", f"shl {h}, 13", f"shr {h}, 13"]
            s += row(h, MW, False)
    for j in range(6): s.append(f"shrd {A[j]}, {A[j + 1]}, 51")
    s.append(f"sar {A[6]}, 51")
    for Z in (X, Y):
        for j in range(7): s.append(("sub" if j == 0 else "sbb") + f" {A[j]}, {f(Z + 8 * j)}")
    for j in range(7): s.append(f"mov {f(O + 8 * j)}, {A[j]}")
    return s
# ---------------------------------------------------------------- steps with a register rotation
class St: pass
st = St()
def reset(): st.B, st.c, st.F = "rbx", "rbp", ["rcx", "r11", "rsi", "r8", "rdi"]
reset()
def step():
    T, H, z, i, m = st.F
    # gen.py's DOIT step (only instructions on Intel's DOIT list), registers renamed
    e(f"mov {T}, r9", f"test {st.B}, 128", f"cmovz {T}, r10", f"mov {H}, {st.B}", f"sar {H}, 1", f"mov {z}, {st.c}", f"sar {z}, 63",
      f"lea {i}, [{st.c}+1]", f"mov {m}, {st.c}", f"neg {m}", f"cmp {z}, {T}", f"cmovc r9, {H}", f"cmovc {i}, {m}", f"xor {T}, {z}", f"sub {H}, {T}")
    st.F = [st.B, st.c, T, z, m]; st.B, st.c = H, i
def piece_regs():
    regs = st.F + (["r12", "r13", "r14", "r15"] if MUL == 'mulx' else ["r12", "r13", "r14", "r15"])
    if MUL == 'mulx': regs = regs[:5] + ["rax"] + regs[5:]
    return regs
def group(n, side, pieces):
    """side: list of instruction groups, one after each of the first steps; pieces: {step: [callable(regs)]}"""
    side = list(side)
    for s in range(n):
        step()
        if side: e(*side.pop(0))
        for p in pieces.get(s, []):
            assert not side, "a piece among the side work's live registers"
            e(*p(piece_regs()))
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
    # as gen.py, but M itself (u1, v1, q1, r1), not -2 M
    sc = [[f"mov {f(V1)}, r13"], [f"mov {f(R1)}, r14"],
          [f"imul r13, {f(G0)}", f"mov r12, {f(AOLD)}", "and r12, -64", "shl r12, 20", "sub r12, r13"], [f"imul r12, {f(FI)}", "movsxd r12, r12d", f"mov {f(U1)}, r12"],
          [f"imul r14, {f(G0)}", f"mov r12, {f(BOLD)}", "and r12, -128", "shl r12, 19", "sub r12, r14"], [f"imul r12, {f(FI)}", "movsxd r12, r12d", f"mov {f(Q1)}, r12"]]
    return sc + newton("r15", "r13", "r14") + [[f"mov {f(FIB)}, r13"]]
def boundary(nxt):
    B, c = st.B, st.c
    e(f"mov {f(CSAVE)}, {c}")
    e("mov r12, 0x200000000", "lea r13, [r9+r12]", "sar r13, 34", f"lea r14, [{B}+r12*2]", "sar r14, 35",
      f"mov r15, r13", f"imul r15, {f(G0B)}", "and r9, -64", "shl r9, 19", "sub r9, r15", f"imul r9, {f(FIB)}", "movsxd r9, r9d",
      f"mov r15, r14", f"imul r15, {f(G0B)}", f"and {B}, -128", f"shl {B}, 18", f"sub {B}, r15", f"imul {B}, {f(FIB)}", f"movsxd rax, {d32(B)}")
    def n(dst, u, v, P, Q): e(f"mov {dst}, {u}", f"imul {dst}, {f(P)}", f"mov r8, {v}", f"imul r8, {f(Q)}", f"add {dst}, r8")
    n("r12", "r9", "r13", U1, Q1); n("r15", "r9", "r13", V1, R1); n("rcx", "rax", "r14", U1, Q1); n("rsi", "rax", "r14", V1, R1)
    e("mov r8, 0x8000000000000", "add r12, r8", "add r15, r8", "add rcx, r8", "add rsi, r8")
    for o, r in ((0, "r12"), (8, "r15"), (16, "rcx"), (24, "rsi")): e(f"mov QWORD PTR [rsp+{MAT + o}], {r}")
    F, G = nxt + FO, nxt + GO
    def low(p, q, dst):   # low 64 bits of (p f + q g) >> 51 - f - g, from the low 128 bits of f and g
        if MUL == 'mulx':
            e(f"mov rdx, {p}", f"mulx r9, {dst}, {f(F)}", f"mov r14, {f(F + 8)}", "imul r14, rdx", "add r9, r14",
              f"mov rdx, {q}", f"mulx rax, r11, {f(G)}", f"mov r14, {f(G + 8)}", "imul r14, rdx", "add rax, r14")
        else:
            e(f"mov rax, {f(F)}", f"mul {p}", f"mov {dst}, rax", "mov r9, rdx", f"mov r14, {f(F + 8)}", f"imul r14, {p}", "add r9, r14",
              f"mov rax, {f(G)}", f"mul {q}", "mov r11, rax", "mov rax, rdx", f"mov r14, {f(G + 8)}", f"imul r14, {q}", "add rax, r14")
        e(f"add {dst}, r11", "adc r9, rax", f"shrd {dst}, r9, 51", f"mov r14, {f(F)}", f"add r14, {f(G)}", f"sub {dst}, r14")
    low("r12", "r15", "r13"); low("rcx", "rsi", "r8")
    e("mov r9, r13", "shl r9, 38", "shr r9, 32", "mov r12d, r13d", "and r12d, 0x3ffffff", "shr r13, 26", f"mov {f(FH)}, r13",
      "mov eax, r8d", "and eax, 0x3ffffff", f"mov {f(G0)}, rax", "mov rax, r8", "shr rax, 26", f"mov {f(GH)}, rax",
      "mov rbx, r8", "shl rbx, 38", "shr rbx, 31", "bts rbx, 60", f"mov rbp, {f(CSAVE)}")
    reset()
def filler(code):   # timing only: FILL=nop1 / nop8 replaces a piece by as many nops (wrong results)
    k = os.environ.get('FILL')
    if not k: return code
    return [{'nop1': 'nop', 'nop8': 'nop DWORD PTR [rax+rax*1+0x0]'}[k]] * len(code)
def mkpieces(cur, nxt, g):
    p = {}
    if os.environ.get('NOUPD'): return p   # timing only: the steps without the update (wrong results)
    for which, (gg, s) in enumerate(PLACE):
        if gg == g: p.setdefault(s, []).append(lambda regs, which=which: filler(piece(cur, nxt, which, regs)))
    return p
# ---------------------------------------------------------------- the passes, two per iteration (the buffers swap)
e(".p2align 5", "20:")
for k in range(2):
    cur, nxt = BUF[k], BUF[1 - k]
    group(26, side1(), mkpieces(cur, nxt, 1)); handover(); group(25, side2(), mkpieces(cur, nxt, 2)); boundary(nxt)
e(f"sub QWORD PTR [rsp+{CNT}], 1", "jne 20b")
# ---------------------------------------------------------------- the last update (f' and d' only), BUF0 -> BUF1
regs = ["rbx", "rbp", "rcx", "r11", "rsi", "r8", "rdi", "r12", "r13", "r14", "r15"]
if MUL == 'mulx': regs = ["rax"] + regs
e(*piece(BUF[0], BUF[1], 0, regs)); e(*piece(BUF[0], BUF[1], 2, regs))
# ---------------------------------------------------------------- f d, +32 m, REDC by 2^64 and 2^11, subtract: as gen.py
e(f"mov rdi, {f(WS)}")
w = ["r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
for i in range(7): e(f"mov {w[i]}, {f(BUF[1] + DO + 8 * i)}")
e(f"mov rcx, {f(BUF[1] + FO)}", "shr ecx, 1", "and ecx, 1", "mov rdx, rcx", "neg rdx")
for r in w[:7]: e(f"xor {r}, rdx")
e(f"add r8, rcx"); [e(f"adc {r}, 0") for r in w[1:7]]
mr = ["rax", "rbx", "rcx", "rdx", "rsi", "rbp", "r15"]
e(f"mov rax, {W(880)}", "shl rax, 5")
for i in range(1, 6): e(f"mov {mr[i]}, {W(880 + 8 * i)}", f"mov r15, {W(880 + 8 * i - 8)}", f"shld {mr[i]}, r15, 5")
e(f"mov r15, {W(920)}", "shr r15, 59")
e("add r8, rax"); [e(f"adc {w[i]}, {mr[i]}") for i in range(1, 7)]
if MUL == 'mulx':
    e(f"mov rdx, r8", f"imul rdx, {W(4048)}", "xor r15d, r15d")
    for i in range(6): e(f"mulx rcx, rax, {W(880 + 8 * i)}", f"adcx {w[i]}, rax", f"adox {w[i + 1]}, rcx")
    e("mov eax, 0", "adcx r14, rax", "adox r15, rax", "adcx r15, rax")
    e(f"mov rdx, r9", f"imul rdx, {W(4048)}", "and edx, 0x7ff", "xor eax, eax")
    for i in range(6): e(f"mulx rcx, rax, {W(880 + 8 * i)}", f"adcx {w[i + 1]}, rax", f"adox {w[i + 2]}, rcx")
    e("mov eax, 0", "adcx r15, rax")
else:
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
for k, r in enumerate(["rbx", "rbp", "r12", "r13", "r14", "r15"]): e(f"mov {r}, {f(GSAVE + 8 * k)}")
e(f"mov rsp, {f(OLDSP)}", "ret")
print(".intel_syntax noprefix\n.text\n.globl inv52\ninv52:\n" + "\n".join(out))
