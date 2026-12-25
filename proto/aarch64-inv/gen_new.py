"""Prototype (unverified): new AArch64 vg_divsteps59 (11-instruction step, constants hoisted) and
vg_inv6 (one fused in-place loop over the words of f, g, a, b per batch; a, b kept in (-p, p) by a
signed Montgomery factor, so every top word is a sign)."""
import sys

out = []
def e(s): out.append("\t" + s)
def lab(s): out.append(s)

SUF = sys.argv[1] if len(sys.argv) > 1 else "_new"

# ---------------- divsteps ----------------
def gReg(j): return "x9" if j % 2 == 0 else "x10"

def pset():
    e("and x8, x2, #0x7fff"); e("and x9, x3, #0x7fff")
    e("orr x8, x8, #0x80000000"); e("orr x9, x9, #0x800000000000")

def step(j):
    # e = d - 1 in x1: the swap is "g odd and e >= 0"; e becomes -e on a swap, else e + 2
    g, t = gReg(j), gReg(j + 1)
    e(f"add {t}, {g}, x8"); e(f"sub x11, {g}, x8"); e(f"tst {g}, #{1 << j:#x}")
    e(f"csel {t}, {t}, {g}, ne"); e("ccmp x1, #0, #8, ne"); e(f"csel {t}, x11, {t}, ge")
    e(f"add x16, {g}, {g}"); e("add x8, x8, x8"); e("csel x8, x16, x8, ge")
    e("add x12, x1, #2"); e("csneg x1, x12, x1, lt")

def pext(g, g2):
    e("add x8, x8, x13"); e(f"add {g}, {g}, x13")
    e("lsr x11, x8, #47"); e("sub x11, x11, x17"); e("ubfx x8, x8, #31, #16"); e("sub x8, x8, x17")
    e(f"lsr {g2}, {g}, #47"); e(f"sub {g2}, {g2}, x17"); e(f"ubfx {g}, {g}, #31, #16"); e(f"sub {g}, {g}, x17")

def plow(n, g, g2):
    e("mul x12, x2, x8"); e("madd x12, x3, x11, x12"); e(f"mul x16, x2, {g}"); e(f"madd x16, x3, {g2}, x16")
    e(f"lsr x2, x12, #{n}"); e(f"lsr x3, x16, #{n}")

def pfirst(g, g2):
    e("mov x4, x8"); e("mov x5, x11"); e(f"mov x6, {g}"); e(f"mov x7, {g2}")

def pcomp(g, g2):
    e("mul x12, x8, x4"); e("madd x12, x11, x6, x12"); e(f"mul x16, {g}, x4"); e(f"madd x6, {g2}, x6, x16"); e("mov x4, x12")
    e("mul x12, x8, x5"); e("madd x12, x11, x7, x12"); e(f"mul x16, {g}, x5"); e(f"madd x7, {g2}, x7, x16"); e("mov x5, x12")

def divsteps():
    lab(".p2align 6"); lab(f".globl SYM(vg_divsteps59{SUF})"); lab(f"SYM(vg_divsteps59{SUF}):")
    e("movz x13, #0x4000, lsl #16"); e("movk x13, #0x2000, lsl #32"); e("movk x13, #0x2000, lsl #48")
    e("movz x17, #0x4000")
    e("sub x1, x1, #1")
    chunks = [15, 15, 15, 14]
    for ci, n in enumerate(chunks):
        pset()
        for j in range(n): step(j)
        g, g2 = gReg(n), gReg(n + 1)
        pext(g, g2)
        if ci != len(chunks) - 1: plow(n, g, g2)
        (pfirst if ci == 0 else pcomp)(g, g2)
    e("add x1, x1, #1")
    e("ret")

# ---------------- inversion ----------------
F, G, A, Bb = 3384, 3448, 3512, 3576
D, CNT, SAVE = 3640, 3648, 3656
M, X, SEED, MINV, ACC = 3816, 3864, 3912, 3960, 1456
SAVED = ["x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28"]

def row_fg(c1, c2, m1, m2, carry, prev, dst):
    # (l, h) = c1 X + c2 Y (signed coefs, unsigned words), plus the signed carry; out = extr(l, prev, 59)
    e(f"mul x1, {c1}, x2"); e(f"umulh x17, {c1}, x2"); e(f"and x28, x2, {m1}"); e("sub x17, x17, x28")
    e(f"mul x26, {c2}, x3"); e(f"umulh x27, {c2}, x3"); e(f"and x28, x3, {m2}"); e("sub x27, x27, x28")
    e("adds x1, x1, x26"); e("adc x17, x17, x27")
    e(f"asr x28, {carry}, #63"); e(f"adds x1, x1, {carry}"); e(f"adc {carry}, x17, x28")
    e(f"extr x28, x1, {prev}, #59"); e(f"str x28, [x25, #{dst - 8}]"); e(f"mov {prev}, x1")

def row_de(c1, c2, m1, m2, k, kc, carry, dst):
    e(f"mul x1, {c1}, x2"); e(f"umulh x17, {c1}, x2"); e(f"and x28, x2, {m1}"); e("sub x17, x17, x28")
    e(f"mul x26, {c2}, x3"); e(f"umulh x27, {c2}, x3"); e(f"and x28, x3, {m2}"); e("sub x27, x27, x28")
    e("adds x1, x1, x26"); e("adc x17, x17, x27")
    e(f"mul x26, {k}, x8"); e(f"umulh x27, {k}, x8"); e(f"adds x26, x26, {kc}"); e(f"adc {kc}, x27, xzr")
    e("adds x1, x1, x26"); e("adc x17, x17, xzr")
    e(f"asr x28, {carry}, #63"); e(f"adds x1, x1, {carry}"); e(f"adc {carry}, x17, x28")
    e(f"str x1, [x25, #{dst - 8}]")

def top_de(c1, c2, kc, carry, dst):
    # word 6 of the row, 128 bits: carry (signed) + kc (unsigned) + c1 A6 + c2 B6 (A6, B6 in {-1, 0, 1})
    e(f"asr x17, {carry}, #63"); e(f"adds x1, {carry}, {kc}"); e("adc x17, x17, xzr")
    e(f"mul x26, {c1}, x2"); e(f"madd x26, {c2}, x3, x26"); e("asr x27, x26, #63")
    e("adds x1, x1, x26"); e("adc x17, x17, x27")
    e(f"str x1, [x25, #{dst - 8}]"); e(f"str x17, [x25, #{dst}]")

def top(c1, c2, carry):
    e(f"and x28, {c1}, x2"); e(f"sub {carry}, {carry}, x28"); e(f"and x28, {c2}, x3"); e(f"sub {carry}, {carry}, x28")

def inv6():
    lab(".p2align 6"); lab(f".globl SYM(vg_inv6{SUF})"); lab(f"SYM(vg_inv6{SUF}):")
    e("stp x29, x30, [sp, #-16]!"); e("mov x29, sp")
    for i, r in enumerate(SAVED): e(f"str {r}, [x0, #{SAVE + 8 * i}]")
    # f = m, g = x, a = 0, b = seed; top words 0
    e("mov x25, x0"); e("movz x28, #6")
    lab("30:")
    e(f"ldr x2, [x25, #{M}]"); e(f"str x2, [x25, #{F}]")
    e(f"ldr x2, [x25, #{X}]"); e(f"str x2, [x25, #{G}]")
    e(f"str xzr, [x25, #{A}]")
    e(f"ldr x2, [x25, #{SEED}]"); e(f"str x2, [x25, #{Bb}]")
    e("add x25, x25, #8"); e("sub x28, x28, #1"); e("cbnz x28, 30b")
    for o in (F, G, A, Bb): e(f"str xzr, [x25, #{o}]")
    e("movz x1, #1"); e(f"str x1, [x0, #{D}]"); e("movz x1, #15"); e(f"str x1, [x0, #{CNT}]")
    lab("31:")
    e(f"ldr x1, [x0, #{D}]"); e(f"ldr x2, [x0, #{F}]"); e(f"ldr x3, [x0, #{G}]")
    e(f"bl SYM(vg_divsteps59{SUF})")
    e(f"str x1, [x0, #{D}]")
    e("asr x9, x4, #63"); e("asr x10, x5, #63"); e("asr x11, x6, #63"); e("asr x12, x7, #63")
    e(f"ldr x2, [x0, #{A}]"); e(f"ldr x3, [x0, #{Bb}]"); e(f"ldr x13, [x0, #{MINV}]")
    e("mul x1, x4, x2"); e("madd x1, x5, x3, x1"); e("mul x27, x6, x2"); e("madd x27, x7, x3, x27")
    e("mul x14, x27, x13"); e("mul x13, x1, x13"); e("movz x15, #0"); e("movz x16, #0")
    for r in ("x19", "x20", "x21", "x22"): e(f"movz {r}, #0")
    e("mov x25, x0"); e("movz x30, #6")
    lab("32:")
    e(f"ldr x2, [x25, #{F}]"); e(f"ldr x3, [x25, #{G}]")
    row_fg("x4", "x5", "x9", "x10", "x19", "x23", F)
    row_fg("x6", "x7", "x11", "x12", "x20", "x24", G)
    e(f"ldr x2, [x25, #{A}]"); e(f"ldr x3, [x25, #{Bb}]"); e(f"ldr x8, [x25, #{M}]")
    row_de("x4", "x5", "x9", "x10", "x13", "x15", "x21", A)
    row_de("x6", "x7", "x11", "x12", "x14", "x16", "x22", Bb)
    e("add x25, x25, #8"); e("sub x30, x30, #1"); e("cbnz x30, 32b")
    # the top words (signs)
    e(f"ldr x2, [x25, #{F}]"); e(f"ldr x3, [x25, #{G}]")
    top("x4", "x5", "x19")
    e(f"extr x28, x19, x23, #59"); e(f"str x28, [x25, #{F - 8}]"); e("asr x28, x19, #59"); e(f"str x28, [x25, #{F}]")
    top("x6", "x7", "x20")
    e(f"extr x28, x20, x24, #59"); e(f"str x28, [x25, #{G - 8}]"); e("asr x28, x20, #59"); e(f"str x28, [x25, #{G}]")
    e(f"ldr x2, [x25, #{A}]"); e(f"ldr x3, [x25, #{Bb}]")
    top_de("x4", "x5", "x15", "x21", A)
    top_de("x6", "x7", "x16", "x22", Bb)
    e(f"ldr x28, [x0, #{CNT}]"); e("sub x28, x28, #1"); e(f"str x28, [x0, #{CNT}]"); e("cbnz x28, 31b")
    # the end: a in (-p, 2p); a' = f < 0 ? p - a : a in (-p, 2p); then into [0, p)
    e(f"ldr x9, [x0, #{F + 48}]")
    regs = ["x2", "x3", "x4", "x5", "x6", "x7", "x8"]
    for i, r in enumerate(regs):
        e(f"ldr {r}, [x0, #{A + 8 * i}]"); e(f"eor {r}, {r}, x9")
    for i, r in enumerate(regs):
        e(f"{'subs' if i == 0 else 'sbcs'} {r}, {r}, x9")
    def addm(mask, sub=False):
        for i, r in enumerate(regs):
            if i < 6:
                e(f"ldr x10, [x0, #{M + 8 * i}]")
                if mask: e(f"and x10, x10, {mask}")
                op = ("subs" if i == 0 else "sbcs") if sub else ("adds" if i == 0 else "adcs")
                e(f"{op} {r}, {r}, x10")
            else:
                e(f"{'sbc' if sub else 'adc'} {r}, {r}, xzr")
    addm("x9")
    e("asr x9, x8, #63"); addm("x9")
    addm(None, sub=True)
    e("asr x9, x8, #63"); addm("x9")
    for i, r in enumerate(regs[:6]): e(f"str {r}, [x0, #{ACC + 8 * i}]")
    for i, r in enumerate(SAVED): e(f"ldr {r}, [x0, #{SAVE + 8 * i}]")
    e("ldp x29, x30, [sp], #16")
    e("ret")


MAT, MATN = 3736, 3768   # the previous batch's matrix, and the new one (4 words each)

def lownext(c1, c2, m1, m2, dst):
    # dst = bits 59..122 of c1 f + c2 g (f0, f1 in x2, x3; g0, g1 in x8, x12)
    e(f"mul x1, {c1}, x2"); e(f"umulh x17, {c1}, x2"); e(f"and x28, x2, {m1}"); e("sub x17, x17, x28")
    e(f"madd x17, {c1}, x3, x17")
    e(f"mul x26, {c2}, x8"); e(f"umulh x27, {c2}, x8"); e(f"and x28, x8, {m2}"); e("sub x27, x27, x28")
    e(f"madd x27, {c2}, x12, x27")
    e("adds x1, x1, x26"); e("adc x17, x17, x27"); e(f"extr {dst}, x17, x1, #59")

def inv6_pipe():
    lab(".p2align 6"); lab(f".globl SYM(vg_inv6_pipe)"); lab(f"SYM(vg_inv6_pipe):")
    e("stp x29, x30, [sp, #-16]!"); e("mov x29, sp")
    for i, r in enumerate(SAVED): e(f"str {r}, [x0, #{SAVE + 8 * i}]")
    e("mov x25, x0"); e("movz x28, #6")
    lab("30:")
    e(f"ldr x2, [x25, #{M}]"); e(f"str x2, [x25, #{F}]")
    e(f"ldr x2, [x25, #{X}]"); e(f"str x2, [x25, #{G}]")
    e(f"str xzr, [x25, #{A}]")
    e(f"ldr x2, [x25, #{SEED}]"); e(f"str x2, [x25, #{Bb}]")
    e("add x25, x25, #8"); e("sub x28, x28, #1"); e("cbnz x28, 30b")
    for o in (F, G, A, Bb): e(f"str xzr, [x25, #{o}]")
    e("movz x1, #1"); e(f"str x1, [x0, #{D}]"); e("movz x1, #16"); e(f"str x1, [x0, #{CNT}]")
    e("movz x1, #0x800, lsl #48"); e(f"str x1, [x0, #{MATN}]"); e(f"str xzr, [x0, #{MATN + 8}]")
    e(f"str xzr, [x0, #{MATN + 16}]"); e(f"str x1, [x0, #{MATN + 24}]")
    lab("31:")
    # MAT := MATN (in x4..x7); the next batch's low words from it
    e(f"ldp x4, x5, [x0, #{MATN}]") if False else None
    for i, r in enumerate(("x4", "x5", "x6", "x7")):
        e(f"ldr {r}, [x0, #{MATN + 8 * i}]"); e(f"str {r}, [x0, #{MAT + 8 * i}]")
    e(f"ldr x28, [x0, #{CNT}]"); e("cmp x28, #1"); e("b.eq 33f")
    e("asr x9, x4, #63"); e("asr x10, x5, #63"); e("asr x11, x6, #63"); e("asr x13, x7, #63")
    e(f"ldr x2, [x0, #{F}]"); e(f"ldr x3, [x0, #{F + 8}]"); e(f"ldr x8, [x0, #{G}]"); e(f"ldr x12, [x0, #{G + 8}]")
    lownext("x4", "x5", "x9", "x10", "x14")
    lownext("x6", "x7", "x11", "x13", "x3")
    e("mov x2, x14")
    e(f"ldr x1, [x0, #{D}]")
    e(f"bl SYM(vg_divsteps59{SUF})")
    e(f"str x1, [x0, #{D}]")
    for i, r in enumerate(("x4", "x5", "x6", "x7")): e(f"str {r}, [x0, #{MATN + 8 * i}]")
    lab("33:")
    e(f"ldr x28, [x0, #{CNT}]"); e("cmp x28, #16"); e("b.eq 34f")
    for i, r in enumerate(("x4", "x5", "x6", "x7")): e(f"ldr {r}, [x0, #{MAT + 8 * i}]")
    e("asr x9, x4, #63"); e("asr x10, x5, #63"); e("asr x11, x6, #63"); e("asr x12, x7, #63")
    e(f"ldr x2, [x0, #{A}]"); e(f"ldr x3, [x0, #{Bb}]"); e(f"ldr x13, [x0, #{MINV}]")
    e("mul x1, x4, x2"); e("madd x1, x5, x3, x1"); e("mul x27, x6, x2"); e("madd x27, x7, x3, x27")
    e("mul x14, x27, x13"); e("mul x13, x1, x13"); e("movz x15, #0"); e("movz x16, #0")
    for r in ("x19", "x20", "x21", "x22"): e(f"movz {r}, #0")
    e("mov x25, x0"); e("movz x30, #6")
    lab("32:")
    e(f"ldr x2, [x25, #{F}]"); e(f"ldr x3, [x25, #{G}]")
    row_fg("x4", "x5", "x9", "x10", "x19", "x23", F)
    row_fg("x6", "x7", "x11", "x12", "x20", "x24", G)
    e(f"ldr x2, [x25, #{A}]"); e(f"ldr x3, [x25, #{Bb}]"); e(f"ldr x8, [x25, #{M}]")
    row_de("x4", "x5", "x9", "x10", "x13", "x15", "x21", A)
    row_de("x6", "x7", "x11", "x12", "x14", "x16", "x22", Bb)
    e("add x25, x25, #8"); e("sub x30, x30, #1"); e("cbnz x30, 32b")
    # the top words (signs)
    e(f"ldr x2, [x25, #{F}]"); e(f"ldr x3, [x25, #{G}]")
    top("x4", "x5", "x19")
    e(f"extr x28, x19, x23, #59"); e(f"str x28, [x25, #{F - 8}]"); e("asr x28, x19, #59"); e(f"str x28, [x25, #{F}]")
    top("x6", "x7", "x20")
    e(f"extr x28, x20, x24, #59"); e(f"str x28, [x25, #{G - 8}]"); e("asr x28, x20, #59"); e(f"str x28, [x25, #{G}]")
    e(f"ldr x2, [x25, #{A}]"); e(f"ldr x3, [x25, #{Bb}]")
    top_de("x4", "x5", "x15", "x21", A)
    top_de("x6", "x7", "x16", "x22", Bb)
    lab("34:")
    e(f"ldr x28, [x0, #{CNT}]"); e("sub x28, x28, #1"); e(f"str x28, [x0, #{CNT}]"); e("cbnz x28, 31b")
    # the end: a in (-p, 2p); a' = f < 0 ? p - a : a in (-p, 2p); then into [0, p)
    e(f"ldr x9, [x0, #{F + 48}]")
    regs = ["x2", "x3", "x4", "x5", "x6", "x7", "x8"]
    for i, r in enumerate(regs):
        e(f"ldr {r}, [x0, #{A + 8 * i}]"); e(f"eor {r}, {r}, x9")
    for i, r in enumerate(regs):
        e(f"{'subs' if i == 0 else 'sbcs'} {r}, {r}, x9")
    def addm(mask, sub=False):
        for i, r in enumerate(regs):
            if i < 6:
                e(f"ldr x10, [x0, #{M + 8 * i}]")
                if mask: e(f"and x10, x10, {mask}")
                op = ("subs" if i == 0 else "sbcs") if sub else ("adds" if i == 0 else "adcs")
                e(f"{op} {r}, {r}, x10")
            else:
                e(f"{'sbc' if sub else 'adc'} {r}, {r}, xzr")
    addm("x9")
    e("asr x9, x8, #63"); addm("x9")
    addm(None, sub=True)
    e("asr x9, x8, #63"); addm("x9")
    for i, r in enumerate(regs[:6]): e(f"str {r}, [x0, #{ACC + 8 * i}]")
    for i, r in enumerate(SAVED): e(f"ldr {r}, [x0, #{SAVE + 8 * i}]")
    e("ldp x29, x30, [sp], #16")
    e("ret")

print('#ifdef __APPLE__\n#define SYM(x) _##x\n#else\n#define SYM(x) x\n#endif\n.text')
divsteps(); inv6(); inv6_pipe()
print("\n".join(out))
