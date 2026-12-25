"""bench/ only: generator of the hand-interleaved AArch64 inversion core (inva64s.s), the scheme of proto/inv52.c.

    python3 -I proto/aarch64/gen_a64.py > proto/aarch64/inva64s.s

u64 *inva64s_core(u64 *ws, u64 *buf): buf (from inva64s.c) holds f, g, d, e (7 words each, at 0, 64, 128, 192) of the
first buffer, the second buffer at buf + 256 bytes. 18 passes of 26 + 25 half-delta divsteps on packed words; the update
of (f, g, d, e) by the previous pass's matrix runs between the steps: the products (word j of all four numbers) between
the steps of group 1, the shift by 51 and the subtraction of x + y between those of group 2. Returns the buffer holding
the last update's f, d (the rest of the inversion is C, in inva64s.c, shared with inva64.c).

The matrix is held biased, u+ = u + 2^51 in [0, 2^52], so all products are unsigned (mul, umulh):
(u x + v y) >> 51 = ((u+ x + v+ y) >> 51) - (x + y). For d, e a Montgomery t = (low word * -1/m) mod 2^51 adds t m.

Instructions used: the step is TST, ASR, EOR (shifted register, ASR), CSEL, CCMP, SUB, ADD, CSNEG; the rest MUL, UMULH,
MADD, MSUB, ADDS, ADC, ADCS, SUBS, SBCS, EXTR, AND/ORR (immediate), LSL, LSR, SXTW, LDR/STR/LDP/STP. All are on Arm's
DIT list (FEAT_DIT) apart from the loads and stores, whose addresses are public.
"""
import sys

PASSES = 18
out = []


def e(s):
    out.append("\t" + s)


# registers: x0 ws, x9/x10 the current and next buffer, the step x1..x8, the matrix x13..x16
A, B, C, BH, P, Z, S, C1 = "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8"
UP, VP, QP, RP = "x13", "x14", "x15", "x16"
OLD, NEW = "x9", "x10"
# frame: saved registers 0..95, s 96.., W 320.., spills 448..
S_OFF = {0: 96, 1: 96 + 56, 2: 96 + 112, 3: 96 + 168}
W_OFF = {"fg": 320, "de": 384}
SP_G0, SP_FI, SP_GAMMA, SP_CNT = 448, 456, 464, 472
FRAME = 480
NUM = {0: 0, 1: 64, 2: 128, 3: 192}  # f, g, d, e in a buffer
M_OFF, MINV_OFF = 3816, 3960


def step():
    """one half-delta divstep (see inva64.c)"""
    return [f"tst {B}, #128", f"asr {BH}, {B}, #1", f"eor {P}, {A}, {C}, asr #63", f"asr {Z}, {C}, #63",
            f"csel {S}, {P}, {Z}, ne", f"ccmp {C}, #0, #8, ne", f"sub {B}, {BH}, {S}",
            f"csel {A}, {BH}, {A}, ge", f"add {C1}, {C}, #1", f"csneg {C}, {C1}, {C}, lt"]


def part1():
    """the products: blocks (lists of instructions that stay together, for the flags)"""
    blocks = []
    cf = {0: "x11", 1: "x12"}
    tmp = {0: ["x20", "x21", "x22", "x23"], 1: ["x24", "x25", "x26", "x27"]}
    mat = {0: (UP, VP), 1: (QP, RP)}
    for j in range(7):  # f, g
        xa, xb = "x17", "x19"
        blocks.append([f"ldr {xa}, [{OLD}, #{NUM[0] + 8 * j}]"])
        blocks.append([f"ldr {xb}, [{OLD}, #{NUM[1] + 8 * j}]"])
        for k in (0, 1):
            U, V = mat[k]
            l1, h1, l2, h2 = tmp[k]
            if j < 6:
                blocks += [[f"mul {l1}, {U}, {xa}"], [f"umulh {h1}, {U}, {xa}"], [f"mul {l2}, {V}, {xb}"],
                           [f"umulh {h2}, {V}, {xb}"]]
                if j == 0:
                    blocks.append([f"adds {l1}, {l1}, {l2}", f"adc {cf[k]}, {h1}, {h2}"])
                else:
                    blocks.append([f"adds {l1}, {l1}, {l2}", f"adc {h1}, {h1}, {h2}"])
                    blocks.append([f"adds {l1}, {l1}, {cf[k]}", f"adc {cf[k]}, {h1}, xzr"])
                blocks.append([f"str {l1}, [sp, #{S_OFF[k] + 8 * j}]"])
            else:  # the top word: 0 or -1
                blocks += [[f"and {l1}, {U}, {xa}"], [f"and {l2}, {V}, {xb}"], [f"sub {l1}, {cf[k]}, {l1}"],
                           [f"sub {l1}, {l1}, {l2}"], [f"str {l1}, [sp, #{S_OFF[k] + 8 * j}]"]]
    cd = {2: "x11", 3: "x12"}
    td = {2: "x28", 3: "x30"}
    mat = {2: (UP, VP), 3: (QP, RP)}
    for j in range(7):  # d, e
        xa, xb, xm = "x17", "x19", "x20"
        blocks.append([f"ldr {xa}, [{OLD}, #{NUM[2] + 8 * j}]"])
        blocks.append([f"ldr {xb}, [{OLD}, #{NUM[3] + 8 * j}]"])
        if j < 6:
            blocks.append([f"ldr {xm}, [x0, #{M_OFF + 8 * j}]"])
        if j == 0:
            blocks.append([f"ldr x27, [x0, #{MINV_OFF}]"])
        for k in (2, 3):
            U, V = mat[k]
            l1, h1, l2, h2, l3, h3 = "x21", "x22", "x23", "x24", "x25", "x26"
            if j == 0:
                t = td[k]
                blocks += [[f"mul {l1}, {U}, {xa}"], [f"mul {l2}, {V}, {xb}"], [f"add {t}, {l1}, {l2}"],
                           [f"mul {t}, {t}, x27"], [f"and {t}, {t}, #0x7ffffffffffff"],
                           [f"umulh {h1}, {U}, {xa}"], [f"umulh {h2}, {V}, {xb}"],
                           [f"adds {l1}, {l1}, {l2}", f"adc {h1}, {h1}, {h2}"],
                           [f"mul {l3}, {t}, {xm}"], [f"umulh {h3}, {t}, {xm}"],
                           [f"adds {l1}, {l1}, {l3}", f"adc {cd[k]}, {h1}, {h3}"],
                           [f"str {l1}, [sp, #{S_OFF[k] + 8 * j}]"]]
            elif j < 6:
                t = td[k]
                blocks += [[f"mul {l1}, {U}, {xa}"], [f"umulh {h1}, {U}, {xa}"], [f"mul {l2}, {V}, {xb}"],
                           [f"umulh {h2}, {V}, {xb}"], [f"mul {l3}, {t}, {xm}"], [f"umulh {h3}, {t}, {xm}"],
                           [f"adds {l1}, {l1}, {l2}", f"adc {h1}, {h1}, {h2}"],
                           [f"adds {l1}, {l1}, {l3}", f"adc {h1}, {h1}, {h3}"],
                           [f"adds {l1}, {l1}, {cd[k]}", f"adc {cd[k]}, {h1}, xzr"],
                           [f"str {l1}, [sp, #{S_OFF[k] + 8 * j}]"]]
            else:  # the top word: small and signed
                blocks += [[f"madd {l1}, {U}, {xa}, {cd[k]}"], [f"madd {l1}, {V}, {xb}, {l1}"],
                           [f"str {l1}, [sp, #{S_OFF[k] + 8 * j}]"]]
    return blocks


def part2():
    """W = x + y, then each new number (s >> 51) - W, into the next buffer"""
    blocks = []
    for name, (nx, ny) in (("fg", (0, 1)), ("de", (2, 3))):
        b = []
        for j in range(7):
            a1, a2 = ("x20", "x21") if j % 2 == 0 else ("x22", "x23")
            b += [f"ldr {a1}, [{OLD}, #{NUM[nx] + 8 * j}]", f"ldr {a2}, [{OLD}, #{NUM[ny] + 8 * j}]",
                  f"{'adds' if j == 0 else 'adcs'} {a1}, {a1}, {a2}", f"str {a1}, [sp, #{W_OFF[name] + 8 * j}]"]
        blocks.append(b)
    for k in range(4):
        w = W_OFF["fg" if k < 2 else "de"]
        b = []
        regs = ["x24", "x25", "x26", "x27", "x28", "x30", "x11", "x12"]
        sw = [regs[j % 2] for j in range(8)]
        b.append(f"ldr {sw[0]}, [sp, #{S_OFF[k]}]")
        for j in range(7):
            sh, wj = ("x26", "x27") if j % 2 == 0 else ("x28", "x30")
            if j < 6:
                b.append(f"ldr {sw[j + 1]}, [sp, #{S_OFF[k] + 8 * (j + 1)}]")
                b.append(f"extr {sh}, {sw[j + 1]}, {sw[j]}, #51")
            else:
                b.append(f"asr {sh}, {sw[j]}, #51")
            b.append(f"ldr {wj}, [sp, #{w + 8 * j}]")
            b.append(f"{'subs' if j == 0 else 'sbcs'} {sh}, {sh}, {wj}")
            b.append(f"str {sh}, [{NEW}, #{NUM[k] + 8 * j}]")
        blocks.append(b)
    return blocks


def interleave(nsteps, blocks):
    total = sum(len(b) for b in blocks)
    done, q = 0, list(blocks)
    for i in range(nsteps):
        for s in step():
            e(s)
        while q and done < total * (i + 1) / nsteps:
            b = q.pop(0)
            for s in b:
                e(s)
            done += len(b)
    assert not q


def inv32(d, f, t, two):
    """d = 1/f mod 2^32 (f odd): x = 3 f ^ 2, then three Newton steps"""
    e(f"add {d}, {f}, {f}, lsl #1")
    e(f"eor {d}, {d}, #2")
    e(f"mov {two}, #2")
    for _ in range(3):
        e(f"msub {t}, {f}, {d}, {two}")
        e(f"mul {d}, {d}, {t}")


def low_next(dst, U, V, F0, F1, G0, G1, a, b, c1, c2):
    """dst = the low word of ((U F + V G) >> 51) - F - G, F and G the low 128 bits"""
    e(f"mul {a}, {U}, {F0}")
    e(f"mul {b}, {V}, {G0}")
    e(f"umulh {c1}, {U}, {F0}")
    e(f"umulh {c2}, {V}, {G0}")
    e(f"madd {c1}, {U}, {F1}, {c1}")
    e(f"madd {c2}, {V}, {G1}, {c2}")
    e(f"adds {a}, {a}, {b}")
    e(f"adc {c1}, {c1}, {c2}")
    e(f"extr {dst}, {c1}, {a}, #51")
    e(f"sub {dst}, {dst}, {F0}")
    e(f"sub {dst}, {dst}, {G0}")


def ends(F, G, sh, f_out, g_out, vv, rr, k):
    """after a group: F = A >> 6, G = B >> 7, v = (F + 2^(sh-1)) >> sh, f = F - (v << sh) (and for G)"""
    e(f"asr {F}, {A}, #6")
    e(f"asr {G}, {B}, #7")
    e(f"mov {k}, #{1 << (sh - 1):#x}")
    e(f"add {vv}, {F}, {k}")
    e(f"add {rr}, {G}, {k}")
    e(f"asr {vv}, {vv}, #{sh}")
    e(f"asr {rr}, {rr}, #{sh}")
    e(f"sub {f_out}, {F}, {vv}, lsl #{sh}")
    e(f"sub {g_out}, {G}, {rr}, lsl #{sh}")


def matrix_entry(dst, ff, vv, g0, fi, shift, t):
    """dst = sext32(((ff << shift) - vv g0) fi)"""
    e(f"lsl {t}, {ff}, #{shift}")
    e(f"msub {t}, {vv}, {g0}, {t}")
    e(f"mul {t}, {t}, {fi}")
    e(f"sxtw {dst}, {t:s}".replace(f", {t}", f", w{t[1:]}"))


def update_straight():
    for b in part1() + part2():
        for s in b:
            e(s)


out.append("// bench/ only: generated by gen_a64.py (hand-interleaved AArch64 inversion core). Not verified code.")
out.append(".text\n.p2align 6\n.globl inva64s_core\ninva64s_core:")
e(f"sub sp, sp, #{FRAME}")
for i, (a, b) in enumerate((("x19", "x20"), ("x21", "x22"), ("x23", "x24"), ("x25", "x26"), ("x27", "x28"),
                            ("x29", "x30"))):
    e(f"stp {a}, {b}, [sp, #{16 * i}]")
e(f"mov {OLD}, x1")
e(f"add {NEW}, x1, #256")
e(f"mov {C}, #0")
e(f"mov {UP}, #0x10000000000000")  # 2^52: u = 2^51, biased
e(f"mov {VP}, #0x8000000000000")   # 2^51: v = 0, biased
e(f"mov {QP}, {VP}")
e(f"mov {RP}, {UP}")
e(f"mov x11, #{PASSES}")
e(f"str x11, [sp, #{SP_CNT}]")
out.append("1:")
# the low words of the next f, g
e(f"ldp x20, x21, [{OLD}, #0]")
e(f"ldp x22, x23, [{OLD}, #64]")
low_next("x24", UP, VP, "x20", "x21", "x22", "x23", "x11", "x12", "x17", "x19")
low_next("x25", QP, RP, "x20", "x21", "x22", "x23", "x26", "x27", "x28", "x30")
# group 1 set-up: f0, g0, A, B; fi, gamma off the critical path
e("and x26, x24, #0x3ffffff")      # f0
e("and x27, x25, #0x3ffffff")      # g0
e(f"lsl {A}, x26, #6")
e(f"lsl {B}, x27, #7")
e(f"orr {B}, {B}, #0x1000000000000000")
inv32("x28", "x26", "x30", "x11")    # fi
e("lsr x24, x24, #26")              # fh
e("lsr x25, x25, #26")              # gh
e("mul x12, x27, x28")
e("msub x12, x12, x24, x25")
e("and x12, x12, #0x1ffffff")      # gamma
e(f"str x27, [sp, #{SP_G0}]")
e(f"str x28, [sp, #{SP_FI}]")
e(f"str x12, [sp, #{SP_GAMMA}]")
interleave(26, part1())
# hand-over: u1, v1, q1, r1 (x13..x16), then f0b, g0b, the next A, B; fib
e(f"ldr x20, [sp, #{SP_G0}]")
e(f"ldr x21, [sp, #{SP_FI}]")
e(f"ldr x22, [sp, #{SP_GAMMA}]")
ends("x23", "x24", 27, "x25", "x26", "x14", "x16", "x27")  # v1 x14, r1 x16, f1 x25, g1 x26
e("madd x27, x14, x22, x25")
e("madd x28, x16, x22, x26")
e("and x27, x27, #0x1ffffff")      # f0b
e("and x17, x28, #0x1ffffff")      # g0b
e(f"lsl {A}, x27, #6")
e(f"lsl {B}, x17, #7")
e(f"orr {B}, {B}, #0x1000000000000000")
matrix_entry("x13", "x25", "x14", "x20", "x21", 26, "x23")  # u1
matrix_entry("x15", "x26", "x16", "x20", "x21", 26, "x24")  # q1
inv32("x19", "x27", "x25", "x26")  # fib
interleave(25, part2())
# the pass's matrix M = M2 M1, biased, into x13..x16
ends("x20", "x21", 28, "x22", "x23", "x24", "x25", "x26")  # v2 x24, r2 x25, f2 x22, g2 x23
matrix_entry("x26", "x22", "x24", "x17", "x19", 25, "x11")  # u2
matrix_entry("x27", "x23", "x25", "x17", "x19", 25, "x12")  # q2
e("mov x28, #0x8000000000000")
e("madd x20, x26, x13, x28")
e("madd x20, x24, x15, x20")        # u = u2 u1 + v2 q1
e("madd x21, x26, x14, x28")
e("madd x21, x24, x16, x21")        # v = u2 v1 + v2 r1
e("madd x22, x27, x13, x28")
e("madd x22, x25, x15, x22")        # q = q2 u1 + r2 q1
e("madd x23, x27, x14, x28")
e("madd x23, x25, x16, x23")        # r = q2 v1 + r2 r1
e(f"mov {UP}, x20")
e(f"mov {VP}, x21")
e(f"mov {QP}, x22")
e(f"mov {RP}, x23")
e(f"mov x11, {OLD}")
e(f"mov {OLD}, {NEW}")
e(f"mov {NEW}, x11")
e(f"ldr x11, [sp, #{SP_CNT}]")
e("subs x11, x11, #1")
e(f"str x11, [sp, #{SP_CNT}]")
e("b.ne 1b")
update_straight()
e(f"mov x0, {NEW}")
for i, (a, b) in enumerate((("x19", "x20"), ("x21", "x22"), ("x23", "x24"), ("x25", "x26"), ("x27", "x28"),
                            ("x29", "x30"))):
    e(f"ldp {a}, {b}, [sp, #{16 * i}]")
e(f"add sp, sp, #{FRAME}")
e("ret")
print("\n".join(out))
