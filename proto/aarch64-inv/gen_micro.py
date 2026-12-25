L=['#ifdef __APPLE__\n#define SYM(x) _##x\n#else\n#define SYM(x) x\n#endif\n.text']
def fn(name, body):
    L.append(f".p2align 6\n.globl SYM({name})\nSYM({name}):"); L.extend("\t"+b for b in body); L.append("\tret")
fn("cal", ["mov x1, #0", "1:"] + ["add x1, x1, #1"]*1000 + ["subs x0, x0, #1", "b.ne 1b", "mov x0, x1"])
def gReg(j): return "x9" if j % 2 == 0 else "x10"
V = {}
def A(j,g,t): return [f"add {t}, {g}, x8", f"sub x11, {g}, x8", f"tst {g}, #{1<<j:#x}", f"csel {t}, {t}, {g}, ne", "ccmp x1, #0, #4, ne",
    f"csel {t}, x11, {t}, gt", f"add x16, {g}, {g}", "add x8, x8, x8", "csel x8, x16, x8, gt", "csneg x1, x1, x1, le", "add x1, x1, #2"]
def B(j,g,t): return [f"add {t}, {g}, x8", f"sub x11, {g}, x8", f"tst {g}, x12", f"csel {t}, {t}, {g}, ne", "ccmp x1, #0, #0, ne", f"csel {t}, x11, {t}, mi",
    f"add x16, {g}, {g}", "add x8, x8, x8", "csel x8, x16, x8, mi", "add x13, x1, #4", "sub x1, x1, #2", "csneg x1, x1, x13, pl", "add x12, x12, x12"]
def C(j,g,t): return [f"add {t}, {g}, x8", f"sub x11, {g}, x8", f"tst {g}, #{1<<j:#x}", f"csel {t}, {t}, {g}, ne", "ccmp x1, #0, #4, ne",
    f"csel {t}, x11, {t}, gt", f"add x16, {g}, {g}", "add x8, x8, x8", "csel x8, x16, x8, gt", "add x13, x1, #2", "sub x1, x1, #2", "csneg x1, x13, x1, le"]
def D(j,g,t): return ["add x13, x1, #2", "sub x14, x1, #2", f"add x16, {g}, {g}", "add x8, x8, x8", f"add {t}, {g}, x8", f"sub x11, {g}, x8",
    f"tst {g}, #{1<<j:#x}", f"csel {t}, {t}, {g}, ne", "ccmp x1, #0, #4, ne", f"csel {t}, x11, {t}, gt", "csel x8, x16, x8, gt", "csneg x1, x13, x14, le"]
def E(j,g,t): return [f"add {t}, {g}, x8", f"sub x11, {g}, x8", f"tst {g}, #{1<<j:#x}", f"csel {t}, {t}, {g}, ne", "ccmp x1, #0, #4, ne",
    f"csel {t}, x11, {t}, gt", f"csel x8, {g}, x8, gt", "add x8, x8, x8", "add x13, x1, #2", "sub x1, x1, #2", "csneg x1, x13, x1, le"]
def H(j,g,t): return ["cmp x1, #0", "csneg x14, x8, x8, le", f"tst {g}, #{1<<j:#x}", f"add x11, {g}, x14", f"csel {t}, x11, {g}, ne", "ccmp x1, #0, #4, ne",
    f"add x16, {g}, {g}", "add x8, x8, x8", "csel x8, x16, x8, gt", "add x13, x1, #2", "sub x1, x1, #2", "csneg x1, x13, x1, le"]
# I: like C but the swap tested as "tst g, X" where X = d>0 ? bit : 0 is not possible cheaply; instead tst register mask (as old) with plain d
def I(j,g,t): return [f"add {t}, {g}, x8", f"sub x11, {g}, x8", f"tst {g}, x12", f"csel {t}, {t}, {g}, ne", "ccmp x1, #0, #4, ne",
    f"csel {t}, x11, {t}, gt", f"add x16, {g}, {g}", "add x8, x8, x8", "csel x8, x16, x8, gt", "add x13, x1, #2", "sub x1, x1, #2", "csneg x1, x13, x1, le", "add x12, x12, x12"]

def F(j,g,t): return [f"add {t}, {g}, x8", f"sub x11, {g}, x8", f"tst {g}, #{1<<j:#x}", f"csel {t}, {t}, {g}, ne", "ccmp x1, #0, #8, ne",
    f"csel {t}, x11, {t}, ge", f"add x16, {g}, {g}", "add x8, x8, x8", "csel x8, x16, x8, ge", "add x13, x1, #2", "csneg x1, x13, x1, lt"]
def G(j,g,t): return [f"add {t}, {g}, x8", f"sub x11, {g}, x8", f"tst {g}, #{1<<j:#x}", f"csel {t}, {t}, {g}, ne", "ccmp x1, #0, #8, ne",
    f"csel {t}, x11, {t}, ge", f"csel x8, {g}, x8, ge", "add x8, x8, x8", "add x13, x1, #2", "csneg x1, x13, x1, lt"]
def F2(j,g,t): return [f"tst {g}, #{1<<j:#x}", f"add {t}, {g}, x8", f"sub x11, {g}, x8", "ccmp x1, #0, #8, ne", f"csel {t}, {t}, {g}, ne", 
    f"csel {t}, x11, {t}, ge", f"add x16, {g}, {g}", "add x8, x8, x8", "csel x8, x16, x8, ge", "add x13, x1, #2", "csneg x1, x13, x1, lt"]
for name, f in dict(A=A, B=B, C=C, D=D, E=E, H=H, I=I, F=F, G=G, F2=F2).items():
    st = []
    for j in range(15): st += f(j, gReg(j), gReg(j+1))
    fn("st_" + name, ["mov x1, #1", "mov x8, #0x2f", "mov x9, #0x1234", "1:", "mov x12, #1"] + st +
       ["and x9, x10, #0x7fff", "and x8, x8, #0x7fff", "orr x9, x9, #0x80000000", "subs x0, x0, #1", "b.ne 1b"])

LAT = {
 "csel":      ["tst x3, #1", "csel x1, x1, x2, ne"],
 "tst-csel":  ["tst x1, #1", "csel x1, x2, x1, ne"],
 "tst-ccmp-csel": ["tst x1, #1", "ccmp x4, #0, #4, ne", "csel x1, x2, x1, gt"],
 "ccmp(reg)-csel": ["ccmp x1, #0, #4, ne", "csel x1, x2, x1, gt"],
 "cmp-csel":  ["cmp x1, #0", "csel x1, x2, x1, gt"],
 "add-csel":  ["add x1, x1, x5", "csel x1, x2, x1, ne"],
 "tst-csneg": ["tst x1, #1", "csneg x1, x2, x1, ne"],
 "ccmp-csneg-add": ["ccmp x1, #0, #4, ne", "csneg x1, x1, x1, le", "add x1, x1, #2"],
 "ccmp-csneg": ["ccmp x1, #0, #4, ne", "csneg x1, x6, x1, le"],
}
for k, body in LAT.items():
    fn("lat_" + k.replace("-", "_").replace("(", "").replace(")", ""), ["mov x1, #1", "mov x2, #3", "mov x3, #5", "mov x4, #1", "mov x5, #2", "mov x6, #7", "1:"] + body * 100 + ["subs x0, x0, #1", "b.ne 1b"])

open("micro.S","w").write("\n".join(L)+"\n")
