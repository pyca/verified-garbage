"""Lane-wise exact simulator of the Fe48 IFMA mul8 text (one 64-bit lane)."""
import re, json, random
M64 = 2**64 - 1
P = 2**384 - 2**128 - 2**96 + 2**32 - 1
C = {int(k): v for k, v in json.load(open("/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/consts.json")).items()}
def parse(path):
    out = []
    for l in open(path):
        l = l.strip()
        if not l or l.startswith("//") or l.endswith(":") or l.startswith(".") or l == "ret": continue
        op, rest = l.split(None, 1)
        args = [a.strip() for a in rest.split(",")]
        out.append((op, args))
    return out
def reg(a): return int(re.match(r"[xyz]mm(\d+)", a).group(1))
def s64(x): x &= M64; return x - 2**64 if x >> 63 else x
def run(prog, R):
    for op, a in prog:
        if op == "vbroadcasti64x4":
            off = int(re.search(r"r10\+?(\d*)\]", a[1]).group(1) or 0); R[reg(a[0])] = C[off]
        elif op in ("vpaddq", "vpsubq", "vpandq", "vpxorq"):
            x = R[reg(a[1])]
            y = C[int(re.search(r"r10\+(\d+)", a[2]).group(1))] if "PTR" in a[2] else R[reg(a[2])]
            R[reg(a[0])] = {"vpaddq": x + y, "vpsubq": x - y, "vpandq": x & y, "vpxorq": x ^ y}[op] & M64
        elif op == "vpsllq": R[reg(a[0])] = (R[reg(a[1])] << int(a[2])) & M64
        elif op == "vpsrlq": R[reg(a[0])] = (R[reg(a[1])] & M64) >> int(a[2])
        elif op == "vpsraq": R[reg(a[0])] = (s64(R[reg(a[1])]) >> int(a[2])) & M64
        elif op in ("vpmadd52luq", "vpmadd52huq"):
            pr = (R[reg(a[1])] & (2**52 - 1)) * (R[reg(a[2])] & (2**52 - 1))
            R[reg(a[0])] = (R[reg(a[0])] + (pr & (2**52 - 1) if op.endswith("luq") else pr >> 52)) & M64
        elif op == "vpshufb":
            assert "zmm" in a[2]; R[reg(a[0])] = (R[reg(a[1])] & 0xffff) << 32   # constant at r10+208 (checked by caller)
        else: raise Exception(op)
    return R
def val(limbs): return sum(s64(x) << (48 * i) for i, x in enumerate(limbs))
