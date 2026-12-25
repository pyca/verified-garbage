"""Turn a generated .s of verified-garbage-asm-aarch64 into assemblable .S text with a name suffix."""
import re, sys
def extract(path, suffix, names):
    out = []
    for line in open(path):
        if line.startswith("//"): continue
        s = line.rstrip("\n")
        m = re.match(r"^(\w+):$", s)
        if m and m.group(1) in names:
            n = m.group(1) + suffix
            out += [".p2align 6", f".globl SYM({n})", f"SYM({n}):"]
            continue
        s = re.sub(r"\{(\w+)\}", lambda mm: f"SYM({mm.group(1)}{suffix})", s)
        if s.strip() == ".p2align 6": continue
        out.append(s)
    return "\n".join(out) + "\n"
if __name__ == "__main__":
    suffix = sys.argv[1]
    names = {"vg_inv6", "vg_divsteps59", "vg_inv_lin"}
    print('#ifdef __APPLE__\n#define SYM(x) _##x\n#else\n#define SYM(x) x\n#endif\n.text')
    for p in sys.argv[2:]:
        print(extract(p, suffix, names))
