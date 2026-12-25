# Constants of the riscv64 prototype inversion (bench/ only): m in 6 words, m and 2^768 mod m in 8 limbs of
# 51 bits each shifted left by 13, and -1/m mod 2^51.
p = 2**384 - 2**128 - 2**96 + 2**32 - 1
n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
def limbs13(v):
    return [((v >> (51 * j)) & (2**51 - 1)) << 13 if j < 7 else (v >> 357) << 13 for j in range(8)]
out = []
for name, m in (("P", p), ("N", n)):
    out.append(f"#define M64_{name} {{" + ", ".join(f"0x{(m >> (64*i)) & (2**64-1):016x}ull" for i in range(6)) + "}")
    out.append(f"#define M13_{name} {{" + ", ".join(f"0x{x:016x}ull" for x in limbs13(m)) + "}")
    out.append(f"#define S13_{name} {{" + ", ".join(f"0x{x:016x}ull" for x in limbs13(pow(2, 768, m))) + "}")
    out.append(f"#define NMINV_{name} 0x{(-pow(m, -1, 2**51)) % 2**51:016x}ull")
open("consts.h", "w").write("\n".join(out) + "\n")
