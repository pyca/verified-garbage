p = 2**384 - 2**128 - 2**96 + 2**32 - 1
n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
R = 2**384
def w(x): return ", ".join(hex((x >> (32*i)) & 0xffffffff) for i in range(12))
for nm, m in (("p", p), ("n", n)):
    print(f"static const unsigned RM_{nm}[12] = {{ {w(R % m)} }};")
    print(f"static const unsigned E_{nm}[12] = {{ {w(m - 2)} }};")
