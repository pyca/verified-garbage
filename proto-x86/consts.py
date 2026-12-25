p = 2**384 - 2**128 - 2**96 + 2**32 - 1
n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
R = 2**384
def limbs(x): return [(x >> (28*i)) & (2**28-1) for i in range(14)]
for name, m in (("p", p), ("n", n)):
    print(f"static const mi28 MI_{name} = {{ {{ {', '.join(hex(v) for v in limbs(m))} }},")
    print(f"  {{ {', '.join(hex(v) for v in limbs(R*R % m))} }}, {hex(pow(m, -1, 2**28))} }};")
