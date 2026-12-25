import random, sys
p = 2**384 - 2**128 - 2**96 + 2**32 - 1
n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
R = 2**384
random.seed(int(sys.argv[1]))
cnt = int(sys.argv[2])
for which, m in ((0, p), (1, n)):
    xs = [0, 1, 2, m - 1, m - 2, R % m, (R * R) % m] + [random.randrange(m) for _ in range(cnt - 7)]
    for x in xs:
        y = (R * R * pow(x, -1, m)) % m if x else 0
        print(which, f"{x:096x}", f"{y:096x}")
