"""Exceptional scalars of v6-sqr's addition order ((16,6,4) comb, two chains, two phases, A + 2B).
Bits: B = k + c0, eps_p = 2 b_p - 1, p = 4 q + r (q = 6 c + t, comb c, tooth t, round r).
Units: multiples of the table's base point; an addition is degenerate iff n | z, or n | z - d (doubling case);
n | z + d (result O) is reported too."""
import random, sys
p = 2**384 - 2**128 - 2**96 + 2**32 - 1
n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
c0 = (2**384 - 1 - n) // 2
K1_MAIN = 13134002065464826404093013366714537935026579756821815555981770584050816621941230121697002437147385314856732686209741
def eps(B, pp): return 1 if (B >> pp) & 1 else -1
def dig(B, c, r): return sum(eps(B, 4 * (6 * c + t) + r) * 16 ** (6 * c + t) for t in range(6))
def Lr(B, r, j): return sum(dig(B, c, r) for c in range(j))
def events(k):
    """(label, z, d) for every addition (d = None: a doubling or a full addition's operand check)."""
    B = k + c0; assert 0 <= B < 2**384
    R = [Lr(B, r, 16) for r in range(4)]
    ev = []
    for (ch, r) in (('A', 2), ('B', 3)):            # phase 1: acc = digit 0, then madds j = 1..15
        for j in range(1, 16): ev.append((f'ph1 {ch} j={j}', Lr(B, r, j), dig(B, j, r)))
        ev.append((f'dbl2 {ch} (x2)', R[r], None)); ev.append((f'dbl2 {ch} second', 2 * R[r], None))
    for (ch, r, hi) in (('A', 0, 2), ('B', 1, 3)):  # phase 2: madds j = 0..15 onto 4 R_hi
        for j in range(16): ev.append((f'ph2 {ch} j={j}', 4 * R[hi] + Lr(B, r, j), dig(B, j, r)))
    Aend, Bend = 4 * R[2] + R[0], 4 * R[3] + R[1]
    ev.append(('dbl3 B', Bend, None))
    ev.append(('sum A + 2B', Aend, 2 * Bend))        # full addition: A, 2B nonzero and A != 2B
    assert Aend + 2 * Bend == 2 * k - n
    return ev
def bad(k):
    out = []
    for lab, z, d in events(k):
        if z % n == 0: out.append((lab, 'z=0'))
        if d is not None:
            if d % n == 0: out.append((lab, 'd=0'))
            if (z - d) % n == 0: out.append((lab, 'z=d'))
            if (z + d) % n == 0: out.append((lab, 'z=-d'))
    return out
# --- the only candidates: A_end - 2 B_end = D = 5 S + 2 W = +-n (see the spec, 5.3) ---
S = (2**384 - 1) // 15
cands = []
for sg in (1, -1):
    W = (sg * n - 5 * S); assert W % 2 == 0; W //= 2
    digs = []; w = W
    for q in range(96):
        m = w % 16                       # digit set [-10, 5] is a complete residue system mod 16
        dq = m if m <= 5 else m - 16
        digs.append(dq); w = (w - dq) // 16
    ok = (w == 0)
    # nibble from w_q = b0 - 2 b1 + 4 b2 - 8 b3 (base -2, unique for w in [-10, 5])
    tab = {b0 - 2*b1 + 4*b2 - 8*b3: b0 + 2*b1 + 4*b2 + 8*b3 for b0 in (0,1) for b1 in (0,1) for b2 in (0,1) for b3 in (0,1)}
    assert sorted(tab) == list(range(-10, 6))
    Bv = sum(tab[dq] << (4 * q) for q, dq in enumerate(digs)) if ok else None
    k = Bv - c0 if ok else None
    print(f'D = {"+" if sg > 0 else "-"}n: base-16 digits in [-10,5] exist: {ok}; B = {hex(Bv) if ok else None}; k = {k}; 0<k<n: {ok and 0 < k < n}')
    if ok and 0 < k < n: cands.append(k)
print('candidates', cands, ' main k1 / n-k1 match:', [c in (K1_MAIN, n - K1_MAIN) for c in cands])
for k in cands: print('k', k, 'bad events:', bad(k))
# --- simulation over random and edge scalars ---
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
ks = list(range(1, 300)) + [n - x for x in range(1, 300)] + [rnd.randrange(1, n) for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 2000)]
ks += [K1_MAIN, n - K1_MAIN]
nb = [(k, b) for k in ks if (b := bad(k))]
print('simulated', len(ks), 'scalars; with a degenerate event:', [(k == K1_MAIN, k == n - K1_MAIN, b) for k, b in nb])
