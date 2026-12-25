"""NEON block computing V = Y*Z (mod-p congruent, digits normalized) from the state at x0, and the scalar tail that
stores Z' = -V mod p.  Scratch at x0 + 512 (columns), x0 + 800 (digits 21..31), x0 + 1024 (output words)."""
M24 = 2**24 - 1
COL, HI, OUT = 512, 800, 1024
def neon_block():
    I = []
    e = I.append
    # pieces of Y (48) and Z (96): piece k in the low 32 bits of a d register (lane 1 zero)
    def pieces(base, regs_lo, tmp):
        # load words into v23..v28 (d), compute 16 pieces into temporaries then pack
        w = ['v%d' % r for r in (23, 24, 25, 26, 27, 28)]
        for i in range(6): e('ldr d%d, [x0, #%d]' % (int(w[i][1:]), base + 8 * i))
        P = []
        tmpregs = tmp
        for k in range(16):
            r = tmpregs[k]
            i, s = divmod(24 * k, 64)
            if s == 0: e('and %s.8b, %s.8b, v31.8b' % (r, w[i]))
            elif s + 24 <= 64:
                e('ushr d%s, d%s, #%d' % (r[1:], w[i][1:], s)); e('and %s.8b, %s.8b, v31.8b' % (r, r))
            else:
                e('ushr d%s, d%s, #%d' % (r[1:], w[i][1:], s)); e('sli d%s, d%s, #%d' % (r[1:], w[i + 1][1:], 64 - s))
                e('and %s.8b, %s.8b, v31.8b' % (r, r))
            P.append(r)
        return P
    e('movi v31.2d, #0x0000000000ffffff')
    # Y pieces into v0..v15 temporarily, pack into A = v0..v7 (A_i = uzp1(P_i, P_{i+8}))
    tmp = ['v%d' % i for i in range(16)]
    P = pieces(48, None, tmp)
    for i in range(8): e('uzp1 v%d.4s, v%d.4s, v%d.4s' % (i, i, i + 8))
    tmp = ['v%d' % i for i in range(8, 22)] + ['v29', 'v30']
    P = pieces(96, None, tmp)
    # B_j = uzp1(P_j, P_{j+8}) into v8..v15 ; P_j is tmp[j]
    # tmp[j] = v(8+j) for j < 14, tmp[14]=v29, tmp[15]=v30 ; B_j needs P_j (v8+j) and P_{j+8} (tmp[j+8])
    for j in range(8): e('uzp1 v%d.4s, v%d.4s, %s.4s' % (8 + j, 8 + j, tmp[j + 8]))
    Bp = ['v%d' % r for r in (16, 17, 18, 19, 20, 21, 23, 24)]
    for j in range(8): e('ext %s.16b, v%d.16b, v%d.16b, #8' % (Bp[j], 8 + j, 8 + j))
    # columns
    terms = {c: [] for c in range(31)}
    for i in range(8):
        for j in range(8):
            terms[i + j].append(('umlal', 'v%d' % i, 'v%d' % (8 + j)))
            terms[i + j + 16].append(('umlal2', 'v%d' % i, 'v%d' % (8 + j)))
            terms[i + j + 8].append(('umlal', 'v%d' % i, Bp[j]))
            terms[i + j + 8].append(('umlal2', 'v%d' % i, Bp[j]))
    accs = ['v%d' % r for r in (25, 26, 27, 28, 29, 30, 31)]
    for g0 in range(0, 31, 7):
        cols = list(range(g0, min(g0 + 7, 31)))
        lists = [list(terms[c]) for c in cols]
        started = [False] * len(cols)
        while any(lists):
            for q, c in enumerate(cols):
                if lists[q]:
                    op, a, b = lists[q].pop(0)
                    if not started[q]: op = op.replace('umlal', 'umull'); started[q] = True
                    e('%s %s.2d, %s.%s, %s.%s' % (op, accs[q], a, '4s' if op.endswith('2') else '2s', b, '4s' if op.endswith('2') else '2s'))
        for q, c in enumerate(cols): e('str d%s, [x0, #%d]' % (accs[q][1:], COL + 8 * c))
    # reduction, one digit per d register: digits 0..20 in v0..v20, 21..31 in memory, mask v31, temps v21, v23..v30
    e('movi v31.2d, #0x0000000000ffffff')
    prev = None
    for k in range(32):
        if k < 31:
            e('ldr d23, [x0, #%d]' % (COL + 8 * k))
            dst = 'v%d' % k if k <= 20 else 'v24'
            e('and %s.8b, v23.8b, v31.8b' % dst)
            if prev is not None: e('add d%s, d%s, d%s' % (dst[1:], dst[1:], prev[1:]))
            nxt = 'v25' if k % 2 == 0 else 'v26'
            e('ushr d%s, d23, #24' % nxt[1:])
            if k > 20: e('str d24, [x0, #%d]' % (HI + 8 * k))
            prev = nxt
        else:
            e('str d%s, [x0, #%d]' % (prev[1:], HI + 8 * k))
    for j in range(15, -1, -1):
        if 16 + j > 20: e('ldr d23, [x0, #%d]' % (HI + 8 * (16 + j))); t = 'v23'
        else: t = 'v%d' % (16 + j)
        e('shl d24, d%s, #8' % t[1:])
        e('add d%d, d%d, d%s' % (j, j, t[1:])); e('add d%d, d%d, d%s' % (j + 4, j + 4, t[1:]))
        e('add d%d, d%d, d24' % (j + 5, j + 5)); e('sub d%d, d%d, d24' % (j + 1, j + 1))
    def ripple():
        c = None
        for k in range(16):
            if c is not None: e('add d%d, d%d, d%s' % (k, k, c[1:]))
            c = 'v25' if k % 2 == 0 else 'v26'
            e('sshr d%s, d%d, #24' % (c[1:], k)); e('and v%d.8b, v%d.8b, v31.8b' % (k, k))
        return c
    def fold(t):
        e('shl d24, d%s, #8' % t[1:])
        e('add d0, d0, d%s' % t[1:]); e('add d4, d4, d%s' % t[1:]); e('add d5, d5, d24'); e('sub d1, d1, d24')
    # parallel signed carry, descending
    e('movi d16, #0')
    for k in range(15, -1, -1):
        t = 'v23' if k % 2 else 'v24'
        e('sshr d%s, d%d, #24' % (t[1:], k)); e('and v%d.8b, v%d.8b, v31.8b' % (k, k)); e('add d%d, d%d, d%s' % (k + 1, k + 1, t[1:]))
    fold('v16')
    c = ripple(); e('mov v16.8b, %s.8b' % c)
    fold('v16')
    c = ripple()
    e('str d%s, [x0, #%d]' % (c[1:], OUT + 48))
    for i in range(6):
        first = True
        for k in range(16):
            lo, hi = 24 * k, 24 * k + 24
            if hi <= 64 * i or lo >= 64 * i + 64: continue
            sh = lo - 64 * i
            r = 'd27' if first else 'd28'
            if sh > 0: e('shl %s, d%d, #%d' % (r, k, sh))
            elif sh < 0: e('ushr %s, d%d, #%d' % (r, k, -sh))
            else: e('mov v%s.8b, v%d.8b' % (r[1:], k))
            if not first: e('orr v27.8b, v27.8b, v28.8b')
            first = False
        e('str d27, [x0, #%d]' % (OUT + 8 * i))
    return I

P = 2**384 - 2**128 - 2**96 + 2**32 - 1
def movc(reg, v):
    v &= 2**64 - 1
    out = []
    if v == 2**64 - 1: return ['movn %s, #0' % reg]
    first = True
    for sh in range(0, 64, 16):
        part = (v >> sh) & 0xffff
        if part or (first and sh == 48):
            out.append(('movz %s, #%d, lsl #%d' if first else 'movk %s, #%d, lsl #%d') % (reg, part, sh)); first = False
    if first: out.append('movz %s, #0' % reg)
    return out
def words(v, n): return [(v >> (64 * i)) & (2**64 - 1) for i in range(n)]
def scalar_tail():
    I = []
    e = I.append
    N = ['x1', 'x2', 'x3', 'x4', 'x5', 'x6', 'x7']
    for i in range(6): e('ldr %s, [x0, #%d]' % (N[i], OUT + 8 * i))
    e('ldr x7, [x0, #%d]' % (OUT + 48))
    C = ['x8', 'x9', 'x10', 'x11', 'x12', 'x13', 'x14']
    for r, w in zip(C, words(3 * P, 7)): I.extend(movc(r, w))
    # N = 3p - T
    for i in range(7): e('%s %s, %s, %s' % ('subs' if i == 0 else 'sbcs', N[i], C[i], N[i]))
    T = ['x15', 'x16', 'x17', 'x20', 'x21', 'x22', 'x23']
    for m in (2, 1, 1):
        for r, w in zip(C, words(m * P, 7)): I.extend(movc(r, w))
        for i in range(7): e('%s %s, %s, %s' % ('subs' if i == 0 else 'sbcs', T[i], N[i], C[i]))
        for i in range(7): e('csel %s, %s, %s, hs' % (N[i], T[i], N[i]))
    for i in range(6): e('str %s, [x0, #%d]' % (N[i], 96 + 8 * i))
    return I
