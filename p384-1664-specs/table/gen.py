#!/usr/bin/env python3
"""Generate P-384's signed-comb tables and their kernel-checked certificates.

Writes, for a shape (nc combs of t teeth, s rounds),
  lean/VerifiedGarbage/Impl/P384/<File>Table.lean   (the tables, affine, nat_pairs%)
  lean/VerifiedGarbage/Proof/P384/<File>.lean       (the certificate)
from P-384's constants in lean/VerifiedGarbage/Spec/P384.lean, and checks in
Python everything `hambChecks` (Proof/Weierstrass/HambCheck.lean) checks, the
exceptional scalars' chains (`mulChainOk`) and the first digit's Lo/Hi facts.

Usage:
  gen.py --shape hcomb64 --out DIR      the new (16,6,4) shape
  gen.py --shape hcomb6  --out DIR      regenerate the existing (32,6,2) shape
  gen.py --shape hcomb5  --out DIR      regenerate the existing (11,7,5) shape
  gen.py --verify-only --shape S        only run the checks
  --brute                               also brute-force the Lo/Hi statements
DIR is a repository root (files go to DIR/lean/VerifiedGarbage/...).
"""

import argparse
import os
import re
import sys

REPO = '/home/user/verified-garbage'
SPEC = os.path.join(REPO, 'lean/VerifiedGarbage/Spec/P384.lean')


# --------------------------------------------------------------------------
# The curve

def load_curve():
    src = open(SPEC).read()
    pexpr = re.search(r'def p : Nat := ([0-9 ^+\-]+)\n', src).group(1)
    assert re.fullmatch(r'[0-9 ^+\-]+', pexpr)
    p = eval(pexpr.replace('^', '**'))
    n = int(re.search(r'def n : Nat :=\s*([0-9]+)', src).group(1))
    b = int(re.search(r'b := 0x([0-9a-f]+)', src).group(1), 16)
    gx = int(re.search(r'gx := 0x([0-9a-f]+)', src).group(1), 16)
    gy = int(re.search(r'gy := 0x([0-9a-f]+)', src).group(1), 16)
    assert 'a := p - 3' in src
    return dict(p=p, n=n, a=p - 3, b=b, gx=gx, gy=gy)


C = load_curve()
P_, N_, A_ = C['p'], C['n'], C['a']
G = (C['gx'], C['gy'])


def on_curve(q):
    x, y = q
    return (y * y - (x * x * x + A_ * x + C['b'])) % P_ == 0


def neg(q):
    return None if q is None else (q[0], (P_ - q[1]) % P_)


def add(u, v):
    if u is None:
        return v
    if v is None:
        return u
    x1, y1 = u
    x2, y2 = v
    if x1 == x2:
        if (y1 + y2) % P_ == 0:
            return None
        lam = (3 * x1 * x1 + A_) * pow(2 * y1, -1, P_) % P_
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P_) % P_
    x3 = (lam * lam - x1 - x2) % P_
    return (x3, (lam * (x1 - x3) - y1) % P_)


def mul(k, q):
    r = None
    for bit in bin(k)[2:] if k > 0 else '':
        r = add(r, r)
        if bit == '1':
            r = add(r, q)
    return r


# Jacobian scalar multiplication, for speed only (results are checked affinely).
def jmul(k, q):
    k %= N_
    if k == 0:
        return None
    X, Y, Z = 0, 1, 0
    qx, qy = q
    for bit in bin(k)[2:]:
        # double
        if Z != 0:
            YY = Y * Y % P_
            S = 4 * X * YY % P_
            ZZ = Z * Z % P_
            M = 3 * (X - ZZ) * (X + ZZ) % P_
            X3 = (M * M - 2 * S) % P_
            Y3 = (M * (S - X3) - 8 * YY * YY) % P_
            Z = 2 * Y * Z % P_
            X, Y = X3, Y3
        if bit == '1':
            if Z == 0:
                X, Y, Z = qx, qy, 1
            else:
                ZZ = Z * Z % P_
                U2 = qx * ZZ % P_
                S2 = qy * ZZ * Z % P_
                H = (U2 - X) % P_
                R = (S2 - Y) % P_
                if H == 0:
                    if R == 0:
                        return mul(k, q)  # rare: fall back
                    X, Y, Z = 0, 1, 0
                    continue
                HH = H * H % P_
                HHH = H * HH % P_
                V = X * HH % P_
                X3 = (R * R - HHH - 2 * V) % P_
                Y3 = (R * (V - X3) - Y * HHH) % P_
                Z = Z * H % P_
                X, Y = X3, Y3
    if Z == 0:
        return None
    zi = pow(Z, -1, P_)
    return (X * zi * zi % P_, Y * zi * zi * zi % P_)


# --------------------------------------------------------------------------
# The Lean checks, transcribed (Proof/Weierstrass/Law.lean, HambCheck.lean)

def chordOk(p, x1, y1, x2, y2, x3, y3):
    return (x1 != x2 and
            (x3 + x1 + x2) * ((x2 + p - x1) * (x2 + p - x1)) % p == (y2 + p - y1) * (y2 + p - y1) % p and
            (y3 + y1) * (x2 + p - x1) % p == (y2 + p - y1) * (x1 + p - x3) % p)


def tangentOk(p, a, x1, y1, x3, y3):
    return (2 * y1 % p != 0 and
            (x3 + 2 * x1) * (2 * y1 * (2 * y1)) % p == (3 * x1 * x1 + a) * (3 * x1 * x1 + a) % p and
            (y3 + y1) * (2 * y1) % p == (3 * x1 * x1 + a) * (x1 + p - x3) % p)


def negN(p, q):
    return (q[0], (p - q[1]) % p)


def getD(l, i, d):
    return l[i] if i < len(l) else d


def hPw(pw, L, q):
    return getD(getD(pw, q // L, []), q % L, (0, 0))


def log2(m):
    return m.bit_length() - 1 if m > 0 else 0


def hambChecks(nc, t, s, nb, gh, pw, zs, tbl):
    """`hambChecks` of Proof/Weierstrass/HambCheck.lean, with `ladZero` (the
    certificate reuses `hcombChecks`'s) replaced by `[n]P = O` directly."""
    p, a, n = P_, A_, N_
    L = t * s
    Nq = nc * L
    lt = lambda q: q[0] < p and q[1] < p
    ok = lt(gh) and on_curve(gh) and n < 2 ** nb
    ok = ok and jmul(n, gh) is None and mul(n, gh) is None
    ok = ok and 2 <= t and 1 <= s and 1 <= nc
    ok = ok and hPw(pw, L, 0) == gh and hPw(pw, L, 1) == G
    ok = ok and all(lt(hPw(pw, L, q)) for q in range(Nq))
    ok = ok and all(tangentOk(p, a, *hPw(pw, L, q), *hPw(pw, L, q + 1)) for q in range(Nq - 1))
    ok = ok and len(tbl) == nc
    if not ok:
        return False
    for c in range(nc):
        row = getD(tbl, c, [])
        z = getD(zs, c, [])
        q0 = c * t * s
        if not (len(row) == 2 ** (t - 1) and all(map(lt, row)) and len(z) == t and all(map(lt, z))):
            return False
        if getD(z, 0, (0, 0)) != hPw(pw, L, q0 + (t - 1) * s):
            return False
        for j in range(t - 1):
            zj = getD(z, j, (0, 0))
            ng = negN(p, hPw(pw, L, q0 + j * s))
            zj1 = getD(z, j + 1, (0, 0))
            if not chordOk(p, zj[0], zj[1], ng[0], ng[1], zj1[0], zj1[1]):
                return False
        if getD(z, t - 1, (0, 0)) != getD(row, 0, (0, 0)):
            return False
        for m1 in range(2 ** (t - 1) - 1):
            m = m1 + 1
            u = getD(row, m - 2 ** log2(m), (0, 0))
            v = hPw(pw, L, q0 + log2(m) * s + 1)
            w = getD(row, m, (0, 0))
            if not chordOk(p, u[0], u[1], v[0], v[1], w[0], w[1]):
                return False
    return True


def mulChainOk(k, chain, r):
    """`mulChainOk` of Proof/Weierstrass/HambCheck.lean."""
    p, a = P_, A_
    for (d, q) in chain:
        if not (k != 0 and d[0] < p and tangentOk(p, a, q[0], q[1], d[0], d[1])):
            return False
        if k % 2 == 0:
            if r != d:
                return False
        else:
            if not (d[0] < p and G[0] < p and d[1] < p and r[0] < p and
                    chordOk(p, d[0], d[1], G[0], G[1], r[0], r[1])):
                return False
        k //= 2
        r = q
    return k == 1 and r == G


# --------------------------------------------------------------------------
# The comb's values (Proof/Weierstrass/Hamburg.lean)

def hSv(s, m, k):
    if k == 0:
        return 0
    return (2 * (m % 2) - 1) + 2 ** s * hSv(s, m // 2, k - 1)


def hVal(t, s, c, m):
    return 2 ** (c * t * s) * (2 ** ((t - 1) * s) + hSv(s, m, t - 1))


def hDig(B, t, s, c, i):
    return sum((1 if (B >> ((c * t + j) * s + i)) & 1 else -1) * 2 ** ((c * t + j) * s) for j in range(t))


def stride_bits(s, L, B):
    """`strideBits s L B` (HambDec's `evBits` for s = 2)."""
    return sum(((B >> (j * s)) & 1) << j for j in range(L))


def stride_dig(t, s, c, e):
    return sum((1 if (e >> (c * t + j)) & 1 else -1) * 2 ** ((c * t + j) * s) for j in range(t))


# --------------------------------------------------------------------------
# A shape's data

class Shape:
    def __init__(self, name, File, nc, t, s, pw_mode, exc, suffix, title, cert_title_extra, digits=False):
        self.name, self.File, self.nc, self.t, self.s = name, File, nc, t, s
        # `exc`: the last addition fails for `K` and `n - K` (hcomb6); `digits`:
        # it fails for no scalar below `n`, which the certificate proves.
        self.digits = digits
        self.pw_mode, self.exc, self.suffix = pw_mode, exc, suffix
        self.title, self.cert_title_extra = title, cert_title_extra
        self.L = t * s
        self.N = nc * t * s
        # The bits the comb reads (`Cfg.hcombN`), and the offset `c₀` (`Cfg.hcombC0`).
        nbits = 384
        self.hnc = (nbits + t * s - 1) // (t * s)
        self.hN = t * s * self.hnc
        self.c0 = (2 ** self.hN - 1 - N_) // 2


SHAPES = {
    'hcomb6': Shape('hcomb6', 'HComb6', 32, 6, 2, 'own', True, '', None, None),
    'hcomb5': Shape('hcomb5', 'HComb5', 11, 7, 5, 'reuse', False, '', ', in 5 rounds', ' in 5 rounds'),
    'hcomb64': Shape('hcomb64', 'HComb64', 16, 6, 4, 'reuse', False, '',
                     ' of 6 teeth, in 4 rounds', ' of 6 teeth, in 4 rounds', digits=True),
}

HALF = (N_ + 1) // 2
PH = mul(HALF, G)  # P = [(n + 1) / 2]G


def powers(count):
    pw = [PH]
    for _ in range(count - 1):
        pw.append(add(pw[-1], pw[-1]))
    return pw


def build(sh):
    npw = max(sh.N, 392)  # hcombPw (Proof/P384/HComb.lean) has 392
    pwflat = powers(npw)
    assert pwflat[1] == G
    L = sh.L
    pw_rows = [pwflat[r * L:(r + 1) * L] for r in range(sh.nc)]
    # hcombPw: rows of 14, 28 rows
    hcomb_pw = [pwflat[r * 14:(r + 1) * 14] for r in range(28)]
    tbl, zs = [], []
    for c in range(sh.nc):
        q0 = c * sh.t * sh.s
        row = [None] * 2 ** (sh.t - 1)
        z = [pwflat[q0 + (sh.t - 1) * sh.s]]
        for j in range(sh.t - 1):
            z.append(add(z[-1], neg(pwflat[q0 + j * sh.s])))
        row[0] = z[-1]
        for m in range(1, 2 ** (sh.t - 1)):
            b = log2(m)
            row[m] = add(row[m - 2 ** b], pwflat[q0 + b * sh.s + 1])
        # Independent check of each entry against its definition.
        for m in range(2 ** (sh.t - 1)):
            assert row[m] == jmul(hVal(sh.t, sh.s, c, m) % N_ * HALF % N_, G), (c, m)
        tbl.append(row)
        zs.append(z)
    if sh.pw_mode == 'reuse':
        flat = [q for r in hcomb_pw for q in r]
        pw_rows = [flat[L * r:L * r + L] for r in range(sh.nc)]
    return dict(pwflat=pwflat, pw_rows=pw_rows, hcomb_pw=hcomb_pw, tbl=tbl, zs=zs)


def exceptions(sh):
    """The scalars k < n whose first digit d has n | k - d: k = d + base for
    base 0 (d >= 0) or n, by the patterns e of the t bits 0, s, …, (t-1)s of
    k + c₀ (the check of `firstDigit_neS`)."""
    lo, hi = [], []
    for e in range(2 ** sh.t):
        d = stride_dig(sh.t, sh.s, 0, e)
        for base, out in ((0, lo), (N_, hi)):
            if d + base >= 0 and stride_bits(sh.s, sh.t, (d + base) + sh.c0) == e:
                out.append(d)
    return lo, hi


def chain(K):
    out = []
    k = K
    while k > 1:
        q = mul(k // 2, G)
        out.append((add(q, q), q))
        k //= 2
    return out


# --------------------------------------------------------------------------
# Lean text

def pair(q):
    return '(%d, %d)' % q


def nat_pairs_block(defname, pts):
    lines = ['def %s : List (Nat × Nat) := nat_pairs%% [' % defname]
    for i, q in enumerate(pts):
        lines.append('  ' + pair(q) + (']' if i == len(pts) - 1 else ','))
    return '\n'.join(lines) + '\n'


def list_of_defs(defname, names):
    return 'def %s : List (List (Nat × Nat)) := [\n  %s]\n' % (defname, ', '.join(names))


def table_file(sh, D, K):
    nm, t, s, nc = sh.name, sh.t, sh.s, sh.nc
    title = sh.title or ''
    out = []
    out.append('module\n\npublic import VerifiedGarbage.Impl.NatPairs\n\n')
    out.append('/-! # p384: the signed comb\'s tables%s\n\n' % title)
    out.append('`%d` combs of `%d` teeth `%d` bits apart (`Proof/Weierstrass/Hamburg.lean`):\n' % (nc, t, s))
    out.append('table `c` holds, for `m < %d`, `[2^(%d c) (2^(%d) + Σ_{j<%d} (2 m_j - 1) 2^(%d j))]P`\n'
               % (2 ** (t - 1), t * s, (t - 1) * s, t - 1, s))
    out.append('for `P = [(n + 1) / 2]G`, affine. `Proof/P384/%s.lean` checks them\nagainst the curve.\n-/\n\n' % sh.File)
    out.append('@[expose] public section\n\n')
    out.append('-- The interpreter looks up each constant extracted from a table at every evaluation of it.\n')
    out.append('set_option compiler.extract_closed false\n\n')
    out.append('namespace VG.Impl.P384\n\n')
    if sh.exc:
        gk = mul(K, G)
        out.append('/-- `[%d]G`, affine: the signed comb\'s last addition fails for `k = %d` and\n' % (K, K))
        out.append('`n - %d` (`Proof/P384/%s.lean`), whose `[k]G` are it and its\nreflection. -/\n' % (K, sh.File))
        out.append('def %sG%d : Nat × Nat :=\n  (%d,\n    %d)\n\n\n' % (nm, K, gk[0], gk[1]))
    for c in range(nc):
        out.append(nat_pairs_block('%sT%d' % (nm, c), D['tbl'][c]))
        out.append('\n')
    if sh.exc:
        out.append('/-- The tables, comb by comb. -/\n')
    out.append(list_of_defs(nm, ['%sT%d' % (nm, c) for c in range(nc)]))
    out.append('\n\n' if sh.exc else '\n')
    out.append('end VG.Impl.P384\n')
    return ''.join(out)


def exc_text(sh, K, Kc, chainK):
    """The exceptional scalars' chain, `[K]G`, `[n - K]G` (hcomb6's text)."""
    nm, sf = sh.name, sh.suffix
    out = []
    out.append('/-- The steps of `Spec.Weierstrass.mul %d G`, from the top: each double and\n' % K)
    out.append('the multiple it doubles (`mulChainOk`). -/\n')
    out.append('def g%dChain%s : List ((Nat × Nat) × (Nat × Nat)) :=\n' % (K, sf))
    for i, (d, q) in enumerate(chainK):
        out.append(('  [(' if i == 0 else '  (') + pair(d) + ', ' + pair(q) + ')' +
                   (']' if i == len(chainK) - 1 else ',') + '\n')
    out.append('\n')
    out.append('theorem g%dCheck%s : mulChainOk Spec.P384.curve %d g%dChain%s Impl.P384.%sG%d = true := by\n'
               % (K, sf, K, K, sf, nm, K))
    out.append('  decide +kernel\n\n')
    out.append('/-- `[%d]G` and `[n - %d]G`, which the signed comb\'s last addition cannot\n' % (K, K))
    out.append('give: the code sets them after it. -/\n')
    out.append('theorem mul%d%s (hL : Law Spec.P384.curve) :\n' % (K, sf))
    out.append('    mul %d (G Spec.P384.curve) = ptN Spec.P384.curve Impl.P384.%sG%d :=\n' % (K, nm, K))
    out.append('  mul_of_chain hL g%dCheck%s\n\n' % (K, sf))
    out.append('theorem mulN%d%s (hL : Law Spec.P384.curve) :\n' % (K, sf))
    out.append('    mul (Spec.P384.curve.n - %d) (G Spec.P384.curve) =\n' % K)
    out.append('      ptN Spec.P384.curve (Impl.P384.%sG%d.1, Spec.P384.curve.p - Impl.P384.%sG%d.2) := by\n'
               % (nm, K, nm, K))
    out.append('  have hT := %sOk hL\n' % nm)
    out.append('  rw [mul_n_sub_of_half hL hT.onP hT.dbl hT.ord (by decide +kernel), mul%d%s hL, '
               'negPt_ptN (by decide +kernel)]\n' % (K, sf))
    out.append('  exact congrArg (ptN Spec.P384.curve) (by decide +kernel)\n\n')
    return ''.join(out)


def lohi_text(sh, K, bound, fd):
    nm, t, s, c0 = sh.name, sh.t, sh.s, sh.c0
    out = []
    out.append('/-- The comb\'s first digit `d` (of `B = k + c₀`, `c₀ = (2^384 - 1 - n) / 2`)\n')
    out.append('is `k` only for `k = %d`, ... -/\n' % K)
    out.append('theorem %sLo : ∀ k < %d, k ≠ %d → hDig (k + %d) %d %d 0 0 ≠ (k : Int) := by\n'
               % (nm, bound, K, c0, t, s))
    out.append('  intro k _ h\n  rw [← Int.sub_zero (k : Int)]\n')
    out.append('  exact %s 0 (fun d => d = %d) (by decide +kernel) (by omega)\n\n' % (fd, K))
    out.append('/-- ... and `k - n` only for `k = n - %d`. -/\n' % K)
    out.append('theorem %sHi : ∀ j < %d, j ≠ %d →\n' % (nm, bound, K - 1))
    out.append('    hDig (Spec.P384.curve.n - 1 - j + %d) %d %d 0 0 ≠ ((Spec.P384.curve.n - 1 - j : Nat) : Int) - '
               'Spec.P384.curve.n := by\n' % (c0, t, s))
    out.append('  intro j hj h\n')
    out.append('  exact %s Spec.P384.curve.n (fun d => d = -%d) (by decide +kernel) (by\n' % (fd, K))
    out.append('    have hn : %d < Spec.P384.curve.n := by decide +kernel\n' % bound)
    out.append('    omega)\n\n')
    return ''.join(out)


STRIDE_LEMMAS = '''/-! ## The first digit

The comb's first digit is that of bits `0, s, …, (t - 1) s` of `B`
(`strideBits`): `Proof/Weierstrass/HambDec.lean`'s `evBits`, `evDig` and
`firstDigit_ne` for any stride `s`, not only `2`. -/

/-- The bits `0, s, 2 s, …` of `B`, `L` of them. -/
def strideBits (s : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, B => B % 2 + 2 * strideBits s L (B / 2 ^ s)

theorem strideBits_lt (s : Nat) : ∀ L B, strideBits s L B < 2 ^ L
  | 0, _ => Nat.one_pos
  | L + 1, B => by
    have := strideBits_lt s L (B / 2 ^ s)
    rw [strideBits, Nat.pow_succ]
    omega_using [this]

theorem testBit_strideBits (s : Nat) : ∀ L B m, m < L → (strideBits s L B).testBit m = B.testBit (m * s)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, B, 0, _ => by
    rw [strideBits, Nat.zero_mul, Nat.testBit_zero, Nat.testBit_zero,
      show (B % 2 + 2 * strideBits s L (B / 2 ^ s)) % 2 = B % 2 by omega_using []]
  | L + 1, B, m + 1, h => by
    rw [strideBits, Nat.testBit_add_one,
      show (B % 2 + 2 * strideBits s L (B / 2 ^ s)) / 2 = strideBits s L (B / 2 ^ s) by omega_using [],
      testBit_strideBits s L (B / 2 ^ s) m (by omega_using [h]), Nat.testBit_div_two_pow,
      show m * s + s = (m + 1) * s from (Nat.succ_mul m s).symm]

/-- Comb `c`'s digit in round `0`, with `t` teeth `s` apart, from the bits
`c t, …, c t + t - 1` of `e` (those `strideBits` gives). -/
def strideDig (t s c e : Nat) : Int :=
  isum (fun j => (if e.testBit (c * t + j) then 1 else -1) * 2 ^ ((c * t + j) * s)) t

theorem hDig_strideBits {t s c L : Nat} (B : Nat) (h : c * t + t ≤ L) :
    hDig B t s c 0 = strideDig t s c (strideBits s L B) := by
  unfold hDig strideDig
  refine isum_congr fun j hj => ?_
  rw [testBit_strideBits s L B (c * t + j) (by omega_using [h, hj]), Nat.add_zero]
  rfl

/-- If the first digit of `k + c₀` is `k - base`, its value `d` determines
`k = d + base`: check the possible digits by their `t` bits instead of
enumerating the whole interval of scalars. -/
theorem firstDigit_neS {t s c0 k : Nat} (base : Nat) (allowed : Int → Prop)
    (check : ∀ e < 2 ^ t, let d := strideDig t s 0 e
      0 ≤ d + base → strideBits s t ((d + base).toNat + c0) = e → allowed d)
    (exclude : ¬ allowed ((k : Int) - base)) :
    hDig (k + c0) t s 0 0 ≠ (k : Int) - base := by
  rw [hDig_strideBits (L := t) _ (by omega_using [])]
  intro he
  have h := check _ (strideBits_lt s t (k + c0))
  dsimp only at h
  rw [he, Int.sub_add_cancel, Int.toNat_natCast] at h
  exact exclude (h (Int.natCast_nonneg _) rfl)

'''


def bound_text(sh, maxd):
    t, s = sh.t, sh.s
    out = ['/-- The first digit of a comb of %d teeth %d bits apart is at most `%d`. -/\n' % (t, s, maxd)]
    out.append('theorem hDig%d%d_le (B : Nat) : -%d ≤ hDig B %d %d 0 0 ∧ hDig B %d %d 0 0 ≤ %d := by\n'
               % (t, s, maxd, t, s, t, s, maxd))
    for j in range(t):
        out.append('  have e%d := hEps_pm B ((0 * %d + %d) * %d + 0)\n' % (j, t, j, s))
    out.append('  simp only [hDig, isum]\n  omega\n\n')
    return ''.join(out)


def nofail_text(sh, maxd, hi):
    nm, t, s, c0 = sh.name, sh.t, sh.s, sh.c0
    assert len(hi) == 1
    out = []
    out.append('/-- The comb\'s first digit `d` (of `B = k + c₀`, `c₀ = (2^384 - 1 - n) / 2`)\n')
    out.append('is never `k`, ... -/\n')
    out.append('theorem %sLo : ∀ k, hDig (k + %d) %d %d 0 0 ≠ (k : Int) := by\n' % (nm, c0, t, s))
    out.append('  intro k\n  rw [← Int.sub_zero (k : Int)]\n')
    out.append('  exact firstDigit_neS 0 (fun _ => False) (by decide +kernel) not_false\n\n')
    out.append('/-- ... nor `k - n` for `k < n`: the one digit `d` of `B = n + d + c₀` is\n')
    out.append('`d = %d`, for `k = n + d` past `n`. -/\n' % hi[0])
    out.append('theorem %sHi : ∀ j,\n' % nm)
    out.append('    hDig (Spec.P384.curve.n - 1 - j + %d) %d %d 0 0 ≠ ((Spec.P384.curve.n - 1 - j : Nat) : Int) - '
               'Spec.P384.curve.n := by\n' % (c0, t, s))
    out.append('  intro j\n')
    out.append('  exact firstDigit_neS Spec.P384.curve.n (fun d => d = %d) (by decide +kernel) (by omega)\n\n' % hi[0])
    out.append('/-- The signed comb\'s last addition is of distinct points for every scalar\n')
    out.append('(`HCombJFacts.hsafe`): the first digit `d`, at most `%d`, is `k mod n` for no `k < n`. -/\n' % maxd)
    out.append('theorem %sSafe : ∀ k < Spec.P384.curve.n,\n' % nm)
    out.append('    ¬ (Spec.P384.curve.n : Int) ∣ ((k : Int) - hDig (k + %d) %d %d 0 0) := by\n' % (c0, t, s))
    out.append('  intro k hk ⟨m, hm⟩\n')
    out.append('  have hi := %sHi (Spec.P384.curve.n - 1 - k)\n' % nm)
    out.append('  rw [show Spec.P384.curve.n - 1 - (Spec.P384.curve.n - 1 - k) = k by omega] at hi\n')
    out.append('  have en : Spec.P384.curve.n = %d := by decide +kernel\n' % N_)
    out.append('  rw [en] at hk hm hi\n')
    out.append('  obtain ⟨b1, b2⟩ := hDig%d%d_le (k + %d)\n' % (t, s, c0))
    out.append('  have hm01 : m = 0 ∨ m = 1 := by omega\n')
    out.append('  rcases hm01 with rfl | rfl\n')
    out.append('  · exact %sLo k (by omega)\n' % nm)
    out.append('  · exact hi (by omega)\n\n')
    return ''.join(out)


def cert_file(sh, D, K):
    nm, t, s, nc, L, F = sh.name, sh.t, sh.s, sh.nc, sh.L, sh.File
    out = []
    if sh.pw_mode == 'own':
        # hcomb6's layout.
        out.append('module\n\n')
        out.append('import VerifiedGarbage.Proof.P384.HComb\n')
        out.append('import VerifiedGarbage.Proof.Weierstrass.HambDec\n')
        out.append('public import VerifiedGarbage.Impl.P384.%sTable\n' % F)
        out.append('public import VerifiedGarbage.Proof.Weierstrass.HambCheck\n')
        out.append('public import VerifiedGarbage.Spec.P384\n\n')
        out.append('/-! # p384: kernel-checked certificate of the signed comb\'s tables\n\n')
        out.append('`P = [(n + 1) / 2]G` (`%sP`), its powers `[2^q]P` for `q < %d`\n' % (nm, sh.N))
        out.append('(`%sPw`, rows of `%d`) and the partial sums of each comb\'s entry `0`\n' % (nm, L))
        out.append('(`%sZs`): `hambChecks` (`Proof/Weierstrass/HambCheck.lean`), evaluated by\n' % nm)
        out.append('the kernel, gives `HambOk` for `Impl.P384.%s`.\n-/\n\n' % nm)
        out.append('-- separate module: the tables\' certificate, the curve\'s and not the target\'s, which other '
                   'targets\' combs\n-- of the same tables can share, and which the kernel checks once, not with '
                   'every change to a proof\n-- that uses it.\n\n')
        out.append('@[expose] public section\n\n\n')
        out.append('namespace VG.Proof.P384\n\nopen Spec.Weierstrass Weierstrass\n\n')
        out.append('def %sP : Nat × Nat := %s\n\n\n' % (nm, pair(PH)))
        for r in range(nc):
            out.append(nat_pairs_block('%sPwR%d' % (nm, r), D['pw_rows'][r]))
            out.append('\n')
        out.append(list_of_defs('%sPw' % nm, ['%sPwR%d' % (nm, r) for r in range(nc)]))
        out.append('\n')
        gh, ghsimp = '%sP' % nm, ' show %sP = hcombP from rfl,' % nm
    else:
        # hcomb5's layout: the powers of Proof/P384/HComb.lean.
        out.append('module\n\n')
        out.append('-- separate module: the kernel\'s check of the tables takes seconds, which no change to the '
                   'multiplication\'s proof should repeat\n\n')
        if sh.exc or sh.digits:
            out.append('import VerifiedGarbage.Proof.Framework.Omega\n')
            out.append('import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo\n')
        out.append('public import VerifiedGarbage.Impl.P384.%sTable\n' % F)
        out.append('public import VerifiedGarbage.Proof.P384.HComb\n')
        if sh.exc or sh.digits:
            out.append('public import VerifiedGarbage.Proof.Weierstrass.HambCheck\n')
            out.append('public import VerifiedGarbage.Spec.P384\n')
        out.append('\n')
        out.append('/-! # p384: kernel-checked certificate of the signed comb\'s tables%s\n\n' % sh.cert_title_extra)
        if sh.digits:
            out.append('The powers `[2^q]P` of `Proof/P384/HComb.lean` in rows of `%d` (`%sPw`)\n' % (L, nm))
            out.append('and the partial sums of each comb\'s entry `0` (`%sZs`): `hambChecks`\n' % nm)
            out.append('(`Proof/Weierstrass/HambCheck.lean`), evaluated by the kernel, gives `HambOk`\n')
            out.append('for `Impl.P384.%s`. The comb\'s first digit `d`, of the bits `0, %d, …, %d`\n'
                       % (nm, s, (t - 1) * s))
            out.append('of `k + c₀` (`strideBits`), is never `k mod n` for `k < n` (`%sSafe`): unlike\n' % nm)
            out.append('two rounds\' (`Proof/P384/HComb6.lean`), the comb\'s last addition fails for no\n')
            out.append('scalar, and the code sets none after it.\n-/\n\n')
        else:
            out.append('The powers `[2^q]P` of `Proof/P384/HComb.lean` in rows of `%d` (`%sPw`)\n' % (L, nm))
            out.append('and the partial sums of each comb\'s entry `0` (`%sZs`): `hambChecks`\n' % nm)
            out.append('(`Proof/Weierstrass/HambCheck.lean`), evaluated by the kernel, gives `HambOk`\n')
            out.append('for `Impl.P384.%s`.\n-/\n\n' % nm)
        out.append('@[expose] public section\n\n')
        out.append('namespace VG.Proof.P384\n\nopen Spec.Weierstrass Weierstrass\n\n')
        out.append('/-- The powers, in rows of `%d`. -/\n' % L)
        out.append('def %sPw : List (List (Nat × Nat)) := (List.range %d).map fun r => '
                   '(hcombPw.flatten.drop (%d * r)).take %d\n\n' % (nm, nc, L, L))
        gh, ghsimp = 'hcombP', ''
    for c in range(nc):
        out.append(nat_pairs_block('%sZsR%d' % (nm, c), D['zs'][c]))
        out.append('\n')
    out.append(list_of_defs('%sZs' % nm, ['%sZsR%d' % (nm, c) for c in range(nc)]))
    out.append('\n\n' if sh.pw_mode == 'own' else '\n')
    out.append('theorem %sChecks : hambChecks Spec.P384.curve %d %d %d 384 %s %sPw %sZs Impl.P384.%s = true := by\n'
               % (nm, nc, t, s, gh, nm, nm, nm))
    out.append('  simp only [hambChecks,%s\n    ladZero_of_hambChecks hcombChecks, Bool.and_true]\n' % ghsimp)
    out.append('  decide +kernel\n\n')
    out.append('theorem %sOk (hL : Law Spec.P384.curve) :\n' % nm)
    out.append('    HambOk Spec.P384.curve (ptN Spec.P384.curve %s) %d %d %d Impl.P384.%s :=\n' % (gh, nc, t, s, nm))
    out.append('  hambOk_of_check hL %sChecks\n\n' % nm)
    if sh.digits:
        maxd = sum(2 ** (j * s) for j in range(t))
        out.append(STRIDE_LEMMAS)
        out.append(bound_text(sh, maxd))
        out.append(nofail_text(sh, maxd, HI))
    if sh.exc:
        maxd = sum(2 ** (j * s) for j in range(t))
        out.append(exc_text(sh, K, None, chain(K)))
        if s == 2:
            out.append(lohi_text(sh, K, maxd + 1, 'firstDigit_ne'))
        else:
            out.append(STRIDE_LEMMAS)
            out.append(bound_text(sh, maxd))
            out.append(lohi_text(sh, K, maxd + 1, 'firstDigit_neS'))
    out.append('end VG.Proof.P384\n')
    return ''.join(out)


# --------------------------------------------------------------------------

def verify(sh, D, brute):
    print('[%s] nc=%d t=%d s=%d  N=%d  hcombNc=%d hcombN=%d c0=%d' % (sh.name, sh.nc, sh.t, sh.s, sh.N,
                                                                    sh.hnc, sh.hN, sh.c0))
    assert sh.hnc == sh.nc and sh.hN == sh.N
    if sh.exc:
        assert sh.N == 384 and N_ < 2 ** sh.hN < 2 * N_, 'the bound hsafe needs'
    assert on_curve(PH) and add(PH, PH) == G and mul(N_, PH) is None
    ok = hambChecks(sh.nc, sh.t, sh.s, 384, PH, D['pw_rows'], D['zs'], D['tbl'])
    print('  hambChecks:', ok)
    assert ok
    # hcombPw has the powers the reuse takes.
    assert sum(len(r) for r in D['hcomb_pw']) == 392
    assert all(on_curve(q) for r in D['tbl'] for q in r)
    lo, hi = exceptions(sh)
    print('  exceptional first digits: lo (k = d) %s, hi (k = n + d) %s' % (lo, hi))
    res = {}
    if sh.digits:
        assert sh.N == 384 and N_ < 2 ** sh.hN < 2 * N_, 'the bound hsafe needs'
        # No k < n is k = d (lo) or k = n + d (hi, d < 0): every hi pattern has d > 0, k past n.
        assert lo == [] and all(d > 0 for d in hi), (lo, hi)
        res['hi'] = hi
        maxd = sum(2 ** (j * sh.s) for j in range(sh.t))
        res['maxd'] = maxd
        for base, okd in ((0, lambda d: False), (N_, lambda d: d in hi)):
            for e in range(2 ** sh.t):
                d = stride_dig(sh.t, sh.s, 0, e)
                if 0 <= d + base and stride_bits(sh.s, sh.t, (d + base) + sh.c0) == e:
                    assert okd(d)
        import random
        rnd = random.Random(1)
        for _ in range(2000):
            B = rnd.getrandbits(390)
            assert hDig(B, sh.t, sh.s, 0, 0) == stride_dig(sh.t, sh.s, 0, stride_bits(sh.s, sh.t, B))
        assert max(hDig(B, sh.t, sh.s, 0, 0) for B in [(1 << 384) - 1]) == maxd
        if brute:
            t, s, c0 = sh.t, sh.s, sh.c0
            pos = [j * s for j in range(t)]
            wts = [2 ** (j * s) for j in range(t)]

            def dig(B):
                return sum(w if (B >> p_) & 1 else -w for p_, w in zip(pos, wts))
            # Lo for every k (beyond maxd, |d| <= maxd < k), Hi for every j (k = n - 1 - j < n).
            bad_lo = [k for k in range(maxd + 2) if dig(k + c0) == k]
            bad_hi = [j for j in range(maxd + 2) if dig(N_ - 1 - j + c0) == (N_ - 1 - j) - N_]
            # Safe: n | k - d for k < n only at k = d or k = n + d.
            bad_safe = [k for k in list(range(maxd + 1)) + list(range(N_ - maxd - 1, N_))
                        if (k - dig(k + c0)) % N_ == 0]
            print('  brute force Lo over k <= %d: counterexamples %s' % (maxd + 1, bad_lo))
            print('  brute force Hi over j <= %d: counterexamples %s' % (maxd + 1, bad_hi))
            print('  brute force Safe over k <= %d and k >= n - %d: counterexamples %s' % (maxd, maxd + 1, bad_safe))
            assert not bad_lo and not bad_hi and not bad_safe
            assert dig((1 << 384) - 1) == maxd and dig(0) == -maxd
    if sh.exc:
        assert len(lo) == 1 and len(hi) == 1 and hi[0] == -lo[0], (lo, hi)
        K = lo[0]
        assert 0 < K < N_
        res['K'] = K
        ch = chain(K)
        gk = mul(K, G)
        assert mulChainOk(K, ch, gk), 'chain'
        assert jmul(K, G) == gk and mul(N_ - K, G) == (gk[0], P_ - gk[1])
        print('  K = %d, chain length %d, [K]G = %s' % (K, len(ch), gk))
        maxd = sum(2 ** (j * sh.s) for j in range(sh.t))
        res['maxd'] = maxd
        # The exceptions really fail: k - d = 0 (lo) and k - d = n (hi).
        assert hDig(K + sh.c0, sh.t, sh.s, 0, 0) == K
        assert hDig(N_ - K + sh.c0, sh.t, sh.s, 0, 0) == (N_ - K) - N_
        # `firstDigit_neS`'s check (the `decide +kernel` of Lo/Hi), as Lean states it.
        for base, allowed in ((0, K), (N_, -K)):
            for e in range(2 ** sh.t):
                d = stride_dig(sh.t, sh.s, 0, e)
                if 0 <= d + base and stride_bits(sh.s, sh.t, (d + base) + sh.c0) == e:
                    assert d == allowed
        # strideBits agrees with hDig (`hDig_strideBits`) on random inputs.
        import random
        rnd = random.Random(1)
        for _ in range(2000):
            B = rnd.getrandbits(390)
            assert hDig(B, sh.t, sh.s, 0, 0) == stride_dig(sh.t, sh.s, 0, stride_bits(sh.s, sh.t, B))
        if brute:
            bound = maxd + 1
            t, s, c0 = sh.t, sh.s, sh.c0
            pos = [j * s for j in range(t)]
            wts = [2 ** (j * s) for j in range(t)]

            def dig(B):
                return sum(w if (B >> p_) & 1 else -w for p_, w in zip(pos, wts))
            bad_lo = [k for k in range(bound) if k != K and dig(k + c0) == k]
            bad_hi = [j for j in range(bound) if j != K - 1 and dig(N_ - 1 - j + c0) == (N_ - 1 - j) - N_]
            print('  brute force Lo over k < %d: counterexamples %s' % (bound, bad_lo))
            print('  brute force Hi over j < %d: counterexamples %s' % (bound, bad_hi))
            assert not bad_lo and not bad_hi
            # The bound: every first digit within ±maxd, reached at both ends.
            assert dig((1 << 384) - 1) == maxd and dig(0) == -maxd
    return res


def mont_words(sh, D):
    R = 2 ** 384
    words = []
    for row in D['tbl']:
        for (x, y) in row:
            for v in (x * R % P_, y * R % P_):
                words += [(v >> (64 * i)) & (2 ** 64 - 1) for i in range(6)]
    return words


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--shape', default='hcomb64', choices=sorted(SHAPES))
    ap.add_argument('--out', default=None)
    ap.add_argument('--verify-only', action='store_true')
    ap.add_argument('--brute', action='store_true')
    args = ap.parse_args()
    sh = SHAPES[args.shape]
    D = build(sh)
    res = verify(sh, D, args.brute)
    K = res.get('K')
    global HI
    HI = res.get('hi')
    words = mont_words(sh, D)
    print('  table: %d entries, %d words, %d bytes' % (sum(len(r) for r in D['tbl']), len(words), 8 * len(words)))
    if args.verify_only:
        return
    out = args.out or REPO
    tdir = os.path.join(out, 'lean/VerifiedGarbage/Impl/P384')
    pdir = os.path.join(out, 'lean/VerifiedGarbage/Proof/P384')
    os.makedirs(tdir, exist_ok=True)
    os.makedirs(pdir, exist_ok=True)
    with open(os.path.join(tdir, sh.File + 'Table.lean'), 'w') as f:
        f.write(table_file(sh, D, K))
    with open(os.path.join(pdir, sh.File + '.lean'), 'w') as f:
        f.write(cert_file(sh, D, K))
    print('  wrote', os.path.join(tdir, sh.File + 'Table.lean'), os.path.join(pdir, sh.File + '.lean'))


if __name__ == '__main__':
    main()
