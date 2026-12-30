module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombZ
public import VerifiedGarbage.Impl.Ecdsa.P521.PPC64LE
public import VerifiedGarbage.Impl.P521.HComb63Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # P-521's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with XYZZ mixed additions and doublings inlined
(`Impl/Weierstrass/PPC64LE/TCombHZ.lean`, `Cfg.hGenZGFrom`, called as
`vg_p521_mul_g`) of `29` combs of `6` teeth `3` bits apart, in three rounds,
with P-521's tables (`Impl/P521/HComb63Table.lean`, 32-bit Arm's), for `[k]G` in
the signatures and public keys (`k` in `K`) and the verification (`u` in
`XM`), in place of the ladder. The caller copies `k` to `PT`; in the call,
`k`, below `2^528`, is first reduced modulo `2^j n` for `j` from `7` down to
`0`; the comb's additions are then never of equal points. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- P-521's comb, on the signature's layout: the ladder's `R`, the entry in
its `T`, the sum in its `D`, `-y` in `D`'s `x` before it, and zero at
`ZERO` (the bits of `B` are in the fifth table of bits). -/
def p521Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.p521
  { L := c.ladderCfg, F := c.SP, w := 6, J := 29, tsym := "VG_P521_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.DX, qBase := c.sl VG.Impl.Ecdsa.PPC64LE.TX }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def p521CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 9 (2 ^ 576) VG.Spec.P521.curve.p VG.Impl.P521.hcomb63

def p521CombConsts : List (String × List (BitVec 64)) := [(p521Comb.tsym, p521CombWords)]

/-- The moduli `k < 2^528` is reduced by before `mod n`: `2^j n` for `j`
from `7` down to `1`. -/
def p521CombRed : List Nat := (List.range 7).reverse.map fun j => 2 ^ (j + 1) * VG.Spec.P521.curve.n

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorP521 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p521.hGenZGFrom p521Comb 3 VG.Impl.Ecdsa.PPC64LE.K p521CombRed

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVP521 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p521.hGenZGFrom p521Comb 3 VG.Impl.Ecdsa.PPC64LE.XM p521CombRed

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_p521_public_key`, with `[d]G` by the comb. -/
def publicKeyP521Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.p521 Weierstrass.PPC64LE.mulGeneratorP521

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_p521_sign`, with `[k]G` by the comb. -/
def signP521Comb : Prog VG.PPC64LE.isa := p521.signWith Weierstrass.PPC64LE.mulGeneratorP521

end VG.Impl.Ecdsa.PPC64LE
