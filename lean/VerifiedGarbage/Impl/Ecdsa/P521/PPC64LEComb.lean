module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Ecdsa.P521.PPC64LE
public import VerifiedGarbage.Impl.P521.HComb4Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # P-521's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with the addition inlined (`Impl/Weierstrass/PPC64LE/TCombHC.lean`,
`Cfg.hGenWCG`, called as `vg_p521_mul_g`, with incomplete additions, the top combs summed undoubled; P-521's nine-word coordinates do not
fit the point functions') of `19` combs of `7` teeth `4` bits apart, with P-521's tables in four rounds and the
top comb's scaled rows (`Impl/P521/HComb4Table.lean`), for `[k]G` in the signatures and public keys
(`k` in `K`) and the verification (`u` in `XM`), in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- P-521's comb, on the signature's layout: the ladder's `R`, `a` and `3b`,
the entry in its `T`, the sum in its `D`, `-y` in `D`'s `x` before it, and
zero at `ZERO` (the bits of `B` are in the fifth table of bits). -/
def p521Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.p521
  { L := c.ladderCfg, F := c.SP, w := 7, J := 19, tsym := "VG_P521_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.DX, qBase := c.sl VG.Impl.Ecdsa.PPC64LE.TX }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def p521CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 9 (2 ^ 576) VG.Spec.P521.curve.p
    (VG.Impl.P521.hcomb4 ++ VG.Impl.P521.hcomb4S)

def p521CombConsts : List (String × List (BitVec 64)) := [(p521Comb.tsym, p521CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorP521 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p521.hGenWCG p521Comb 4 VG.Impl.Ecdsa.PPC64LE.K

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVP521 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p521.hGenWCG p521Comb 4 VG.Impl.Ecdsa.PPC64LE.XM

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
