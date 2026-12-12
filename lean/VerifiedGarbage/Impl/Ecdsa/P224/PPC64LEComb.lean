module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Ecdsa.P224.PPC64LE
public import VerifiedGarbage.Impl.P224.HCombTable
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # P-224's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb (`Impl/Weierstrass/PPC64LE/TCombH.lean`, `Cfg.hGenAG`, called as `vg_p224_mul_g`: its combs in ascending order, with incomplete additions) of `16`
combs of `7` teeth `2` bits apart, with P-224's tables
(`Impl/P224/HCombTable.lean`), for `[k]G` in the
signatures and public keys (`k` in `K`) and the verification (`u` in `XM`),
in place of the ladder.
`k` is as long as the comb's `224` bits, so the generator takes `k mod n`
first (`red`, `Cfg.hRed`). -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- P-224's comb, on the signature's layout: its ladder's `R`, `a` and `3b`,
zero at `ZERO` and `-y` in `ACC` (the bits of `B` are in the ladder's slots
from `DX`). -/
def p224Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.p224
  { L := c.ladderCfg, F := c.SP, w := 7, J := 16, tsym := "VG_P224_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.ACC }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def p224CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2 ^ 256) VG.Spec.P224.curve.p VG.Impl.P224.hcomb

def p224CombConsts : List (String × List (BitVec 64)) := [(p224Comb.tsym, p224CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorP224 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p224.hGenAG p224Comb 2 true VG.Impl.Ecdsa.PPC64LE.K

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVP224 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p224.hGenAG p224Comb 2 true VG.Impl.Ecdsa.PPC64LE.XM

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_p224_public_key`, with `[d]G` by the comb. -/
def publicKeyP224Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.p224 Weierstrass.PPC64LE.mulGeneratorP224

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_p224_sign`, with `[k]G` by the comb. -/
def signP224Comb : Prog VG.PPC64LE.isa := p224.signWith Weierstrass.PPC64LE.mulGeneratorP224

end VG.Impl.Ecdsa.PPC64LE
