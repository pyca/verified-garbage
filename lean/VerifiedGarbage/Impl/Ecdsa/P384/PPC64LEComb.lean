module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Ecdsa.P384.PPC64LE
public import VerifiedGarbage.Impl.P384.HComb4Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # P-384's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb (`Impl/Weierstrass/PPC64LE/TCombHC.lean`, `Cfg.hGenCG`, called as `vg_p384_mul_g`: its combs in ascending order, with incomplete
additions, the top combs summed undoubled) of `14` combs of `7` teeth `4` bits apart, with P-384's tables in four
rounds and the top comb's scaled rows (`Impl/P384/HComb4Table.lean`), for `[k]G` in the
signatures and public keys (`k` in `K`) and the verification (`u` in `XM`),
in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- P-384's comb, on the signature's layout: its ladder's `R`, `a` and `3b`,
zero at `ZERO` and `-y` in `ACC` (the bits of `B` are in the ladder's slots
from `DX`). -/
def p384Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.p384
  { L := c.ladderCfg, F := c.SP, w := 7, J := 14, tsym := "VG_P384_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.ACC }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def p384CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 6 (2 ^ 384) VG.Spec.P384.curve.p
    (VG.Impl.P384.hcomb4 ++ VG.Impl.P384.hcomb4S)

def p384CombConsts : List (String × List (BitVec 64)) := [(p384Comb.tsym, p384CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorP384 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p384.hGenCG p384Comb 4 false VG.Impl.Ecdsa.PPC64LE.K

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVP384 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p384.hGenCG p384Comb 4 false VG.Impl.Ecdsa.PPC64LE.XM

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_p384_public_key`, with `[d]G` by the comb. -/
def publicKeyP384Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.p384 Weierstrass.PPC64LE.mulGeneratorP384

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_p384_sign`, with `[k]G` by the comb. -/
def signP384Comb : Prog VG.PPC64LE.isa := p384.signWith Weierstrass.PPC64LE.mulGeneratorP384

end VG.Impl.Ecdsa.PPC64LE
