module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Impl.Ecdsa.P256.PPC64LE
public import VerifiedGarbage.Impl.P256.HComb7Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # P-256's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb of one accumulator (`Impl/Weierstrass/PPC64LE/TCombS.lean`, `Cfg.hGenSG`, called as
`vg_p256_mul_g`): two rounds of `18` combs of `7` teeth and a top comb of `2`, with P-256's tables
(`Impl/P256/HComb7Table.lean`, shared with the other targets), for `[k]G` in the signatures and
public keys (`k` in `K`) and the verification (`u` in `XM`), in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- P-256's comb, on the signature's layout: its ladder's `R`, `a` and `3b`,
zero at `ZERO` and `-y` in `ACC` (the bits of `B` are in the ladder's slots
from `DX`). -/
def p256Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.p256
  { L := c.ladderCfg, F := c.SP, w := 7, J := 18, tsym := "VG_P256_COMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.ACC }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def p256CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2 ^ 256) VG.Spec.P256.curve.p VG.Impl.P256.hcomb7

def p256CombConsts : List (String × List (BitVec 64)) := [(p256Comb.tsym, p256CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorP256 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p256.hGenSF p256Comb 2 VG.Impl.Ecdsa.PPC64LE.K 2731
    VG.Impl.P256.hcomb7G2731.1 VG.Impl.P256.hcomb7G2731.2

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVP256 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p256.hGenSF p256Comb 2 VG.Impl.Ecdsa.PPC64LE.XM 2731
    VG.Impl.P256.hcomb7G2731.1 VG.Impl.P256.hcomb7G2731.2

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_p256_public_key`, with `[d]G` by the comb. -/
def publicKeyP256Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.p256 Weierstrass.PPC64LE.mulGeneratorP256

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_p256_sign`, with `[k]G` by the comb. -/
def signP256Comb : Prog VG.PPC64LE.isa := p256.signWith Weierstrass.PPC64LE.mulGeneratorP256

end VG.Impl.Ecdsa.PPC64LE
