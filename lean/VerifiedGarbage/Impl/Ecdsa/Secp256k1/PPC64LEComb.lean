module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGT
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.PPC64LE
public import VerifiedGarbage.Impl.Secp256k1.HComb4TTable
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # secp256k1's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with a top comb (`Impl/Weierstrass/PPC64LE/TCombT.lean`, `Cfg.hGenTLFrom`, called as
`vg_secp256k1_mul_g`): four rounds of `10` combs of `6` teeth and a top comb of `5`, with secp256k1's tables
(`Impl/Secp256k1/HComb4TTable.lean`), for `[k]G` in the
signatures and public keys (`k` in `K`) and the verification (`u` in `XM`),
in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- secp256k1's comb, on the signature's layout: its ladder's `R`, `a` and `3b`,
zero at `ZERO` and `-y` in `ACC` (the bits of `B` are in the ladder's slots
from `DX`). -/
def secp256k1Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.secp256k1
  { L := c.ladderCfg, F := c.SP, w := 6, J := 10, tsym := "VG_SECP256K1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.ACC }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def secp256k1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2 ^ 256) VG.Spec.Secp256k1.curve.p (VG.Impl.Secp256k1.hcomb4T ++ [VG.Impl.Secp256k1.hcomb4TTop])

def secp256k1CombConsts : List (String × List (BitVec 64)) := [(secp256k1Comb.tsym, secp256k1CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorSecp256k1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.secp256k1.hGenTLFrom secp256k1Comb 5 4 2 VG.Impl.Ecdsa.PPC64LE.K

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVSecp256k1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.secp256k1.hGenTLFrom secp256k1Comb 5 4 2 VG.Impl.Ecdsa.PPC64LE.XM

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_secp256k1_public_key`, with `[d]G` by the comb. -/
def publicKeySecp256k1Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.secp256k1 Weierstrass.PPC64LE.mulGeneratorSecp256k1

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_secp256k1_sign`, with `[k]G` by the comb. -/
def signSecp256k1Comb : Prog VG.PPC64LE.isa := secp256k1.signWith Weierstrass.PPC64LE.mulGeneratorSecp256k1

end VG.Impl.Ecdsa.PPC64LE
