module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGT
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.PPC64LE
public import VerifiedGarbage.Impl.BrainpoolP384r1.HComb4TTable
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # brainpoolp384r1's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with a top comb (`Impl/Weierstrass/PPC64LE/TCombT.lean`, `Cfg.hGenTLFrom`, called as
`vg_brainpoolp384r1_mul_g`): four rounds of `15` combs of `6` teeth and a top comb of `6`, with brainpoolp384r1's tables
(`Impl/BrainpoolP384r1/HComb4TTable.lean`), for `[k]G` in the
signatures and public keys (`k` in `K`) and the verification (`u` in `XM`),
in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- brainpoolp384r1's comb, on the signature's layout: its ladder's `R`, `a` and `3b`,
zero at `ZERO` and `-y` in `ACC` (the bits of `B` are in the ladder's slots
from `DX`). -/
def brainpoolp384r1Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.brainpoolp384r1
  { L := c.ladderCfg, F := c.SP, w := 6, J := 15, tsym := "VG_BRAINPOOLP384R1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.ACC }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def brainpoolp384r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 6 (2 ^ 384) VG.Spec.BrainpoolP384r1.curve.p (VG.Impl.BrainpoolP384r1.hcomb4T ++ [VG.Impl.BrainpoolP384r1.hcomb4TTop])

def brainpoolp384r1CombConsts : List (String × List (BitVec 64)) := [(brainpoolp384r1Comb.tsym, brainpoolp384r1CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorBrainpoolP384r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp384r1.hGenTLFrom brainpoolp384r1Comb 6 4 0 VG.Impl.Ecdsa.PPC64LE.K

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVBrainpoolP384r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp384r1.hGenTLFrom brainpoolp384r1Comb 6 4 0 VG.Impl.Ecdsa.PPC64LE.XM

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_brainpoolp384r1_public_key`, with `[d]G` by the comb. -/
def publicKeyBrainpoolP384r1Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.brainpoolp384r1 Weierstrass.PPC64LE.mulGeneratorBrainpoolP384r1

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_brainpoolp384r1_sign`, with `[k]G` by the comb. -/
def signBrainpoolP384r1Comb : Prog VG.PPC64LE.isa := brainpoolp384r1.signWith Weierstrass.PPC64LE.mulGeneratorBrainpoolP384r1

end VG.Impl.Ecdsa.PPC64LE
