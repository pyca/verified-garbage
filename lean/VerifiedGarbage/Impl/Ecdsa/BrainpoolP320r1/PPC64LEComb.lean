module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGT
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.PPC64LE
public import VerifiedGarbage.Impl.BrainpoolP320r1.HCombTTable
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # brainpoolp320r1's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with a top comb (`Impl/Weierstrass/PPC64LE/TCombT.lean`, `Cfg.hGenTLFrom`, called as
`vg_brainpoolp320r1_mul_g`): four rounds of `12` combs of `6` teeth and a top comb of `8`, with brainpoolp320r1's tables
(`Impl/BrainpoolP320r1/HCombTTable.lean`), for `[k]G` in the
signatures and public keys (`k` in `K`) and the verification (`u` in `XM`),
in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- brainpoolp320r1's comb, on the signature's layout: its ladder's `R`, `a` and `3b`,
zero at `ZERO` and `-y` in `ACC` (the bits of `B` are in the ladder's slots
from `DX`). -/
def brainpoolp320r1Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.brainpoolp320r1
  { L := c.ladderCfg, F := c.SP, w := 6, J := 12, tsym := "VG_BRAINPOOLP320R1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.ACC }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def brainpoolp320r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 5 (2 ^ 320) VG.Spec.BrainpoolP320r1.curve.p (VG.Impl.BrainpoolP320r1.hcombT ++ [VG.Impl.BrainpoolP320r1.hcombTTop])

def brainpoolp320r1CombConsts : List (String × List (BitVec 64)) := [(brainpoolp320r1Comb.tsym, brainpoolp320r1CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorBrainpoolP320r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp320r1.hGenTLFrom brainpoolp320r1Comb 8 4 0 VG.Impl.Ecdsa.PPC64LE.K

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVBrainpoolP320r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp320r1.hGenTLFrom brainpoolp320r1Comb 8 4 0 VG.Impl.Ecdsa.PPC64LE.XM

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_brainpoolp320r1_public_key`, with `[d]G` by the comb. -/
def publicKeyBrainpoolP320r1Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.brainpoolp320r1 Weierstrass.PPC64LE.mulGeneratorBrainpoolP320r1

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_brainpoolp320r1_sign`, with `[k]G` by the comb. -/
def signBrainpoolP320r1Comb : Prog VG.PPC64LE.isa := brainpoolp320r1.signWith Weierstrass.PPC64LE.mulGeneratorBrainpoolP320r1

end VG.Impl.Ecdsa.PPC64LE
