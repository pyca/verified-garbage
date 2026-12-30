module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGT
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.PPC64LE
public import VerifiedGarbage.Impl.BrainpoolP256r1.HCombTTable
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # brainpoolp256r1's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with a top comb (`Impl/Weierstrass/PPC64LE/TCombT.lean`, `Cfg.hGenTLFrom`, called as
`vg_brainpoolp256r1_mul_g`): four rounds of `10` combs of `6` teeth and a top comb of `4`, with brainpoolp256r1's tables
(`Impl/BrainpoolP256r1/HCombTTable.lean`), for `[k]G` in the
signatures and public keys (`k` in `K`) and the verification (`u` in `XM`),
in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- brainpoolp256r1's comb, on the signature's layout: its ladder's `R`, `a` and `3b`,
zero at `ZERO` and `-y` in `ACC` (the bits of `B` are in the ladder's slots
from `DX`). -/
def brainpoolp256r1Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.brainpoolp256r1
  { L := c.ladderCfg, F := c.SP, w := 6, J := 10, tsym := "VG_BRAINPOOLP256R1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.ACC }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def brainpoolp256r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2 ^ 256) VG.Spec.BrainpoolP256r1.curve.p (VG.Impl.BrainpoolP256r1.hcombT ++ [VG.Impl.BrainpoolP256r1.hcombTTop])

def brainpoolp256r1CombConsts : List (String × List (BitVec 64)) := [(brainpoolp256r1Comb.tsym, brainpoolp256r1CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorBrainpoolP256r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp256r1.hGenTLFrom brainpoolp256r1Comb 4 4 0 VG.Impl.Ecdsa.PPC64LE.K

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVBrainpoolP256r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp256r1.hGenTLFrom brainpoolp256r1Comb 4 4 0 VG.Impl.Ecdsa.PPC64LE.XM

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_brainpoolp256r1_public_key`, with `[d]G` by the comb. -/
def publicKeyBrainpoolP256r1Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.brainpoolp256r1 Weierstrass.PPC64LE.mulGeneratorBrainpoolP256r1

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_brainpoolp256r1_sign`, with `[k]G` by the comb. -/
def signBrainpoolP256r1Comb : Prog VG.PPC64LE.isa := brainpoolp256r1.signWith Weierstrass.PPC64LE.mulGeneratorBrainpoolP256r1

end VG.Impl.Ecdsa.PPC64LE
