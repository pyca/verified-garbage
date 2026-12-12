module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.PPC64LE
public import VerifiedGarbage.Impl.BrainpoolP512r1.HCombTable
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # brainpoolP512r1's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with the addition inlined (`Impl/Weierstrass/PPC64LE/TCombHI.lean`,
`Cfg.hGenWG`, called as `vg_brainpoolp512r1_mul_g`; brainpoolP512r1's eight-word coordinates do not fit the point
functions') of `37` combs of `7` teeth `2` bits apart, with brainpoolP512r1's
tables (`Impl/BrainpoolP512r1/HCombTable.lean`, the other targets'), for `[k]G`
in the signatures and public keys (`k` in `K`) and the verification (`u` in
`XM`), in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- brainpoolP512r1's comb, on the signature's layout: the ladder's `R`, `a`
and `3b`, the entry in its `T`, the sum in its `D`, `-y` in `D`'s `x` before
it, and zero at `ZERO` (the bits of `B` are in the fifth table of bits). -/
def brainpoolp512r1Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1
  { L := c.ladderCfg, F := c.SP, w := 7, J := 37, tsym := "VG_BRAINPOOLP512R1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.DX, qBase := c.sl VG.Impl.Ecdsa.PPC64LE.TX }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def brainpoolp512r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 8 (2 ^ 512) VG.Spec.BrainpoolP512r1.curve.p VG.Impl.BrainpoolP512r1.hcomb

def brainpoolp512r1CombConsts : List (String × List (BitVec 64)) := [(brainpoolp512r1Comb.tsym, brainpoolp512r1CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorBrainpoolP512r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1.hGenWG brainpoolp512r1Comb 2 VG.Impl.Ecdsa.PPC64LE.K

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVBrainpoolP512r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1.hGenWG brainpoolp512r1Comb 2 VG.Impl.Ecdsa.PPC64LE.XM

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_brainpoolp512r1_public_key`, with `[d]G` by the comb. -/
def publicKeyBrainpoolP512r1Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.brainpoolp512r1 Weierstrass.PPC64LE.mulGeneratorBrainpoolP512r1

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_brainpoolp512r1_sign`, with `[k]G` by the comb. -/
def signBrainpoolP512r1Comb : Prog VG.PPC64LE.isa := brainpoolp512r1.signWith Weierstrass.PPC64LE.mulGeneratorBrainpoolP512r1

end VG.Impl.Ecdsa.PPC64LE
