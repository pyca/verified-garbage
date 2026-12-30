module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGT
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.PPC64LE
public import VerifiedGarbage.Impl.BrainpoolP512r1.HComb4TTable
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # brainpoolP512r1's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with a top comb and the formulas inlined (`Impl/Weierstrass/PPC64LE/TCombT.lean`'s
`combTI`, `Cfg.hGenTW`, called as `vg_brainpoolp512r1_mul_g` with `k mod n` and the bits of `B` in the call;
brainpoolP512r1's eight-word coordinates do not fit the point functions'): four rounds of `21` combs of `6`
teeth and a top comb of `3`, with brainpoolP512r1's tables (`Impl/BrainpoolP512r1/HComb4TTable.lean`),
for `[k]G` in the signatures and public keys (`k` in `K`) and the verification (`u`
in `XM`), each copied to `DX` before the call, in place of the ladder. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- brainpoolP512r1's comb, on the signature's layout: the ladder's `R`, `a`
and `3b`, the entry in its `T`, the sum in its `D`, `-y` in `D`'s `x` before
it, and zero at `ZERO` (the bits of `B` are in the fifth table of bits). -/
def brainpoolp512r1Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1
  { L := c.ladderCfg, F := c.SP, w := 6, J := 21, tsym := "VG_BRAINPOOLP512R1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.DX, qBase := c.sl VG.Impl.Ecdsa.PPC64LE.TX }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def brainpoolp512r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 8 (2 ^ 512) VG.Spec.BrainpoolP512r1.curve.p (VG.Impl.BrainpoolP512r1.hcomb4T ++ [VG.Impl.BrainpoolP512r1.hcomb4TTop])

def brainpoolp512r1CombConsts : List (String × List (BitVec 64)) := [(brainpoolp512r1Comb.tsym, brainpoolp512r1CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorBrainpoolP512r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1.hGenTWFrom brainpoolp512r1Comb 3 4 2 VG.Impl.Ecdsa.PPC64LE.K

/-- `mulGeneratorBrainpoolP512r1` after the table of `k`'s bits, which the
signature and the public key of this curve keep (`keepInline`), though the
comb does not read it. -/
def mulGeneratorBitsBrainpoolP512r1 : Prog VG.PPC64LE.isa :=
  .seq (bits (VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1.sl VG.Impl.Ecdsa.PPC64LE.K)
    (VG.Impl.Ecdsa.PPC64LE.bitsAt VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1.n 0)
    (8 * VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1.n)) mulGeneratorBrainpoolP512r1

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVBrainpoolP512r1 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.brainpoolp512r1.hGenTWFrom brainpoolp512r1Comb 3 4 2 VG.Impl.Ecdsa.PPC64LE.XM

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_brainpoolp512r1_public_key`, with `[d]G` by the comb. -/
def publicKeyBrainpoolP512r1Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.brainpoolp512r1 Weierstrass.PPC64LE.mulGeneratorBitsBrainpoolP512r1

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_brainpoolp512r1_sign`, with `[k]G` by the comb. -/
def signBrainpoolP512r1Comb : Prog VG.PPC64LE.isa := brainpoolp512r1.signWith Weierstrass.PPC64LE.mulGeneratorBitsBrainpoolP512r1

end VG.Impl.Ecdsa.PPC64LE
