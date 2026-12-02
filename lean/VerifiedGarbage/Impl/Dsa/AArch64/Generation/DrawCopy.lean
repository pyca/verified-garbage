module

public import VerifiedGarbage.Impl.Dsa.AArch64.Random
public import VerifiedGarbage.Impl.MillerRabin.AArch64.Layout
import VerifiedGarbage.Impl.Rsa.AArch64.Keys

/-! Copy the significant bytes and consume the complete witness draw. -/
@[expose] public section
namespace VG.Impl.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Rsa.AArch64 VG.Impl.Rsa.AArch64.Keys VG.Impl.RsaKeyGen.AArch64.Candidate

/-- The widths come from the header: `kUsedP` holds the candidate's bytes and
`kLen` a draw's. -/
def drawCopyArgs : List Instr :=
  [mov .x17 .x0, ldh .x12 kRand, ldh .x3 kUsed, .add .x .x12 .x12 .x3, ldh .x4 kLen, ldh .x9 kUsedP,
   .add .x .x3 .x3 .x4, sth .x3 kUsed, .add .x .x12 .x12 .x4, .sub .x .x12 .x12 .x9, ldh .x2 kOut]

/-- A q160 draw consumes 24 bytes, skipping its four high bytes. -/
def drawCopy : Prog isa :=
  .seq (.block drawCopyArgs)
    (.seq Random.copyRest (.block [mov .x0 .x17]))

end VG.Impl.Dsa.AArch64.Generation
