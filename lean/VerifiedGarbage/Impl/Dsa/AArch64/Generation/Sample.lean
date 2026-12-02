module

public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.ForceWitness
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.WitnessRange

/-! Uniform or forced witness selection at the candidate's actual byte width. -/
@[expose] public section
namespace VG.Impl.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Rsa.AArch64 VG.Impl.Rsa.AArch64.Keys VG.Impl.RsaKeyGen.AArch64.Candidate

def loadWitness : Prog isa := seqs (loadA aX kOut kUsedP)

def forceStoredWitness : Prog isa :=
  .block ([ldh .x1 kOut, ldh .x2 kUsedP] ++ forceWitness)

def testWitness : Prog isa := .seq loadWitness testRange

def sampleWitness : Prog isa :=
  .seq testWitness (.ite (.zero .x .x9)
    (.seq forceStoredWitness loadWitness) (.block []))

end VG.Impl.Dsa.AArch64.Generation
