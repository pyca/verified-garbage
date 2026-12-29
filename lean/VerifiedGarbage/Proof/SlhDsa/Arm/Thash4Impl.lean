module

public import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Contract
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved

/-!
# SLH-DSA on ARMv7: an implementation of `thash4`

What the code above `thash4` needs of an implementation of it, of a family
of parameter sets, for outputs of `n` bytes: its code, its proof against
`thash4Contract`, and what the cleanup of its callers needs of it: that it
has no frame, does not write `r11`, and calls nothing indirectly (so that it
uses no stack: `CodeOk … 0`). The functions above it (`Impl/SlhDsa/Arm/`) are proven once
for any implementation of their family: SHAKE's
(`Impl.SlhDsa.Arm.Thash4.thash4 n`) and SHA2's
(`Impl.SlhDsa.Arm.Thash4Sha2.thash4`), each proven in its own module. ARMv7
has one implementation of each (its ISA model has no vector extension), so
there is no list of variants.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm

open VG VG.Arm

/-- An implementation of `thash4` of the family `φ` for outputs of `n`
bytes. -/
structure Thash4Impl (φ : Spec.SlhDsa.Family) (n : Nat) where
  code : Prog isa
  verified : Verified Arm.target code (thash4Contract (Thash4Fam.of φ) n)
  noFrames : code.noFrames = true
  fp : noFp code = true
  codeOk : Arm.Scrub.CodeOk code 0

end VG.Proof.SlhDsa.Arm
