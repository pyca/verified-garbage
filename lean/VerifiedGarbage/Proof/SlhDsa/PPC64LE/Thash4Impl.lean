module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4
public import VerifiedGarbage.Proof.Framework.Semantics

/-!
# SLH-DSA on PPC64LE: an implementation of `thash4`

What the code above `thash4` needs of an implementation of it, of a family
of parameter sets, for outputs of `n` bytes: its code, which for SHAKE is
`Thash4.thash4 n`, its proof against `thash4Contract`, and that it makes no
stack frame, so that a call of it (`WP.call`) stores nothing on the stack.
The functions above it (`Impl/SlhDsa/PPC64LE/`) are proven once for any
implementation: SHAKE's (`Impl/SlhDsa/PPC64LE/Thash4.lean`) and SHA2's
(`Impl/SlhDsa/PPC64LE/Thash4Sha2.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE

open VG VG.PPC64LE

/-- An implementation of `thash4` of the family `φ` for outputs of `n`
bytes. For SHAKE, its code is `Thash4.thash4 n` (`code_eq`). -/
structure Thash4Impl (φ : Spec.SlhDsa.Family) (n : Nat) where
  code : Prog isa
  code_eq : φ = .shake → code = Impl.SlhDsa.PPC64LE.Thash4.thash4 n
  verified : Verified PPC64LE.target code (thash4Contract (Thash4Fam.of φ) n)
  noFrames : code.noFrames = true

end VG.Proof.SlhDsa.PPC64LE
