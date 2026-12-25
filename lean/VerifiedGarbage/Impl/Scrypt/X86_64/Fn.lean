module

public import VerifiedGarbage.Impl.Scrypt.X86_64.Scrypt
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.ForwardCall.X86_64
public import VerifiedGarbage.Impl.Frame.X86_64

/-! # scrypt on x86-64: the function as emitted

`vg_scrypt` over an implementation of ROMix and one of PBKDF2-HMAC-SHA256,
called as an internal function by a call that forwards its seven stack
arguments (`ForwardCall.X86_64.forwardG 56 16`) from inside a frame record
in Go's shape (`Impl.Frame.X86_64.goFramed`), then its cleanup
(`Impl.Scrub.X86_64.scrubAll v 0 152`): every vector register at the level
`v` and every caller-saved register cleared, and the 152 bytes of stack of
the call, its frame and the internal function wiped (the residue analysis
does not follow its code).
-/

@[expose] public section

namespace VG.Impl.Scrypt.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- The name of the internal function of `vg_scrypt` over the ROMix named
`romixName` and the PBKDF2 named `pbkName`. -/
def bodyName (romixName pbkName : String) : String := s!"{romixName}_{pbkName.drop 3}_body"

/-- `Spec.Scrypt.scryptApi`'s function as emitted, over the ROMix `romix`
named `romixName` and the PBKDF2 `pbk` named `pbkName`, its cleanup at the
level `v`. -/
def scrypt (v : VecLevel) (romixName : String) (romix : Prog isa) (pbkName : String) (pbk : Prog isa) :
    Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 0 152 <|
    ForwardCall.X86_64.forwardG 56 16 7 (bodyName romixName pbkName)
      (Impl.Scrypt.X86_64.scrypt romixName romix pbkName pbk)

end VG.Impl.Scrypt.X86_64.Fn
