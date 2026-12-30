module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.Scrypt.PPC64LE.Scrypt
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# scrypt on PPC64LE: the function as emitted

`vg_scrypt`, calling the implementation `pbk` of PBKDF2-HMAC-SHA256 named
`pbkName`, followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`): it returns
nothing, and the cleanup zeroes the 1120 bytes of stack its frames and those
of the functions it calls use, and clears the volatile registers it writes,
the vector registers of SHA-256's compression function among them, so that
it returns without secret residue (`Proof/Scrypt/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Scrypt.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)
open VG.Impl.Frame.PPC64LE (framedArgs)

/-- `vg_scrypt`, calling `pbk` (named `pbkName`), as emitted. -/
def scrypt (pbkName : String) (pbk : Prog isa) : Prog isa :=
  framedArgs 5 (scrubAllShared 0 1632
    (Impl.Scrypt.PPC64LE.Whole.scrypt pbkName pbk))

end VG.Impl.Scrypt.PPC64LE.Fn
