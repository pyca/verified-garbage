module

public import VerifiedGarbage.Impl.Argon2.PPC64LE.Derive
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.Frame.PPC64LE.ArgsWiped

/-!
# Argon2 on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Argon2/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.Argon2.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)
open VG.Impl.Frame.PPC64LE (framedArgsWiped)

/-- `vg_argon2`, as emitted: in a frame that holds its frame record and copies of its stack arguments
(`framedArgsWiped`), which it zeroes before it returns. -/
def derive : Prog isa :=
  framedArgsWiped 10 (scrubAllShared 0 416
    (Impl.Argon2.PPC64LE.Derive.derive))

end VG.Impl.Argon2.PPC64LE.Fn
