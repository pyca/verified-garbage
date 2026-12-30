module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.Sm3.PPC64LE.Stream
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Sm3 on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Sm3/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.Sm3.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_sm3_update`, as emitted. -/
def update : Prog isa :=
  framed (scrubAllShared 0 288
    (Impl.StackScratch.PPC64LE.withStackScratch 192 .r7 Impl.Sm3.PPC64LE.Stream.update))

/-- `vg_sm3_finalize`, as emitted. -/
def finalize : Prog isa :=
  framed (scrubAllShared 0 288
    (Impl.StackScratch.PPC64LE.withStackScratch 192 .r6 Impl.Sm3.PPC64LE.Stream.finalize))

end VG.Impl.Sm3.PPC64LE.Fn
