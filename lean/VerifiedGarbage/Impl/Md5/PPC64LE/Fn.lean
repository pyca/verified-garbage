module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Md5.PPC64LE.Stream
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Md5 on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Md5/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.Md5.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_md5_update`, as emitted. -/
def update : Prog isa :=
  framed (scrubAllShared 0 224
    (Impl.StackScratch.PPC64LE.withStackScratch 144 .r7 Impl.Md5.PPC64LE.Stream.update))

/-- `vg_md5_finalize`, as emitted. -/
def finalize : Prog isa :=
  framed (scrubAllShared 0 224
    (Impl.StackScratch.PPC64LE.withStackScratch 144 .r6 Impl.Md5.PPC64LE.Stream.finalize))

end VG.Impl.Md5.PPC64LE.Fn
