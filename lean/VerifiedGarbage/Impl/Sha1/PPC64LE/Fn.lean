module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Hmac.Stream.PPC64LE.Fn
public import VerifiedGarbage.Impl.MdStream.PPC64LE.Digest
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.Sha1.PPC64LE.Stream
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Sha1 on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Sha1/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.Sha1.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_sha1_update`, as emitted. -/
def update : Prog isa :=
  framed (scrubAllShared 0 288
    (Impl.StackScratch.PPC64LE.withStackScratch 192 .r7 Impl.Sha1.PPC64LE.Stream.update))

/-- `vg_sha1_finalize`, as emitted. -/
def finalize : Prog isa :=
  framed (scrubAllShared 0 288
    (Impl.StackScratch.PPC64LE.withStackScratch 192 .r6 Impl.Sha1.PPC64LE.Stream.finalize))

/-- `vg_sha1_digest`, as emitted: the generic one-shot digest over SHA-1's
streaming functions (`Impl.MdStream.PPC64LE.Digest`), whose frame the cleanup
zeroes with those of its callees. -/
def digest : Prog isa :=
  framed (scrubAllShared 0 544
    (Impl.MdStream.PPC64LE.Digest.unwiped Impl.Hmac.Stream.PPC64LE.sha1Hash))

end VG.Impl.Sha1.PPC64LE.Fn
