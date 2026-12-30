module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Hmac.Stream.PPC64LE.Fn
public import VerifiedGarbage.Impl.MdStream.PPC64LE.Digest
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.Sha256.PPC64LE.Stream
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Sha256 on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/Sha256/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Sha256.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_sha256_update`, as emitted. -/
def update : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratch 640 .r7 Impl.Sha256.PPC64LE.Stream.update))

/-- `vg_sha256_finalize`, as emitted. -/
def finalize : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratch 640 .r6 Impl.Sha256.PPC64LE.Stream.finalize))

/-- `vg_sha224_finalize`, as emitted. -/
def finalize224 : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratch 640 .r6 Impl.Sha256.PPC64LE.Stream.finalize224))

/-- `vg_sha256_digest`, as emitted. -/
def digest256 : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha256Hash))

/-- `vg_sha224_digest`, as emitted. -/
def digest224 : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha224Hash))

end VG.Impl.Sha256.PPC64LE.Fn
