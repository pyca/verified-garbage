module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Hmac.Stream.PPC64LE.Fn
public import VerifiedGarbage.Impl.MdStream.PPC64LE.Digest
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.Sha512.PPC64LE.Stream
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Sha512 on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/Sha512/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Sha512.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_sha512_update`, as emitted. -/
def update : Prog isa :=
  framed (scrubAllShared 0 1632
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r7 Impl.Sha512.PPC64LE.Stream.update))

/-- `vg_sha512_finalize`, as emitted. -/
def finalize : Prog isa :=
  framed (scrubAllShared 0 1632
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize))

/-- `vg_sha384_finalize`, as emitted. -/
def finalize384 : Prog isa :=
  framed (scrubAllShared 0 1632
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize384))

/-- `vg_sha512_224_finalize`, as emitted. -/
def finalize512_224 : Prog isa :=
  framed (scrubAllShared 0 1632
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize512_224))

/-- `vg_sha512_256_finalize`, as emitted. -/
def finalize512_256 : Prog isa :=
  framed (scrubAllShared 0 1632
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize512_256))

/-- `vg_sha384_digest`, as emitted. -/
def digest384 : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha384Hash))

/-- `vg_sha512_digest`, as emitted. -/
def digest512 : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha512Hash))

/-- `vg_sha512_224_digest`, as emitted. -/
def digest512_224 : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha512_224Hash))

/-- `vg_sha512_256_digest`, as emitted. -/
def digest512_256 : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha512_256Hash))

end VG.Impl.Sha512.PPC64LE.Fn
