module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.CmacTripleDes.Stream.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# CmacTripleDes Stream on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue
(`Proof/CmacTripleDes/Stream/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.CmacTripleDes.Stream.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_cmac_triple_des_stream_init`, as emitted. -/
def init : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.StackScratch.PPC64LE.withStackScratch 672 .r6 Impl.CmacTripleDes.Stream.PPC64LE.streamInit))

/-- `vg_cmac_triple_des_absorb`, as emitted. -/
def absorb : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratch 720 .r7 Impl.CmacTripleDes.Stream.PPC64LE.absorb))

/-- `vg_cmac_triple_des_finish`, as emitted. -/
def finish : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.StackScratch.PPC64LE.withStackScratch 672 .r6 Impl.CmacTripleDes.Stream.PPC64LE.finish))

end VG.Impl.CmacTripleDes.Stream.PPC64LE.Fn
