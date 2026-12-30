module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.CmacTripleDes.Stream.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# CmacTripleDes Stream on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/CmacTripleDes/Stream/PPC64LE/Scrub.lean`): a call of the shared
one (`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function
used and every volatile register.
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
  framed (scrubAllShared 0 736
    (Impl.StackScratch.PPC64LE.withStackScratch 720 .r7 Impl.CmacTripleDes.Stream.PPC64LE.absorb))

/-- `vg_cmac_triple_des_finish`, as emitted. -/
def finish : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.StackScratch.PPC64LE.withStackScratch 672 .r6 Impl.CmacTripleDes.Stream.PPC64LE.finish))

end VG.Impl.CmacTripleDes.Stream.PPC64LE.Fn
