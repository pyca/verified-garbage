module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.CmacAes.Stream.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# CmacAes Stream on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/CmacAes/Stream/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.CmacAes.Stream.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_cmac_aes_init`, as emitted. -/
def init : Prog isa :=
  framed (scrubAllShared 0 160
    (Impl.StackScratch.PPC64LE.withStackScratch 160 .r6 Impl.CmacAes.Stream.PPC64LE.init))

/-- `vg_cmac_aes_absorb`, as emitted. -/
def absorb : Prog isa :=
  framed (scrubAllShared 0 160
    (Impl.StackScratch.PPC64LE.withStackScratch 160 .r8 Impl.CmacAes.Stream.PPC64LE.absorb))

/-- `vg_cmac_aes_finish`, as emitted. -/
def finish : Prog isa :=
  framed (scrubAllShared 0 160
    (Impl.StackScratch.PPC64LE.withStackScratch 160 .r7 Impl.CmacAes.Stream.PPC64LE.finish))

end VG.Impl.CmacAes.Stream.PPC64LE.Fn
