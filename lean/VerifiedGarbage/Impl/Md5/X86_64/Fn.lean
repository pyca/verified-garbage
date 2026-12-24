module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Md5.X86_64.Stream
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-! # Md5 on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubSel v rb n rs`, or
`scrubAll v rb n` where the residue analysis does not follow the code): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and of the `n` bytes of stack its frames use, the
runs of granules `rs` that the residue analysis (`X86_64.RTaint`) finds may
differ between two runs, or all of them, zeroed.
-/

@[expose] public section

namespace VG.Impl.Md5.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubSel scrubAll)

/-- `Spec.Md5.initApi`'s function as emitted. -/
def init : Prog isa :=
  scrubSel .sse 0 0 []
    (Impl.Md5.X86_64.Stream.init)

/-- `Spec.Md5.updateApi`'s function as emitted: a call of `vg_md5_update_scratch`,
which HMAC-MD5's functions call too, with its working space in a frame of its own. -/
def update.body : Prog isa :=
  scrubSel .sse 0 72 []
    (Impl.StackScratch.X86_64.withStackScratch 56 .r8
      (.call "vg_md5_update_scratch" Impl.Md5.X86_64.Stream.update))

/-- `update.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def update : Prog isa := Impl.Frame.X86_64.framed update.body

/-- `Spec.Md5.finalizeApi`'s function as emitted: a call of `vg_md5_finalize_scratch`,
which HMAC-MD5's functions call too, with its working space in a frame of its own. -/
def finalize.body : Prog isa :=
  scrubSel .sse 0 72 []
    (Impl.StackScratch.X86_64.withStackScratch 56 .rcx
      (.call "vg_md5_finalize_scratch" Impl.Md5.X86_64.Stream.finalize))

/-- `finalize.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def finalize : Prog isa := Impl.Frame.X86_64.framed finalize.body

end VG.Impl.Md5.X86_64.Fn
