module

public import VerifiedGarbage.Impl.AesOcb.X86_64
public import VerifiedGarbage.Impl.AesOcb.X86_64AesNiShared
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-! # AES-OCB on x86-64: the functions as emitted

`vg_aes_ocb_init`, `vg_aes_ocb_seal` and `vg_aes_ocb_open` over the AES
functions `c`, or in AES-NI registers in one pass, each in a frame of its
working space, then its cleanup (`Impl.Scrub.X86_64.scrubAll v 0 n`): every
vector register at the level `v` and every caller-saved register cleared,
and its whole frame wiped. `seal` and `open` take stack arguments, and sit in
a frame record in Go's shape (`Impl.Frame.X86_64.goFramed`), inside which
their stack arguments are 16 bytes higher (`withStackArgScratchG … 16`).
-/

@[expose] public section

namespace VG.Impl.AesOcb.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)
open VG.Impl.StackScratch.X86_64 (withStackScratch withStackArgScratchG)

/-- `vg_aes_ocb_init` over `c`, in a frame of only the bytes it writes itself
when `c`'s encryption and key expansion need no working space (`free`). -/
def init.body (v : VecLevel) (free : Bool) (c : Callees) : Prog isa :=
  if free then scrubAll v 0 40 (withStackScratch 32 .rcx (X86_64.init c))
  else scrubAll v 0 2576 (withStackScratch 2568 .rcx (X86_64.init c))

/-- `init.body` saving its own frame record. -/
def init (v : VecLevel) (free : Bool) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.framed (init.body v free c)

/-- `vg_aes_ocb_seal` over `c`, as emitted. -/
def «seal» (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.goFramed (scrubAll v 0 3640 (withStackArgScratchG 3632 16 4 (X86_64.«seal» c)))

/-- `vg_aes_ocb_open` over `c`, as emitted. -/
def «open» (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.goFramed (scrubAll v 32 3640 (withStackArgScratchG 3632 16 4 (X86_64.open c)))

/-- `vg_aes_ocb_seal_aesni`, as emitted. -/
def sealOnePass (v : VecLevel) : Prog isa :=
  Impl.Frame.X86_64.goFramed (scrubAll v 0 696 (withStackArgScratchG 688 16 4 X86_64AesNiShared.«seal»))

/-- `vg_aes_ocb_open_aesni`, as emitted. -/
def openOnePass (v : VecLevel) : Prog isa :=
  Impl.Frame.X86_64.goFramed (scrubAll v 32 904 (withStackArgScratchG 896 16 4 X86_64AesNiShared.open))

end VG.Impl.AesOcb.X86_64.Fn
