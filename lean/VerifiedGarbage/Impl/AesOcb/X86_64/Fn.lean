module

public import VerifiedGarbage.Impl.Save.X86_64Args
public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Impl.AesOcb.X86_64
public import VerifiedGarbage.Impl.AesOcb.X86_64AesNiShared
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-! # AES-OCB on x86-64: the functions as emitted

`vg_aes_ocb_init`, `vg_aes_ocb_seal` and `vg_aes_ocb_open` over the AES
functions `c`, or in AES-NI registers in one pass, each in a frame of its
working space, then its cleanup (`Impl.Scrub.X86_64.scrubAll v 0 n`): every
vector register at the level `v` and every caller-saved register cleared,
and its whole frame wiped.
-/

@[expose] public section

namespace VG.Impl.AesOcb.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)
open VG.Impl.StackScratch.X86_64 (withStackScratch withStackArgScratch)

/-- `vg_aes_ocb_init` over `c`, in a frame of only the bytes it writes itself
when `c`'s encryption and key expansion need no working space (`free`). -/
def init (v : VecLevel) (free : Bool) (c : Callees) : Prog isa :=
  if free then Impl.Save.X86_64.withSave [.rbp] <| scrubAll v 0 40 (withStackScratch 32 .rcx (X86_64.init c))
  else Impl.Save.X86_64.withSave [.rbp] <| scrubAll v 0 2576 (withStackScratch 2568 .rcx (X86_64.init c))

/-- `vg_aes_ocb_seal` over `c`, as emitted. -/
def «seal» (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 40 4 <| scrubAll v 0 3640 (withStackArgScratch 3632 4 (X86_64.«seal» c))

/-- `vg_aes_ocb_open` over `c`, as emitted. -/
def «open» (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 40 4 <| scrubAll v 32 3640 (withStackArgScratch 3632 4 (X86_64.open c))

/-- `vg_aes_ocb_seal_aesni`, as emitted. -/
def sealOnePass (v : VecLevel) : Prog isa := Impl.Save.X86_64.withSaveArgs 40 4 <| scrubAll v 0 696 (withStackArgScratch 688 4 X86_64AesNiShared.«seal»)

/-- `vg_aes_ocb_open_aesni`, as emitted. -/
def openOnePass (v : VecLevel) : Prog isa := Impl.Save.X86_64.withSaveArgs 40 4 <| scrubAll v 32 904 (withStackArgScratch 896 4 X86_64AesNiShared.open)

end VG.Impl.AesOcb.X86_64.Fn
