module

public import VerifiedGarbage.Impl.Sm4Gcm.X86_64
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-! # SM4-GCM on x86-64: the functions as emitted

Each function, over the callees `c` (of which it calls only `vg_ghash`), in
its frame, then its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every
vector register at the level `v` and every caller-saved register but the
`rb` bits of the result cleared, and the `n` bytes of stack its frames and
calls use wiped. Each saves a frame record: `seal` and `open`, which take
stack arguments, in Go's shape (`Impl.Frame.X86_64.goFramed`), inside which
those are 16 bytes higher (`withStackArgScratchG … 16`).
-/

@[expose] public section

namespace VG.Impl.Sm4Gcm.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)
open VG.Impl.AesGcm.X86_64 (Callees)
open VG.Impl.StackScratch.X86_64 (withStackScratch withStackArgScratch withStackArgScratchG)

/-- `Spec.Sm4.Gcm.initApi`'s function as emitted. -/
def init.body : Prog isa := scrubAll .sse 0 5800 (withStackScratch 2568 .rdx Impl.Sm4Gcm.X86_64.init)

/-- `init.body` saving its own frame record. -/
def init : Prog isa := Impl.Frame.X86_64.framed init.body

/-- `Spec.Sm4.Gcm.sealApi`'s function as emitted. -/
def «seal» (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.goFramed
    (scrubAll v 0 5824 (withStackArgScratchG 2592 16 2 (Impl.Sm4Gcm.X86_64.«seal» c)))

/-- `Spec.Sm4.Gcm.openApi`'s function as emitted. -/
def «open» (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.goFramed
    (scrubAll v 32 5832 (withStackArgScratchG 2600 16 3 (Impl.Sm4Gcm.X86_64.«open» c)))

/-- `Spec.Sm4.Gcm.streamEncryptApi`'s function as emitted. -/
def streamEncrypt.body (v : VecLevel) (c : Callees) : Prog isa :=
  scrubAll v 0 4016 (withStackArgScratch 784 0 (Impl.Sm4Gcm.X86_64.streamEncrypt c))

/-- `streamEncrypt.body` saving its own frame record. -/
def streamEncrypt (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.framed (streamEncrypt.body v c)

/-- `Spec.Sm4.Gcm.streamDecryptApi`'s function as emitted. -/
def streamDecrypt.body (v : VecLevel) (c : Callees) : Prog isa :=
  scrubAll v 0 4016 (withStackArgScratch 784 0 (Impl.Sm4Gcm.X86_64.streamDecrypt c))

/-- `streamDecrypt.body` saving its own frame record. -/
def streamDecrypt (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.framed (streamDecrypt.body v c)

/-- `Spec.Sm4.Gcm.streamFinishApi`'s function as emitted. -/
def streamFinish.body (v : VecLevel) (c : Callees) : Prog isa :=
  scrubAll v 0 4008 (withStackScratch 776 .r9 (Impl.Sm4Gcm.X86_64.streamFinish c))

/-- `streamFinish.body` saving its own frame record. -/
def streamFinish (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.framed (streamFinish.body v c)

/-- `Spec.Sm4.Gcm.streamVerifyApi`'s function as emitted. -/
def streamVerify.body (v : VecLevel) (c : Callees) : Prog isa :=
  scrubAll v 32 4016 (withStackArgScratch 784 0 (Impl.Sm4Gcm.X86_64.streamVerify c))

/-- `streamVerify.body` saving its own frame record. -/
def streamVerify (v : VecLevel) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.framed (streamVerify.body v c)

end VG.Impl.Sm4Gcm.X86_64.Fn
