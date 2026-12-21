module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Hkdf.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

/-! # HKDF on AArch64: the functions as emitted

Each function's code, which calls HMAC through its table (the functions `f`
an indirect call of the table's may reach), then its cleanup (`scrubOfC`):
the registers the code may write cleared, the functions it calls included
(they return nothing), and the stack it uses zeroed: the return address it
pushes, its frame, and the 16 bytes below it that the functions it calls
use. Each saves a frame record, and so do the functions it calls that call
others. -/

@[expose] public section

namespace VG.Impl.Hkdf.AArch64.Fn

open VG VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubOfC)
open VG.Impl.RsaOaep.AArch64.Mgf1.Table (Fns)

/-- `vg_hkdf_key` as emitted. -/
def key (f : Fns) : Prog isa :=
  Impl.Frame.AArch64.framed <| Impl.Frame.AArch64.recordCalls 2 <| scrubOfC (kFr + 32) 0 (Impl.Hkdf.AArch64.key f)

/-- `vg_hkdf_extract` as emitted. -/
def extract (f : Fns) : Prog isa :=
  Impl.Frame.AArch64.framed <| Impl.Frame.AArch64.recordCalls 2 <| scrubOfC (xFr + 32) 0 (Impl.Hkdf.AArch64.extract f)

/-- `vg_hkdf_expand` as emitted. -/
def expand (f : Fns) : Prog isa :=
  Impl.Frame.AArch64.framed <| Impl.Frame.AArch64.recordCalls 1 <| scrubOfC (eFr + 32) 0 (Impl.Hkdf.AArch64.expand f)

end VG.Impl.Hkdf.AArch64.Fn
