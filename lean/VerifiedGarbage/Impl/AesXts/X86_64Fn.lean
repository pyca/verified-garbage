module

public import VerifiedGarbage.Impl.AesXts.X86_64Unit
public import VerifiedGarbage.Impl.AesXts.X86_64UnitTo
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.ForwardCall.X86_64
public import VerifiedGarbage.Impl.Frame.X86_64

/-! # AES-XTS's data-unit functions on x86-64: the functions as emitted

Each, over the implementations it calls, is an internal function, called by
a call that forwards its stack arguments (`ForwardCall.X86_64.forwardG`)
from inside a frame record in Go's shape (`Impl.Frame.X86_64.goFramed`),
then its cleanup (`Impl.Scrub.X86_64.scrubAll v 0 n`): every vector register
at the level `v` and every caller-saved register cleared, and its whole
stack wiped. The internal function's name ends with the suffix of the
whole-block functions it calls (`Xts.sfx`).
-/

@[expose] public section

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

namespace VG.Impl.AesXts.X86_64Unit

/-- The suffix of `x`'s whole-block functions' names (`_vaes`, …): what
follows `vg_aes_xts_encrypt` in its encryption's. -/
def Xts.sfx (x : Xts) : String := (x.enc.name.drop "vg_aes_xts_encrypt".length).toString

end VG.Impl.AesXts.X86_64Unit

namespace VG.Impl.AesXts.X86_64Unit.Fn

/-- `vg_aes_xts_encrypt_unit`, as emitted. -/
def encrypt (v : VecLevel) (x : Xts) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 0 32 <|
    ForwardCall.X86_64.forwardG 8 16 1 s!"vg_aes_xts_encrypt_unit_body{x.sfx}" (X86_64Unit.encrypt x)

/-- `vg_aes_xts_decrypt_unit`, as emitted. -/
def decrypt (v : VecLevel) (x : Xts) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 0 32 <|
    ForwardCall.X86_64.forwardG 8 16 1 s!"vg_aes_xts_decrypt_unit_body{x.sfx}" (X86_64Unit.decrypt x)

end VG.Impl.AesXts.X86_64Unit.Fn

namespace VG.Impl.AesXts.X86_64UnitTo.Fn

/-- `vg_aes_xts_encrypt_unit_to`, as emitted. -/
def encrypt (v : VecLevel) (x : X86_64Unit.Xts) (y : XtsTo) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 0 56 <|
    ForwardCall.X86_64.forwardG 24 16 3 s!"vg_aes_xts_encrypt_unit_to_body{x.sfx}"
      (X86_64UnitTo.encrypt x y)

/-- `vg_aes_xts_decrypt_unit_to`, as emitted. -/
def decrypt (v : VecLevel) (x : X86_64Unit.Xts) (y : XtsTo) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 0 56 <|
    ForwardCall.X86_64.forwardG 24 16 3
      s!"vg_aes_xts_decrypt_unit_to_body{x.sfx}" (X86_64UnitTo.decrypt x y)

end VG.Impl.AesXts.X86_64UnitTo.Fn
