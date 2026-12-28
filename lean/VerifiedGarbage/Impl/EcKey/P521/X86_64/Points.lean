module

public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
public import VerifiedGarbage.Impl.EcKey.Validate.X86_64
public import VerifiedGarbage.Impl.P521.X86_64.Shared

/-!
# P-521 public keys on x86-64: compression, decompression and validation

The functions of every curve (`Impl/EcKey/Compressed/X86_64.lean`,
`Impl/EcKey/Validate/X86_64.lean`), their repeated code shared
(`Code.shareP521`).
-/

@[expose] public section

namespace VG.Impl.EcKey.P521.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p521_compress_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def compress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Compressed.X86_64.compress c).shareP521

/-- `compress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def compress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (compress.body c)

/-- `vg_ec_p521_decompress_public_key` as emitted, with the configuration `c`: its code, then its cleanup.
Its selections stay written out: one is in the loop of the square root. -/
def decompress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 ((_root_.VG.Impl.EcKey.Compressed.X86_64.decompress c).shareP521 (fs := VG.Impl.P521.X86_64.Shared.noSel))

/-- `decompress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def decompress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (decompress.body c)

/-- `vg_ec_p521_validate_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def validate.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Validate.X86_64.validate c).shareP521

/-- `validate.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def validate (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (validate.body c)

end VG.Impl.EcKey.P521.X86_64.Fn
