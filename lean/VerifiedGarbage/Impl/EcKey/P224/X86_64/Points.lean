module

public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
public import VerifiedGarbage.Impl.EcKey.Validate.X86_64
public import VerifiedGarbage.Impl.P224.X86_64.Shared

/-!
# P-224 public keys on x86-64: compression, decompression and validation

The functions of every curve (`Impl/EcKey/Compressed/X86_64.lean`,
`Impl/EcKey/Validate/X86_64.lean`), their repeated code shared
(`Code.shareP224`).
-/

@[expose] public section

namespace VG.Impl.EcKey.P224.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p224_compress_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def compress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Compressed.X86_64.compress c).shareP224

/-- `compress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def compress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (compress.body c)

/-- `vg_ec_p224_decompress_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def decompress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Compressed.X86_64.decompress c).shareP224

/-- `decompress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def decompress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (decompress.body c)

/-- `vg_ec_p224_validate_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def validate.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Validate.X86_64.validate c).shareP224

/-- `validate.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def validate (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (validate.body c)

end VG.Impl.EcKey.P224.X86_64.Fn
