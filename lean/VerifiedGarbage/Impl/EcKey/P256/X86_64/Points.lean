module

public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
public import VerifiedGarbage.Impl.EcKey.Validate.X86_64
public import VerifiedGarbage.Impl.P256.X86_64.Shared

/-!
# P-256 public keys on x86-64: compression, decompression and validation

The functions of every curve (`Impl/EcKey/Compressed/X86_64.lean`,
`Impl/EcKey/Validate/X86_64.lean`), their repeated code shared
(`Code.shareP256`).
-/

@[expose] public section

namespace VG.Impl.EcKey.P256.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p256_compress_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def compress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Compressed.X86_64.compress c).shareP256

/-- `compress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def compress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (compress.body c)

/-- `vg_ec_p256_decompress_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def decompress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Compressed.X86_64.decompress c).shareP256

/-- `decompress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def decompress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (decompress.body c)

/-- `vg_ec_p256_validate_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def validate.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Validate.X86_64.validate c).shareP256

/-- `validate.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def validate (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (validate.body c)

end VG.Impl.EcKey.P256.X86_64.Fn
