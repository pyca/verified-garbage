module

public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
public import VerifiedGarbage.Impl.P192.X86_64.Shared

/-!
# P-192 public keys on x86-64: decompression

The function of every curve (`Impl/EcKey/Compressed/X86_64/Decompress.lean`), its
repeated code shared (`Code.shareP192`).
-/

@[expose] public section

namespace VG.Impl.EcKey.P192.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p192_decompress_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def decompress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 16 (_root_.VG.Impl.EcKey.Compressed.X86_64.decompress c).shareP192

/-- `decompress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def decompress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (decompress.body c)

end VG.Impl.EcKey.P192.X86_64.Fn
