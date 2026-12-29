module

public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
public import VerifiedGarbage.Impl.BrainpoolP256r1.X86_64.Shared

/-!
# brainpoolP256r1 public keys on x86-64: decompression

The function of every curve (`Impl/EcKey/Compressed/X86_64/Decompress.lean`), its
repeated code shared (`Code.shareBrainpoolP256r1`).
-/

@[expose] public section

namespace VG.Impl.EcKey.BrainpoolP256r1.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_brainpoolp256r1_decompress_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def decompress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  scrubAll .sse 32 8
    ((_root_.VG.Impl.EcKey.Compressed.X86_64.decompressC c).shareBrainpoolP256r1 VG.Impl.BrainpoolP256r1.X86_64.Shared.fns)

/-- `decompress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def decompress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (decompress.body c)

end VG.Impl.EcKey.BrainpoolP256r1.X86_64.Fn
