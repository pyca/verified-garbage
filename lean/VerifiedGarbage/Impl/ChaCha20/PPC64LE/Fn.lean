module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.ChaCha20.PPC64LE.Stream
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# ChaCha20 on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/ChaCha20/PPC64LE/Scrub.lean`): one that uses the stack calls
the shared cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes that
stack and every volatile register; one that uses none clears the registers it
wrote (`scrubAll`).
-/

@[expose] public section

namespace VG.Impl.ChaCha20.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared)

/-- `vg_chacha20_init`, as emitted. -/
def init : Prog isa :=
  scrubAll 0 ⟨false, false, [.r4, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.ChaCha20.PPC64LE.Stream.init)

/-- `vg_chacha20_set_nonce`, as emitted. -/
def setNonce : Prog isa :=
  scrubAll 0 ⟨false, false, [.r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.ChaCha20.PPC64LE.Stream.setNonce)

/-- `vg_chacha20_apply`, as emitted. -/
def apply : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.ChaCha20.PPC64LE.Stream.apply))

end VG.Impl.ChaCha20.PPC64LE.Fn
