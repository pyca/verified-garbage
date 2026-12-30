module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.AesXts.PPC64LEUnit
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# AesXts on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/AesXts/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.AesXts.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_aes_xts_encrypt_unit`, as emitted. -/
def encryptUnit : Prog isa :=
  framed (scrubAllShared 0 96
    (Impl.AesXts.PPC64LEUnit.encrypt))

/-- `vg_aes_xts_decrypt_unit`, as emitted. -/
def decryptUnit : Prog isa :=
  framed (scrubAllShared 0 96
    (Impl.AesXts.PPC64LEUnit.decrypt))

end VG.Impl.AesXts.PPC64LE.Fn
