module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.RsaPkcs1Enc.PPC64LE.Random
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# RsaPkcs1Enc on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/RsaPkcs1Enc/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.RsaPkcs1Enc.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)
open VG.Impl.Frame.PPC64LE (framedArgs)

/-- `vg_rsa_pkcs1_encrypt_random`, as emitted. -/
def encryptRandom : Prog isa :=
  framedArgs 7 (scrubAllShared 32 3488
    (Impl.RsaPkcs1Enc.PPC64LE.Random.code))

end VG.Impl.RsaPkcs1Enc.PPC64LE.Fn
