module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.RsaPkcs1Sig.PPC64LE.Precomputed
public import VerifiedGarbage.Impl.RsaPkcs1Sig.PPC64LE.RecoverPrecomputed
public import VerifiedGarbage.Impl.RsaPkcs1Sig.PPC64LE.Sign
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# RsaPkcs1Sig on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue
(`Proof/RsaPkcs1Sig/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.RsaPkcs1Sig.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)
open VG.Impl.Frame.PPC64LE (framedArgs)

/-- `vg_rsa_pkcs1_verify_precomputed`, as emitted. -/
def verifyPrecomputed : Prog isa :=
  framedArgs 5 (scrubAllShared 32 2640
    (Impl.RsaPkcs1Sig.PPC64LE.Precomputed.code))

/-- `vg_rsa_pkcs1_recover_precomputed`, as emitted. -/
def recoverPrecomputed : Prog isa :=
  framedArgs 5 (scrubAllShared 32 2640
    (Impl.RsaPkcs1Sig.PPC64LE.RecoverPrecomputed.code))

/-- `vg_rsa_pkcs1_sign_precomputed`, as emitted. -/
def signPrecomputed : Prog isa :=
  framedArgs 15 (scrubAllShared 32 5488
    (Impl.RsaPkcs1Sig.PPC64LE.Sign.codeP))

end VG.Impl.RsaPkcs1Sig.PPC64LE.Fn
