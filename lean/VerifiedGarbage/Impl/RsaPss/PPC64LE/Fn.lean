module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.Frame.PPC64LE.ArgsWiped
public import VerifiedGarbage.Impl.RsaPss.PPC64LE.Sign
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# RSASSA-PSS on PPC64LE: the functions as emitted

`vg_rsa_pss_verify_precomputed` and `vg_rsa_pss_sign_precomputed`, calling
the message's hash functions `f` and MGF1's `g` through their tables, each
followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`): the result's 32 bits,
the bytes of stack its frames and those of the functions it calls use, which
the cleanup zeroes, and every volatile register (`Clear.all`), since the
functions its tables hold may write any, which the cleanup clears, so that
it returns without secret residue (`Proof/RsaPss/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.RsaPss.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared)
open VG.Impl.Frame.PPC64LE (framedArgs framedArgsWiped)
open VG.Impl.RsaOaep.PPC64LE (Fns)

/-- `vg_rsa_pss_verify_precomputed`, calling the hash functions `f` and `g`, as emitted. -/
def verifyPrecomputed (f : MdFns) (g : Fns) : Prog isa :=
  framedArgsWiped 8 (scrubAll 32 304 Impl.Scrub.PPC64LE.Clear.all (Impl.RsaPss.PPC64LE.verifyPrecomputed f g))

/-- `vg_rsa_pss_sign_precomputed`, calling the hash functions `f` and `g`, as emitted. -/
def signP (f : MdFns) (g : Fns) : Prog isa :=
  framedArgs 18 (scrubAllShared 32 5488 (Impl.RsaPss.PPC64LE.Sign.signP f g))

end VG.Impl.RsaPss.PPC64LE.Fn
