module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.RsaPss.X86_64.Encoding
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.ForwardCall.X86_64

/-! # RSASSA-PSS on x86-64: the functions as emitted

Each function over the tables of the hash functions it calls and the
implementation of the RSA operation, then its cleanup
(`Impl.Scrub.X86_64.scrubAll v rb n`), as RSAES-OAEP's
(`Impl/RsaOaep/X86_64/Fn.lean`).
-/

@[expose] public section

namespace VG.Impl.RsaPss.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll loopMin loopMinCold)

/-- `Spec.RsaPss.signPrecomputedMdTableApi`'s function as emitted, over the
hash functions `f` and `g` and the checked private operation `privC` named
`privN`: inside a frame record in Go's shape (`Impl.Frame.X86_64.goFramed`),
its cleanup, around a call of the signing as an internal function
(`vg_rsa_pss_sign_precomputed_body` and the registration's `suffix`) with
its 20 stack arguments copied down below the record
(`Impl.ForwardCall.X86_64.forwardG`). -/
def signPrecomputed (v : VecLevel) (suffix : String) (f : MdFns) (g : Impl.Mgf1.X86_64.Table.Fns)
    (privN : String) (privC : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 32 (1624 + 168 + 8) <|
    Impl.ForwardCall.X86_64.forwardG 168 16 20 ("vg_rsa_pss_sign_precomputed_body" ++ suffix)
      (signCP f g privN privC)

/-- The fewest granules a loop of `verifyPrecomputed`'s cleanup zeroes:
`loopMinCold`, but for the public operation over AVX-512 IFMA (level
`evex`), `vg_rsa_pss_verify_precomputed_rsa_ifma`, whose
`rsa_pss_sha256_mgf1_sha256_verify/384` was 1.14% slower with it on an EPYC
9V74 (Benchmarks run 49347041514, its IFMA job's rerun). -/
def verifyLm (v : VecLevel) : Nat := if v = .evex then loopMin else loopMinCold

/-- `Spec.RsaPss.verifyPrecomputedMdTableApi`'s function as emitted, over the
hash functions `f` and `g` and the public operation `pubC` named `pubN`,
framed as `signPrecomputed` (`vg_rsa_pss_verify_precomputed_body` and the
registration's `suffix`, 10 stack arguments). -/
def verifyPrecomputed (v : VecLevel) (suffix : String) (f : MdFns) (g : Impl.Mgf1.X86_64.Table.Fns)
    (pubN : String) (pubC : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 32 (808 + 104 + 8) (lm := verifyLm v) <|
    Impl.ForwardCall.X86_64.forwardG 104 16 10 ("vg_rsa_pss_verify_precomputed_body" ++ suffix)
      (verifyC f g pubN pubC)

end VG.Impl.RsaPss.X86_64.Fn
