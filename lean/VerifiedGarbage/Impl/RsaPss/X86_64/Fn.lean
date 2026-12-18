module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Save.X86_64Args
public import VerifiedGarbage.Impl.RsaPss.X86_64.Encoding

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
`privN`, in a frame that saves `rbp` and copies its 20 stack arguments
(`withSaveArgs`). -/
def signPrecomputed (v : VecLevel) (f : MdFns) (g : Impl.Mgf1.X86_64.Table.Fns) (privN : String)
    (privC : Prog isa) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 168 20 (scrubAll v 32 1624 (signCP f g privN privC))

/-- The fewest granules a loop of `verifyPrecomputed`'s cleanup zeroes:
`loopMinCold`, but for the public operation over AVX-512 IFMA (level
`evex`), `vg_rsa_pss_verify_precomputed_rsa_ifma`, whose
`rsa_pss_sha256_mgf1_sha256_verify/384` was 1.14% slower with it on an EPYC
9V74 (Benchmarks run 49347041514, its IFMA job's rerun). -/
def verifyLm (v : VecLevel) : Nat := if v = .evex then loopMin else loopMinCold

/-- `Spec.RsaPss.verifyPrecomputedMdTableApi`'s function as emitted, over the
hash functions `f` and `g` and the public operation `pubC` named `pubN`, in
a frame that saves `rbp` and copies its ten stack arguments (`withSaveArgs`). -/
def verifyPrecomputed (v : VecLevel) (f : MdFns) (g : Impl.Mgf1.X86_64.Table.Fns) (pubN : String)
    (pubC : Prog isa) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 88 10 (scrubAll v 32 808 (verifyC f g pubN pubC) (lm := verifyLm v))

end VG.Impl.RsaPss.X86_64.Fn
