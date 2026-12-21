module

public import VerifiedGarbage.Impl.RsaPkcs1Sig.AArch64.Sign
public import VerifiedGarbage.Impl.RsaPkcs1Sig.AArch64.Precomputed
public import VerifiedGarbage.Impl.RsaPkcs1Sig.AArch64.RecoverPrecomputed
public import VerifiedGarbage.Impl.Rsa.AArch64.PrivChecked
public import VerifiedGarbage.Impl.Scrub.AArch64.WritesL
public import VerifiedGarbage.Impl.Frame.AArch64.Args

/-! # RSASSA-PKCS1-v1_5 with a precomputed key on AArch64: the functions as emitted

Each function's code, then its cleanup: the registers the code may write
cleared, and its stack zeroed (`scrubOfC`, `scrubOfLC`). -/

@[expose] public section

namespace VG.Impl.RsaPkcs1Sig.AArch64.Fn

open VG VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubOfC scrubOfLC)
open VG.Impl.Rsa.AArch64.PrivChecked (Crt)

/-- `vg_rsa_pkcs1_sign_precomputed`'s code, cleanup included, before the function is put in its frame. -/
def signPrecomputed.body (c : Crt) : Prog isa :=
  scrubOfLC 4400 32 (Sign.codeP c.privPName c.privP)

/-- `vg_rsa_pkcs1_sign_precomputed` with the implementation `c` of the
private-key operation: its frame of 1152 bytes over the 3248 of
`vg_rsa_private_checked_precomputed`. -/
def signPrecomputed (c : Crt) : Prog isa :=
  Impl.Frame.AArch64.framedArgs 15 (Impl.Frame.AArch64.recordCalls 4 (signPrecomputed.body c))

/-- `vg_rsa_pkcs1_verify_precomputed`'s code, cleanup included, before the function is put in its frame. -/
def verifyPrecomputed.body (pubName : String) (pub : Prog isa) : Prog isa :=
  scrubOfC 2144 32 (Precomputed.code pubName pub)

/-- `vg_rsa_pkcs1_verify_precomputed` calling the public-key operation
`pub`: its frame of 2128 bytes, and the two words of arguments it passes on
the stack. -/
def verifyPrecomputed (pubName : String) (pub : Prog isa) : Prog isa :=
  Impl.Frame.AArch64.framedArgs 5 (Impl.Frame.AArch64.recordCalls 2 (verifyPrecomputed.body pubName pub))

/-- `vg_rsa_pkcs1_recover_precomputed`'s code, cleanup included, before the function is put in its frame. -/
def recoverPrecomputed.body (pubName : String) (pub : Prog isa) : Prog isa :=
  scrubOfC 2144 32 (RecoverPrecomputed.code pubName pub)

/-- `vg_rsa_pkcs1_recover_precomputed` calling the public-key operation
`pub`, with the stack of `verifyPrecomputed`. -/
def recoverPrecomputed (pubName : String) (pub : Prog isa) : Prog isa :=
  Impl.Frame.AArch64.framedArgs 5 (Impl.Frame.AArch64.recordCalls 2 (recoverPrecomputed.body pubName pub))

end VG.Impl.RsaPkcs1Sig.AArch64.Fn
