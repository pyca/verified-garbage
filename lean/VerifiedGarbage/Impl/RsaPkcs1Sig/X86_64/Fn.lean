module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.RsaPkcs1Sig.X86_64.Sign
public import VerifiedGarbage.Impl.RsaPkcs1Sig.X86_64.Precomputed
public import VerifiedGarbage.Impl.RsaPkcs1Sig.X86_64.RecoverPrecomputed

/-! # RSASSA-PKCS1-v1_5 on x86-64: the functions as emitted

Each function over the implementations it calls, then its cleanup
(`Impl.Scrub.X86_64.scrubAll v rb n`) at the level `v` of the vector
instructions of its code and theirs: every vector register at that level and
every caller-saved register but the `rb` bits of the result cleared, and the
`n` bytes of stack its frames and calls use zeroed.
-/

@[expose] public section

namespace VG.Impl.RsaPkcs1Sig.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)
open VG.Impl.ForwardCall.X86_64 (forwardSG)

/-- A call of `c` through the slot at `[rsp + d]`, which holds its address. -/
def slotCall (d : Nat) (n : String) (c : Prog isa) : Prog isa :=
  .icall (.callm { base := .rsp, disp := (d : Int) }) n c (.block [])

/-- `vg_rsa_pkcs1_sign_precomputed_shared`: `Sign.codeP`, calling the private
operation through a slot above its 17 stack arguments. Its code is the same
whatever that is, and so is that of the functions after it. -/
def signShared (privName : String) (priv : Prog isa) : Prog isa :=
  Sign.codeP privName priv (slotCall (Sign.frameBytes + 8 * 18))

/-- `vg_rsa_pkcs1_verify_precomputed_shared`: `Precomputed.code`, calling the
public operation through a slot above its 7 stack arguments. -/
def verifyShared (pubName : String) (pub : Prog isa) : Prog isa :=
  Precomputed.code pubName pub (slotCall (Verify.frameBytes + 8 * 8))

/-- `vg_rsa_pkcs1_recover_precomputed_shared`: `RecoverPrecomputed.code`,
calling the public operation through a slot above its 7 stack arguments. -/
def recoverShared (pubName : String) (pub : Prog isa) : Prog isa :=
  RecoverPrecomputed.code pubName pub (slotCall (Verify.frameBytes + 8 * 8))

/-- `Spec.RsaPkcs1Sig.signPrecomputedApi`'s function as emitted, which calls
`signShared` with the address of the checked private operation `priv` named
`privName`: the cleanup zeroes the 2584 bytes of stack its frame (152), its
call (8) and `signShared` (2424) use. -/
def signPrecomputed.body (v : VecLevel) (privName : String) (priv : Prog isa) : Prog isa :=
  scrubAll v 32 2584 (forwardSG 152 16 17 [privName] "vg_rsa_pkcs1_sign_precomputed_shared" (signShared privName priv))

/-- `signPrecomputed.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where the body reads them. -/
def signPrecomputed (v : VecLevel) (privName : String) (priv : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed (signPrecomputed.body v privName priv)

/-- `Spec.RsaPkcs1Sig.verifyPrecomputedApi`'s function as emitted, which calls
`verifyShared` with the address of the public operation `pub` named `pubName`:
the cleanup zeroes the 2232 bytes of stack its frame (72), its call (8) and
`verifyShared` (2152) use. -/
def verifyPrecomputed.body (v : VecLevel) (pubName : String) (pub : Prog isa) : Prog isa :=
  scrubAll v 32 2232 (forwardSG 72 16 7 [pubName] "vg_rsa_pkcs1_verify_precomputed_shared" (verifyShared pubName pub))

/-- `verifyPrecomputed.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where the body reads them. -/
def verifyPrecomputed (v : VecLevel) (pubName : String) (pub : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed (verifyPrecomputed.body v pubName pub)

/-- `Spec.RsaPkcs1Sig.recoverPrecomputedApi`'s function as emitted, which
calls `recoverShared` with the address of the public operation `pub` named
`pubName`: the cleanup zeroes the 2232 bytes of stack its frame (72), its call
(8) and `recoverShared` (2152) use. -/
def recoverPrecomputed.body (v : VecLevel) (pubName : String) (pub : Prog isa) : Prog isa :=
  scrubAll v 32 2232 (forwardSG 72 16 7 [pubName] "vg_rsa_pkcs1_recover_precomputed_shared" (recoverShared pubName pub))

/-- `recoverPrecomputed.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where the body reads them. -/
def recoverPrecomputed (v : VecLevel) (pubName : String) (pub : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed (recoverPrecomputed.body v pubName pub)

end VG.Impl.RsaPkcs1Sig.X86_64.Fn
