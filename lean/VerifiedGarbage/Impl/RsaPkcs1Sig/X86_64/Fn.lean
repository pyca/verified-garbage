module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Impl.Save.X86_64Args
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
open VG.Impl.ForwardCall.X86_64 (forwardS)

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
call (8) and `signShared` (2424) use, in a frame that saves `rbp` and copies
the 17 stack arguments (`withSaveArgs`). -/
def signPrecomputed (v : VecLevel) (privName : String) (priv : Prog isa) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 152 17
    (scrubAll v 32 2584 (forwardS 152 17 [privName] "vg_rsa_pkcs1_sign_precomputed_shared" (signShared privName priv)))

/-- `Spec.RsaPkcs1Sig.verifyPrecomputedApi`'s function as emitted, which calls
`verifyShared` with the address of the public operation `pub` named `pubName`:
the cleanup zeroes the 2232 bytes of stack its frame (72), its call (8) and
`verifyShared` (2152) use, in a frame that saves `rbp` and copies the 7 stack
arguments (`withSaveArgs`). -/
def verifyPrecomputed (v : VecLevel) (pubName : String) (pub : Prog isa) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 72 7
    (scrubAll v 32 2232 (forwardS 72 7 [pubName] "vg_rsa_pkcs1_verify_precomputed_shared" (verifyShared pubName pub)))

/-- `Spec.RsaPkcs1Sig.recoverPrecomputedApi`'s function as emitted, which
calls `recoverShared` with the address of the public operation `pub` named
`pubName`: the cleanup zeroes the 2232 bytes of stack its frame (72), its call
(8) and `recoverShared` (2152) use, in a frame that saves `rbp` and copies the 7 stack
arguments (`withSaveArgs`). -/
def recoverPrecomputed (v : VecLevel) (pubName : String) (pub : Prog isa) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 72 7
    (scrubAll v 32 2232 (forwardS 72 7 [pubName] "vg_rsa_pkcs1_recover_precomputed_shared" (recoverShared pubName pub)))

end VG.Impl.RsaPkcs1Sig.X86_64.Fn
