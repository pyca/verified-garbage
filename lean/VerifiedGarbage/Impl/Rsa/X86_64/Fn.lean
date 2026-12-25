module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Rsa.X86_64
public import VerifiedGarbage.Impl.Rsa.X86_64.PrivPre
public import VerifiedGarbage.Impl.Rsa.X86_64.Keys
public import VerifiedGarbage.Impl.Rsa.X86_64.RecoverDet
public import VerifiedGarbage.Impl.Rsa.X86_64.CheckKey
public import VerifiedGarbage.Impl.Rsa.X86_64.KeyCalls
public import VerifiedGarbage.Impl.Bignum.X86_64.MontFn
public import VerifiedGarbage.Impl.Bignum.X86_64.MontFnAdx
public import VerifiedGarbage.Impl.Bignum.X86_64.R2Adx
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots

/-! # RSA's key functions on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and the `n` bytes of stack its frames use zeroed.
-/

@[expose] public section

namespace VG.Impl.Rsa.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)
open VG.Impl.Bignum.X86_64

/-- Montgomery multiplication as a call of `vg_rsa_mont_mul`. -/
abbrev mmBase : Nat → Nat → Nat → Prog isa := MontFn.call "vg_rsa_mont_mul" MontFn.mulBase

/-- Montgomery multiplication as a call of `vg_rsa_mont_mul_adx`. -/
abbrev mmAdx : Nat → Nat → Nat → Prog isa := MontFn.call "vg_rsa_mont_mul_adx" MontFn.mulAdx

/-- `Spec.Rsa.publicPrecomputeApi`'s function as emitted. -/
def publicPrecompute.body : Prog isa := scrubAll .sse 32 8 (Precompute.code mmBase)

/-- `publicPrecompute.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicPrecompute : Prog isa := Impl.Frame.X86_64.framed publicPrecompute.body

/-- `Spec.Rsa.publicPrecomputeApi`'s function with ADX as emitted. -/
def publicPrecomputeAdx.body : Prog isa := scrubAll .sse 32 8 (Precompute.code mmAdx (R2Adx.choice mmAdx))

/-- `publicPrecomputeAdx.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicPrecomputeAdx : Prog isa := Impl.Frame.X86_64.framed publicPrecomputeAdx.body

/-- Montgomery multiplication as a call, through the slot `[rsp + d]`, of the
function `name`, whose code is `body`. -/
def mmSlot (d : Nat) (name : String) (body : Prog isa) (o a b : Nat) : Prog isa :=
  .seq (.block (MontFn.args o a b)) (.icall (.callm { base := .rsp, disp := (d : Int) }) name body (.block []))

/-- `vg_rsa_private_precompute_shared`: `PrivPre.code`, calling the
Montgomery multiplication `name` (code `body`) through the slot above its
four stack arguments. Its code is the same whatever the multiplication is. -/
def privatePrecomputeShared (name : String) (body : Prog isa) : Prog isa :=
  PrivPre.code (mmSlot 40 name body)

/-- `Spec.Rsa.privatePrecomputeApi`'s function as emitted over the Montgomery
multiplication `name` (code `body`): it calls `privatePrecomputeShared` with
the multiplication's address. Its frame (40 bytes), its call (8) and
`privatePrecomputeShared` (8) use 56 bytes of stack. It reads its stack arguments 16 bytes
higher than the ABI has them, above the frame record `privatePrecomputeVia` adds. -/
def privatePrecomputeVia.body (name : String) (body : Prog isa) : Prog isa :=
  scrubAll .sse 32 56 (ForwardCall.X86_64.forwardSG 40 16 4 [name] "vg_rsa_private_precompute_shared"
    (privatePrecomputeShared name body))

/-- `privatePrecomputeVia.body` in a frame record of Go's shape (`goFramed`). -/
def privatePrecomputeVia (name : String) (body : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed (privatePrecomputeVia.body name body)

/-- `Spec.Rsa.privatePrecomputeApi`'s function as emitted. -/
def privatePrecompute : Prog isa := privatePrecomputeVia "vg_rsa_mont_mul" MontFn.mulBase

/-- `Spec.Rsa.privatePrecomputeApi`'s function with ADX as emitted. -/
def privatePrecomputeAdx : Prog isa := privatePrecomputeVia "vg_rsa_mont_mul_adx" MontFn.mulAdx

/-- `Spec.Rsa.crtValuesApi`'s function as emitted: a frame record in Go's
shape, and in it a forwarding call that copies the ten stack arguments to
the code, `vg_rsa_crt_values_body`, then the cleanup of the whole stack. -/
def crtValues : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .sse 32 (24 + 104 + 8) <|
    ForwardCall.X86_64.forwardG 104 16 10 "vg_rsa_crt_values_body" KeyCalls.CrtValues.codeCall

/-- `Spec.Rsa.recoverPrimesDetApi`'s function as emitted, as `crtValues`
with its six stack arguments. -/
def recoverPrimesDet : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .sse 32 (16 + 72 + 8) <|
    ForwardCall.X86_64.forwardG 72 16 6 "vg_rsa_recover_primes_det_body" KeyCalls.RecoverDet.codeCall

/-- `Spec.Rsa.checkKeyApi`'s function as emitted, as `crtValues` with its
twelve stack arguments. -/
def checkKey : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .sse 32 (16 + 104 + 8) <|
    ForwardCall.X86_64.forwardG 104 16 12 "vg_rsa_check_key_body" KeyCalls.CheckKey.codeCall

end VG.Impl.Rsa.X86_64.Fn
