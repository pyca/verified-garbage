module

public import VerifiedGarbage.Impl.ForwardCall.X86_64
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Ffdh.X86_64.Fn
public import VerifiedGarbage.Impl.Ffdh.X86_64.Ifma

/-!
# FFDH's domain operations with one IFMA exponentiation (x86-64)

The domain operations over the IFMA exponentiation call it as a function: the
code is that of the operation with the exponentiation in place. The call is one more level of
calls, so the operations use 16 bytes of stack.
-/

@[expose] public section

namespace VG.Impl.Ffdh.X86_64.IfmaShared

open VG VG.X86_64

variable (mul : Nat → Nat → Nat → Prog isa)

/-- The exponentiation, by a call. -/
def expCall (sp sl : Nat) : Prog isa :=
  .call "vg_ffdh_exp_ifma" (Bignum.X86_64.seqs (Ifma.codeC mul sp sl))

def exp (sp sl : Nat) : List (Prog isa) := [expCall mul sp sl]

def publicCode : Prog isa := Domain.CheckPublic.code mul (exp mul) (Fn.r2 mul .call)

def exchangeCode : Prog isa := Domain.Exchange.code mul (exp mul) (Fn.r2 mul .call)

def privateCode : Prog isa := Domain.CheckPrivate.code mul (exp mul) (Fn.r2 mul .call)

def deriveCode : Prog isa := Domain.DerivePublic.code mul (exp mul) (Fn.r2 mul .call)

def domainCode : Prog isa :=
  VettedValidation.code (Domain.CheckDomain.code mul (exp mul) (Fn.r2 mul .call))

end VG.Impl.Ffdh.X86_64.IfmaShared

namespace VG.Impl.Ffdh.X86_64.Fn

open VG.X86_64 VG.Impl.Scrub.X86_64

variable (mul : Nat → Nat → Nat → Prog isa)

/-- `Spec.Ffdh.checkPublicApi`'s function as emitted, calling the IFMA exponentiation:
inside a frame record in Go's shape (`goFramed`), a forwarding call copies its stack
argument to its code, an internal function, then its cleanup. -/
def checkPublicIfma : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .evex 32 32 <|
    ForwardCall.X86_64.forwardG 8 16 1 "vg_ffdh_check_public_body_mr_adx_exp_ifma" (IfmaShared.publicCode mul)

/-- `Spec.Ffdh.exchangeApi`'s function, as `checkPublicIfma`. -/
def exchangeIfma : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .evex 32 64 <|
    ForwardCall.X86_64.forwardG 40 16 5 "vg_ffdh_exchange_body_mr_adx_exp_ifma" (IfmaShared.exchangeCode mul)

/-- `Spec.Ffdh.checkPrivateApi`'s function, as `checkPublicIfma`. -/
def checkPrivateIfma : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .evex 32 48 <|
    ForwardCall.X86_64.forwardG 24 16 3 "vg_ffdh_check_private_body_mr_adx_exp_ifma" (IfmaShared.privateCode mul)

/-- `Spec.Ffdh.derivePublicApi`'s function, as `checkPublicIfma`. -/
def derivePublicIfma : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .evex 32 48 <|
    ForwardCall.X86_64.forwardG 24 16 3 "vg_ffdh_derive_public_body_mr_adx_exp_ifma" (IfmaShared.deriveCode mul)

/-- `Spec.Ffdh.checkDomainApi`'s function, as `checkPublicIfma`. -/
def checkDomainIfma.body : Prog isa := scrubAll .evex 32 16 (IfmaShared.domainCode mul)

/-- `checkDomainIfma.body` saving its own frame record. -/
def checkDomainIfma : Prog isa := Impl.Frame.X86_64.framed (checkDomainIfma.body mul)

end VG.Impl.Ffdh.X86_64.Fn
