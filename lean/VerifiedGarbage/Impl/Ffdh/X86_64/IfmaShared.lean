module

public import VerifiedGarbage.Impl.Ffdh.X86_64.Fn
public import VerifiedGarbage.Impl.Ffdh.X86_64.Ifma

/-!
# FFDH's domain operations with one IFMA exponentiation (x86-64)

The domain operations over the IFMA exponentiation call it as a function, one
for each pair of slots that it reads its exponent from: the code is that of the
operation with the exponentiation in place. The call is one more level of
calls, so the operations use 16 bytes of stack.
-/

@[expose] public section

namespace VG.Impl.Ffdh.X86_64.IfmaShared

open VG VG.X86_64

variable (mul : Nat → Nat → Nat → Prog isa)

/-- The exponentiation, by the private value or by the order, by a call. -/
def expCall (sp sl : Nat) : Prog isa :=
  .call (if sp = Domain.sX then "vg_ffdh_exp_ifma_x" else "vg_ffdh_exp_ifma_order") (Bignum.X86_64.seqs (Ifma.codeC mul sp sl))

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

/-- `Spec.Ffdh.checkPublicApi`'s function as emitted, calling the IFMA exponentiation. -/
def checkPublicIfma : Prog isa := scrubAll .evex 32 16 (IfmaShared.publicCode mul)

/-- `Spec.Ffdh.exchangeApi`'s function, as `checkPublicIfma`. -/
def exchangeIfma : Prog isa := scrubAll .evex 32 16 (IfmaShared.exchangeCode mul)

/-- `Spec.Ffdh.checkPrivateApi`'s function, as `checkPublicIfma`. -/
def checkPrivateIfma : Prog isa := scrubAll .evex 32 16 (IfmaShared.privateCode mul)

/-- `Spec.Ffdh.derivePublicApi`'s function, as `checkPublicIfma`. -/
def derivePublicIfma : Prog isa := scrubAll .evex 32 16 (IfmaShared.deriveCode mul)

/-- `Spec.Ffdh.checkDomainApi`'s function, as `checkPublicIfma`. -/
def checkDomainIfma : Prog isa := scrubAll .evex 32 16 (IfmaShared.domainCode mul)

end VG.Impl.Ffdh.X86_64.Fn
