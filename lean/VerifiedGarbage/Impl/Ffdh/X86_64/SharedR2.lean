module

public import VerifiedGarbage.Impl.ForwardCall.X86_64
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Ffdh.X86_64.ScalarPower

/-! # Common scalar Montgomery precomputation for x86-64 FFDH

The scalar arithmetic's precomputation calls no other functions. Its
domain and precompute callers already allow eight stack bytes, enough for
one return address.
-/

@[expose] public section

namespace VG.Impl.Ffdh.X86_64.SharedR2

open VG.X86_64
open VG.Impl.Ffdh.X86_64.Domain
open VG.Impl.Bignum.X86_64

/-- Keep the baseline backend's shared multiplication calls outside the
precomputation helper, whose own multiplication stays inline. -/
def mul : Nat → Nat → Nat → Prog isa := MontFn.call "vg_rsa_mont_mul" MontFn.mulBase

variable (ex : Nat → Nat → List (Prog isa))

def precompute : Prog isa := Cached.Precompute.code mul ScalarPower.prepareR2

def publicCode : Prog isa := CheckPublic.code mul ex ScalarPower.prepareR2

end VG.Impl.Ffdh.X86_64.SharedR2

namespace VG.Impl.Ffdh.X86_64.Fn

open VG.X86_64 VG.Impl.Scrub.X86_64

def precomputeSharedR2 : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .sse 32 (16 + 8 + 8) <|
    ForwardCall.X86_64.forwardG 8 16 1 "vg_ffdh_generate_key_precompute_body" SharedR2.precompute

def checkPublicSharedR2 (ex : Nat → Nat → List (Prog isa)) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll .sse 32 32 <|
    ForwardCall.X86_64.forwardG 8 16 1 "vg_ffdh_check_public_body" (SharedR2.publicCode ex)

end VG.Impl.Ffdh.X86_64.Fn
