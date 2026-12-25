module

public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Impl.ForwardCall.X86_64
public import VerifiedGarbage.Impl.Bignum.X86_64.MontFn
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ffdh.X86_64.Generation.Init
public import VerifiedGarbage.Impl.Ffdh.X86_64.KeyGeneration.Init
public import VerifiedGarbage.Impl.Ffdh.X86_64.Cached
public import VerifiedGarbage.Impl.Ffdh.X86_64.Generation.Search
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.Core
public import VerifiedGarbage.Impl.MillerRabin.X86_64.Caller
public import VerifiedGarbage.Impl.Ffdh.X86_64.Exchange
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Ffdh.X86_64.CheckPrivate
public import VerifiedGarbage.Impl.Ffdh.X86_64.DerivePublic
public import VerifiedGarbage.Impl.Ffdh.X86_64.CheckDomain
public import VerifiedGarbage.Impl.Ffdh.X86_64.VettedValidation

/-! # FFDH on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and the `n` bytes of stack its frames use zeroed.
-/

@[expose] public section

namespace VG.Impl.Ffdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)
open VG.Impl.Bignum.X86_64 (R2Words.choice)

/-- `Spec.Ffdh.parameterInitApi`'s function as emitted. -/
def parameterInit : Prog isa := scrubAll .sse 32 0 Generation.init

/-- `Spec.Ffdh.keyInitApi`'s function as emitted. -/
def keyInit : Prog isa := scrubAll .sse 32 0 KeyGeneration.init

/-- The domain operations' `R² mod p` over the multiplication `mul`, the code
without multiplications included by `sh` (`R2Words`). -/
def r2 (mul : Nat → Nat → Nat → Prog isa) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block Domain.r2Head) (R2Words.choice mul sh)

/-- `Spec.Ffdh.generationPrecomputeApi`'s function as emitted, over the
Montgomery multiplication `mul`, its cleanup at the level `v`: a frame
record in Go's shape, then a forwarding call that copies its stack argument
to where the code reads it, the code taking 8 bytes of stack, its call's
frame 8 and its return address 8. The code is the internal function
`vg_ffdh_generate_key_precompute_body` with the variant's `suffix`. -/
def generationPrecompute (v : VecLevel) (mul : Nat → Nat → Nat → Prog isa) (suffix : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 32 (8 + 8 + 8) <|
    ForwardCall.X86_64.forwardG 8 16 1 ("vg_ffdh_generate_key_precompute_body" ++ suffix)
      (Cached.Precompute.code mul (r2 mul .call))

/-- The Montgomery multiplication `name`, whose code is `body`, called
through the slot `cachedKeySearch` stores above its nine stack arguments,
from the attempt `cachedKeyShared` calls from its frame of 56 bytes. -/
def cachedMulSlot (name : String) (body : Prog isa) (o a b : Nat) : Prog isa :=
  .seq (.block (Bignum.X86_64.MontFn.args o a b))
    (.icall (.callm { base := .rsp, disp := ((8 * 10 + 56 + 8 : Nat) : Int) }) name body (.block []))

/-- `vg_ffdh_generate_key_search_cached_shared`: the search, calling the
Montgomery multiplication through a slot. Its code is the same whatever the
multiplication is. -/
def cachedKeyShared (name : String) (body : Prog isa) : Prog isa :=
  Cached.Search.code (.call "vg_ffdh_generate_key_cached_shared"
    (Cached.Generate.code (cachedMulSlot name body) (r2 (cachedMulSlot name body) .call) .call))

/-- `Spec.Ffdh.cachedKeySearchApi`'s function as emitted, over the Montgomery
multiplication `name`, whose code is `body`: it calls `cachedKeyShared` with
its address. Its frame (88 bytes), its call (8) and `cachedKeyShared` (72)
use 168 bytes of stack. -/
def cachedKeySearchVia.body (v : VecLevel) (name : String) (body : Prog isa) : Prog isa :=
  scrubAll v 32 168 (ForwardCall.X86_64.forwardSG 88 16 9 [name] "vg_ffdh_generate_key_search_cached_shared"
    (cachedKeyShared name body))

/-- `cachedKeySearchVia.body` in a frame record of Go's shape (`goFramed`), above which its
stack arguments sit 16 bytes higher than the ABI has them, where the body reads them. -/
def cachedKeySearchVia (v : VecLevel) (name : String) (body : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed (cachedKeySearchVia.body v name body)

/-- A call of the function `n`, whose code is `c`, through slot `i` above the
four stack arguments of `searchShared`, from its frame of 32 bytes. -/
def searchSlot (i : Nat) (n : String) (c : Prog isa) : Prog isa :=
  .icall (.callm { base := .rsp, disp := ((32 + 8 * (5 + i) : Nat) : Int) }) n c (.block [])

/-- `vg_ffdh_generate_parameters_shared`: the search, calling the Montgomery
multiplication, the modulus's preparation and the Miller–Rabin round through
slots. Its code is the same whatever they are. -/
def searchShared (mulName : String) (mul : Prog isa) (prepareName : String) (prepare : Prog isa)
    (roundName : String) (round : Prog isa) : Prog isa :=
  Generation.Search.code (ParameterCandidate.code
    (fun o a b => .seq (.block (Bignum.X86_64.MontFn.args o a b)) (searchSlot 0 mulName mul))
    (searchSlot 1 prepareName prepare)
    (.seq (.block MillerRabin.X86_64.Caller.save) (.seq (searchSlot 2 roundName round)
      (.block MillerRabin.X86_64.Caller.restore))))

/-- `Spec.Ffdh.sievedParameterSearchApi`'s function as emitted, over the
Montgomery multiplication `mul` named `mulName`, the preparation with it named
`prepareName` and the Miller–Rabin round `round` named `roundName`: it calls
`searchShared` with their addresses. Its frame (56 bytes), its call (8) and
`searchShared` (160) use 224 bytes of stack. -/
def sievedParameterSearch.body (v : VecLevel) (mulName : String) (mul : Prog isa) (prepareName roundName : String)
    (round : Prog isa) : Prog isa :=
  scrubAll v 32 224 (ForwardCall.X86_64.forwardSG 56 16 4 [mulName, prepareName, roundName]
    "vg_ffdh_generate_parameters_shared" (searchShared mulName mul prepareName
      (ParameterCandidate.prepareModulus (Bignum.X86_64.MontFn.call mulName mul)
        (R2Words.choice (Bignum.X86_64.MontFn.call mulName mul))) roundName round))

/-- `sievedParameterSearch.body` in a frame record of Go's shape (`goFramed`), above which its
stack arguments sit 16 bytes higher than the ABI has them, where the body reads them. -/
def sievedParameterSearch (v : VecLevel) (mulName : String) (mul : Prog isa) (prepareName roundName : String)
    (round : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed (sievedParameterSearch.body v mulName mul prepareName roundName round)

/-- `Spec.Ffdh.checkPublicApi`'s function as emitted, over the Montgomery
multiplication `mul` and the exponentiation `ex`: inside a frame record in
Go's shape (`goFramed`), a forwarding call copies its 1 stack argument
to its code, the internal function `name`, then its cleanup at the level `v`. -/
def checkPublic (v : VecLevel) (name : String) (mul : Nat → Nat → Nat → Prog isa)
    (ex : Nat → Nat → List (Prog isa)) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 32 24 <|
    ForwardCall.X86_64.forwardG 8 16 1 name (Domain.CheckPublic.code mul ex (r2 mul .call))

/-- `Spec.Ffdh.exchangeApi`'s function as emitted, over the Montgomery
multiplication `mul` and the exponentiation `ex`: inside a frame record in
Go's shape (`goFramed`), a forwarding call copies its 5 stack arguments
to its code, the internal function `name`, then its cleanup at the level `v`. -/
def exchange (v : VecLevel) (name : String) (mul : Nat → Nat → Nat → Prog isa)
    (ex : Nat → Nat → List (Prog isa)) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 32 56 <|
    ForwardCall.X86_64.forwardG 40 16 5 name (Domain.Exchange.code mul ex (r2 mul .call))

/-- `Spec.Ffdh.checkPrivateApi`'s function as emitted, over the Montgomery
multiplication `mul` and the exponentiation `ex`: inside a frame record in
Go's shape (`goFramed`), a forwarding call copies its 3 stack arguments
to its code, the internal function `name`, then its cleanup at the level `v`. -/
def checkPrivate (v : VecLevel) (name : String) (mul : Nat → Nat → Nat → Prog isa)
    (ex : Nat → Nat → List (Prog isa)) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 32 40 <|
    ForwardCall.X86_64.forwardG 24 16 3 name (Domain.CheckPrivate.code mul ex (r2 mul .call))

/-- `Spec.Ffdh.derivePublicApi`'s function as emitted, over the Montgomery
multiplication `mul` and the exponentiation `ex`: inside a frame record in
Go's shape (`goFramed`), a forwarding call copies its 3 stack arguments
to its code, the internal function `name`, then its cleanup at the level `v`. -/
def derivePublic (v : VecLevel) (name : String) (mul : Nat → Nat → Nat → Prog isa)
    (ex : Nat → Nat → List (Prog isa)) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 32 40 <|
    ForwardCall.X86_64.forwardG 24 16 3 name (Domain.DerivePublic.code mul ex (r2 mul .call))

/-- `Spec.Ffdh.checkDomainApi`'s function as emitted, over the Montgomery
multiplication `mul` and the exponentiation `ex`, its cleanup at the level
`v`. -/
def checkDomain.body (v : VecLevel) (mul : Nat → Nat → Nat → Prog isa) (ex : Nat → Nat → List (Prog isa)) : Prog isa :=
  scrubAll v 32 8 (VettedValidation.code (Domain.CheckDomain.code mul ex (r2 mul .call)))

/-- `checkDomain.body` saving its own frame record. -/
def checkDomain (v : VecLevel) (mul : Nat → Nat → Nat → Prog isa) (ex : Nat → Nat → List (Prog isa)) : Prog isa :=
  Impl.Frame.X86_64.framed (checkDomain.body v mul ex)

end VG.Impl.Ffdh.X86_64.Fn
