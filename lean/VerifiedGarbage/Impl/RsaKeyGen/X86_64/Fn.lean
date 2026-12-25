module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.RsaKeyGen.X86_64.KeyInit
public import VerifiedGarbage.Impl.RsaKeyGen.X86_64.Generate
public import VerifiedGarbage.Impl.RsaKeyGen.X86_64.Key
public import VerifiedGarbage.Impl.RsaKeyGen.X86_64.Search
public import VerifiedGarbage.Impl.RsaKeyGen.X86_64.SharedCandidate
public import VerifiedGarbage.Impl.MillerRabin.X86_64.Caller
public import VerifiedGarbage.Impl.Bignum.X86_64.MontFn
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Impl.Frame.X86_64

/-! # RSA key generation on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and the `n` bytes of stack its frames use zeroed.
-/

@[expose] public section

namespace VG.Impl.RsaKeyGen.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- `Spec.RsaKeyGen.keyInitApi`'s function as emitted. -/
def keyInit : Prog isa := scrubAll .sse 32 0 KeyInit.init

/-- A call of the function `n`, whose code is `c`, through the slot `d`
bytes above the stack pointer. -/
def slotAt (d : Nat) (n : String) (c : Prog isa) : Prog isa :=
  .icall (.callm { base := .rsp, disp := (d : Int) }) n c (.block [])

/-- The slots of the Montgomery multiplication and of the Miller–Rabin round
from the candidate: `keySearchVia` stores them above its two stack arguments
(24 and 32 bytes above the stack pointer at `keySearchShared`'s entry), which
calls the search from its frame (160 bytes and 48 more), and the search the
candidate from its own (160 and 40 more). -/
def mulSlot : Nat := 24 + 160 + 48 + 8 + 160 + 40 + 8

/-- `vg_rsa_generate_shared`: key generation, its candidate calling the
Montgomery multiplication `mulName` (code `mul`) and the Miller–Rabin round
`roundName` (code `round`) through slots. Its code is the same whatever they
are. -/
def keySearchShared (mulName : String) (mul : Prog isa) (roundName : String) (round : Prog isa) : Prog isa :=
  Generate.code (.call "vg_rsa_prime_search_shared" (Search.code (.call "vg_rsa_keygen_candidate_shared"
    (Candidate.codeWith (fun o a b => .seq (.block (Bignum.X86_64.MontFn.args o a b)) (slotAt mulSlot mulName mul))
      (.seq (.block MillerRabin.X86_64.Caller.save) (.seq (slotAt (mulSlot + 8) roundName round)
        (.block MillerRabin.X86_64.Caller.restore)))))))
    (.call "vg_rsa_keygen_key" Key.codeCall)

/-- `Spec.RsaKeyGen.keySearchApi`'s function as emitted, over the Montgomery
multiplication `mulName` (code `mul`) and the Miller–Rabin round `roundName`
(code `round`), its cleanup at the level `v`: it calls `keySearchShared` with
their addresses. Its frame (40 bytes), its call (8) and `keySearchShared`
(552) use 600 bytes of stack. -/
def keySearchVia.body (v : VecLevel) (mulName : String) (mul : Prog isa) (roundName : String) (round : Prog isa) :
    Prog isa :=
  scrubAll v 32 600 (ForwardCall.X86_64.forwardSG 40 16 2 [mulName, roundName] "vg_rsa_generate_shared"
    (keySearchShared mulName mul roundName round))

/-- `keySearchVia.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where the body reads them. -/
def keySearchVia (v : VecLevel) (mulName : String) (mul : Prog isa) (roundName : String) (round : Prog isa) :
    Prog isa :=
  Impl.Frame.X86_64.goFramed (keySearchVia.body v mulName mul roundName round)

end VG.Impl.RsaKeyGen.X86_64.Fn
