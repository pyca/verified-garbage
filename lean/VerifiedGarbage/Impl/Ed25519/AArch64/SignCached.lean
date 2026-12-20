module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Ed25519.AArch64.PublicKey
public import VerifiedGarbage.Impl.Ed25519.AArch64.SignCached.Prefix
public import VerifiedGarbage.Impl.Ed25519.AArch64.MulAdd
public import VerifiedGarbage.Impl.Sha512.AArch64.Stream
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Spec.Sha512.Contract

/-! Complete signing from the seed's cached SHA-512 digest. SHA-512 is generic over its compression
implementation. The local frame holds scalar32, prefix64, nonce96,
challenge128 and digest192; the original six arguments are saved at256.
SHA-512 state and working memory use scratch[0..880). All secret local
buffers are in the stack, which the cleanup zeroes. -/

@[expose] public section

namespace VG.Impl.Ed25519.AArch64.SignCached
open VG.AArch64 VG.Impl.Ed25519.AArch64.Whole

def initArgs : List Instr := setup [(.x0, .caller 5 0)]
def inputArgs (source count : Nat) : List Instr :=
  setup [(.x0, .caller 5 0), (.x1, .const count), (.x2, .caller source 0),
    (.x3, .const 32), (.x4, .caller 5 192)]
def prefixArgs : List Instr :=
  setup [(.x0, .caller 5 0), (.x1, .const 0), (.x2, .frame 64),
    (.x3, .const 32), (.x4, .caller 5 192)]
def messageArgs (count : Nat) : List Instr :=
  setup [(.x0, .caller 5 0), (.x1, .const count), (.x2, .caller 3 0),
    (.x3, .caller 4 0), (.x4, .caller 5 192)]
def finalizeArgs (prefixLen : Nat) (withMessage : Bool) : List Instr :=
  setup [(.x0, .caller 5 0), (.x1, if withMessage then .caller 4 prefixLen else .const prefixLen),
    (.x2, .frame 192), (.x3, .caller 5 192)]

def init : Prog isa := callWith initArgs Spec.Sha512.init512Api.name
  (Sha512.AArch64.Stream.init Spec.Sha512.H0_512)
def update (compress : Prog isa) (suffix : String) (args : List Instr) (via : Bool := false) : Prog isa :=
  callWith args ("vg_sha512_update_scratch" ++ suffix) (Sha512.AArch64.Stream.updateWith suffix compress)
    via (addrAt 0)
def finalize (compress : Prog isa) (suffix : String) (n : Nat) (b : Bool) (via : Bool := false) : Prog isa :=
  callWith (finalizeArgs n b) ("vg_sha512_finalize_scratch" ++ suffix)
    (Sha512.AArch64.Stream.finalizeWith suffix compress)
    via (addrAt 1)

def saveSecret : List Instr := PublicKey.prune ++ copyPrefix

def hashNonce (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  .seq init (.seq (update compress suffix prefixArgs via)
    (.seq (update compress suffix (messageArgs 32) via) (finalize compress suffix 32 true via)))
def reduceArgs (out : Nat) : List Instr :=
  setup [(.x0, .frame out), (.x1, .frame 192), (.x2, .caller 5 0)]
def reduce (out : Nat) : Prog isa :=
  callWith (reduceArgs out) "vg_ed25519_scalar_reduce" scalarReduce
def baseArgs : List Instr := setup [(.x0, .caller 0 0), (.x1, .frame 96), (.x2, .caller 5 0)]
def hashChallenge (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  .seq init (.seq (update compress suffix (inputArgs 0 0) via)
    (.seq (update compress suffix (inputArgs 2 32) via)
      (.seq (update compress suffix (messageArgs 64) via) (finalize compress suffix 64 true via))))
def mulAddArgs : List Instr :=
  setup [(.x0, .caller 0 32), (.x1, .frame 96), (.x2, .frame 128),
    (.x3, .frame 32), (.x4, .caller 5 0)]

def nonceCode (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  .seq (hashNonce compress suffix via) (.seq (reduce 96)
    (callWith baseArgs "vg_ed25519_scalar_base" scalarBase))
def challengeCode (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  .seq (hashChallenge compress suffix via) (.seq (reduce 128)
    (callWith mulAddArgs "vg_ed25519_scalar_mul_add" scalarMulAdd))
/-- Signing after `secret`, which leaves the seed's SHA-512 digest at `frame 192`. -/
def bodyFrom (secret : Prog isa) (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  .seq (.seq secret (.block saveSecret)) (.seq (nonceCode compress suffix via)
    (challengeCode compress suffix via))
/-- `vg_ed25519_sign_expanded`: signing with the seed's cached SHA-512 digest
(`signExpandedContract`), copied to `frame 192` by `PublicKey.copyExpanded`. -/
def codeExpanded (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  wrap (bodyFrom PublicKey.copyExpanded compress suffix via)

/-! ## The function, as emitted -/

namespace Fn

/-- `vg_ed25519_sign_expanded` over an implementation of SHA-512's compression
function: it calls `codeExpanded`, which is the same for every implementation, with
the addresses of SHA-512's functions in its frame (`entryS`), then its cleanup
(`Impl.Scrub.AArch64.scrubAllC`) clears the registers that the
calling convention does not preserve and
zeroes its 384 bytes of stack, so that it returns without secret residue. -/
def signExpanded (c : Sha512.AArch64.Stream.Compress) : Prog isa :=
  Impl.Frame.AArch64.framed <| Impl.Frame.AArch64.recordCalls 2 <| Impl.Scrub.AArch64.scrubAllC 384 0 Impl.Scrub.AArch64.Clear.all
    (Impl.Sha3.AArch64.entryS (addrs c.suffix) [] "vg_ed25519_sign_expanded_core" (codeExpanded c.code c.suffix (via := true)))

end Fn

end VG.Impl.Ed25519.AArch64.SignCached
