module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Ed25519.AArch64.Verify
public import VerifiedGarbage.Impl.Ed25519.AArch64.Whole.Setup
public import VerifiedGarbage.Impl.Ed25519.AArch64.Whole.Entry
public import VerifiedGarbage.Impl.Ed25519.AArch64.Whole.Wipe
public import VerifiedGarbage.Impl.Sha512.AArch64.Stream
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Spec.Sha512.Contract

/-! Whole-message verification with every SHA-512 backend. -/

@[expose] public section

namespace VG.Impl.Ed25519.AArch64.VerifyMessage
open VG.AArch64 VG.Impl.Ed25519.AArch64.Whole

def initArgs : List Instr := setup [(.x0, .caller 4 0)]
def prefixArgs (source count : Nat) : List Instr :=
  setup [(.x0, .caller 4 0), (.x1, .const count), (.x2, .caller source 0),
    (.x3, .const 32), (.x4, .caller 4 192)]
def messageArgs : List Instr :=
  setup [(.x0, .caller 4 0), (.x1, .const 64), (.x2, .caller 1 0),
    (.x3, .caller 2 0), (.x4, .caller 4 192)]
def finalizeArgs : List Instr :=
  setup [(.x0, .caller 4 0), (.x1, .caller 2 64), (.x2, .frame 192), (.x3, .caller 4 192)]

def init : Prog isa := callWith initArgs Spec.Sha512.init512Api.name
  (Sha512.AArch64.Stream.init Spec.Sha512.H0_512)
def update (compress : Prog isa) (suffix : String) (args : List Instr) (via : Bool := false) : Prog isa :=
  callWith args ("vg_sha512_update_scratch" ++ suffix) (Sha512.AArch64.Stream.updateWith suffix compress)
    via (addrAt 0)
def finalize (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  callWith finalizeArgs ("vg_sha512_finalize_scratch" ++ suffix) (Sha512.AArch64.Stream.finalizeWith suffix compress)
    via (addrAt 1)
def hash (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  .seq init (.seq (update compress suffix (prefixArgs 3 0) via)
    (.seq (update compress suffix (prefixArgs 0 32) via)
      (.seq (update compress suffix messageArgs via) (finalize compress suffix via))))
def reduceArgs : List Instr :=
  setup [(.x0, .frame 128), (.x1, .frame 192), (.x2, .caller 4 0)]
def extendChallenge : List Instr := zeroWords 20 4
def equationArgs : List Instr :=
  setup [(.x0, .caller 0 0), (.x1, .caller 3 0), (.x2, .frame 128), (.x3, .caller 4 0)]
def body (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa :=
  .seq (hash compress suffix via)
    (.seq (callWith reduceArgs "vg_ed25519_scalar_reduce" scalarReduce)
      (.seq (.block extendChallenge)
        (callWith equationArgs "vg_ed25519_verify_equation" verifyEquation)))
def code (compress : Prog isa) (suffix : String) (via : Bool := false) : Prog isa := wrap (body compress suffix via)

/-! ## The function, as emitted -/

namespace Fn

/-- `vg_ed25519_verify` over an implementation of SHA-512's compression
function: it calls `code`, which is the same for every implementation, with
the addresses of SHA-512's functions in its frame (`entryS`), then its cleanup
(`Impl.Scrub.AArch64.scrubAllC`) clears the registers that the
calling convention does not preserve, but its 32-bit result, and
zeroes its 384 bytes of stack, so that it returns without secret residue. -/
def verify (c : Sha512.AArch64.Stream.Compress) : Prog isa :=
  Impl.Frame.AArch64.framed <| Impl.Frame.AArch64.recordCalls 2 <| Impl.Scrub.AArch64.scrubAllC 384 32 Impl.Scrub.AArch64.Clear.all
    (Impl.Sha3.AArch64.entryS (addrs c.suffix) [] "vg_ed25519_verify_core" (code c.code c.suffix (via := true)))

end Fn

end VG.Impl.Ed25519.AArch64.VerifyMessage
