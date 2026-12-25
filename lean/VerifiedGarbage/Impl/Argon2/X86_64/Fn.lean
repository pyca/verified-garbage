module

public import VerifiedGarbage.Impl.Argon2.X86_64.Derive
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-! # Argon2 on x86-64: the function as emitted

`vg_argon2_derive` over an implementation of G (`Compressor`) and of
BLAKE2b's streaming functions (`hash`), then its cleanup
(`Impl.Scrub.X86_64.scrubAll v 0 344`): every vector register at the level
`v` and every caller-saved register cleared, and its 344 bytes of stack
wiped (the residue analysis does not follow its code).
-/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll loopMinCold)

/-- Calls through slots above the 12 stack arguments of `shared`, from its
frame of 320 bytes: slot `i` holds the address of the function called by
`Caller.call i`. -/
@[reducible] def slots : Caller :=
  ⟨fun i n c => .icall (.callm { base := .rsp, disp := ((320 + 8 * (13 + i) : Nat) : Int) }) n c (.block [])⟩

/-- `vg_argon2_shared`: `Derive.code`, calling the functions it is generic
over through slots. Its code is the same whatever they are. -/
def shared [c : Compressor] (name : String) (hash : HPrime.Hash) : Prog isa := @Derive.code c slots name hash

/-- The functions `shared` calls through slots. -/
def fns [Compressor] (name : String) (hash : HPrime.Hash) : List String :=
  [Compressor.name, name, hash.updateName, hash.finalizeName]

/-- `Spec.Argon2.deriveApi`'s function as emitted, which calls `shared` with
the addresses of the functions it calls, its cleanup at the level `v`: the 488
bytes of stack its frame (136), its call (8) and `shared` (344) use zeroed. -/
def derive.body [Compressor] (v : VecLevel) (name : String) (hash : HPrime.Hash) : Prog isa :=
  scrubAll v 0 488 (Impl.ForwardCall.X86_64.forwardSG 136 16 12 (fns name hash) "vg_argon2_shared" (shared name hash))
    (lm := loopMinCold)

/-- `derive.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where the body reads them. -/
def derive [Compressor] (v : VecLevel) (name : String) (hash : HPrime.Hash) : Prog isa :=
  Impl.Frame.X86_64.goFramed (derive.body v name hash)

end VG.Impl.Argon2.X86_64.Fn
