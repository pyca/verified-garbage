module

public import VerifiedGarbage.Impl.Argon2.AArch64.Instructions
public import VerifiedGarbage.Impl.Sha3.AArch64.ZeroPairs

/-! Clear one 1024-byte address-generation block. The destination in `x0`
is public; neither the old contents nor any input value affects the trace.
-/

@[expose] public section

namespace VG.Impl.Argon2.AArch64.ClearBlock

open VG.AArch64
open VG.Impl.Argon2.AArch64.Instructions

def word (i : Nat) : List Instr := [store .x0 (8 * i) .x8].flatten

def words (n : Nat) : List Instr := (List.range n).flatMap word

/-- The block zeroed 32 bytes a store, through `v0`. -/
def code : Prog isa := .block (.vop (.movi0 .v0) :: VG.Impl.Sha3.AArch64.zeroQ .v0 .x0 0 64)

end VG.Impl.Argon2.AArch64.ClearBlock
