module

public import VerifiedGarbage.TCB.AArch64.Isa

/-! # AArch64: zeroing memory 32 bytes a store

Shared by the hash-based schemes' code, which zeroes pairs of Keccak states and buffers. -/

@[expose] public section

namespace VG.Impl.Sha3.AArch64

open VG.AArch64

/-- `v`, which the caller has zeroed, to the `n` 16-byte words at `b + d`, two a store. The offsets of `stp`
reach 1008, so `d + 16 n ≤ 1024`. -/
def zeroQ (v : VReg) (b : Reg) (d n : Nat) : List Instr :=
  (List.range (n / 2)).map (fun i => .stpq v v b (d + 32 * i)) ++
    if n % 2 = 1 then [.strq v b (d + 16 * (n - 1))] else []

end VG.Impl.Sha3.AArch64
