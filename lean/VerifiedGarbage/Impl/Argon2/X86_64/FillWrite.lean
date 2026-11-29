module

public import VerifiedGarbage.Impl.Argon2.X86_64.Compress

/-! Write the compression result into the current matrix block. `rsi` points
to the temporary result and `rdi` to the matrix destination; `r9` is the public
pass number. Pass zero copies the result, and later passes XOR the old cell.
Both paths visit every 16 bytes in ascending order.
-/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.FillWrite

open VG.X86_64
open VG.Impl.Argon2.X86_64 (at_)

/-- The register the `k`th 16 bytes of an iteration are loaded into. -/
def data : Nat → XReg
  | 0 => .xmm0
  | 1 => .xmm1
  | 2 => .xmm2
  | _ => .xmm3

/-- The register their old contents are loaded into. -/
def old : Nat → XReg
  | 0 => .xmm4
  | 1 => .xmm5
  | 2 => .xmm6
  | _ => .xmm7

/-- The `k`th 16 bytes of an iteration of the block at `r`. -/
def at16 (r : Reg) (k : Nat) : MemOp := { base := r, index := some .rax, disp := 16 * k }

/-- Sixteen bytes of the block. -/
def chunk (xorOld : Bool) (k : Nat) : List Instr :=
  ([.movdquLoad (data k) (at16 .rsi k)] : List Instr) ++
    (if xorOld then
      [.movdquLoad (old k) (at16 .rdi k), .xop (.bin .pxor (data k) (old k))] else []) ++
    ([.movdquStore (at16 .rdi k) (data k)] : List Instr)

/-- `chunk` at each of a block's 64 places, with the offset of each four in
`rax`. -/
def over (chunk : Nat → List Instr) : Prog isa :=
  .seq (.block [.alu32 .xor .rax (.reg .rax)]) <|
  .loop (.block ((List.range 4).flatMap chunk ++
    [.alu .add .rax (.imm 64), .alu .cmp .rax (.imm 1024)])) .ne

def code : Prog isa := .seq (.block [.alu .cmp .r9 (.imm 0)])
  (.ite .e (over (chunk false)) (over (chunk true)))

end VG.Impl.Argon2.X86_64.FillWrite
