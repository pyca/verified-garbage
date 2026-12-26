module

public import VerifiedGarbage.TCB.RISCV64.Isa

/-!
# A function with a frame record (64-bit RISC-V)

`framed c` runs `c` in a frame that holds the function's frame record (psABI,
"Frame Pointer Convention": the frame pointer "must reside in x8 (s0)", and
"the lowest pointer value shall point to the previous frame, while the next
pointer value shall be the return address", with the frame pointer at the
stack pointer on entry): `addi sp, sp, -16`, `sd ra, 8(sp)`, `sd s0, 0(sp)`
(`pushRa s0`), `addi s0, sp, 16`, `c`, `ld s0, 0(sp)`, `ld ra, 8(sp)`,
`addi sp, sp, 16` (`popRa s0`). So while `c` runs, the frame pointer leads a
profiler to the function's caller.
-/

@[expose] public section

namespace VG.Impl.Frame.RISCV64

open VG.RISCV64

/-- `c`, in a frame of 16 bytes that holds its frame record. -/
def framed (c : Prog isa) : Prog isa :=
  .frame (.pushRa .s0) (.seq (.block [.addSp .s0 16]) c) (.popRa .s0)

end VG.Impl.Frame.RISCV64
