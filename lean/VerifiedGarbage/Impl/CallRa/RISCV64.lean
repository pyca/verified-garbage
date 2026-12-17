module

public import VerifiedGarbage.TCB.RISCV64.Isa

/-!
# A call in a frame that keeps the return address (RISC-V)

`callRa name body` calls the function `name`, whose code is `body`, with the
arguments its caller was given, in a frame of 16 bytes that keeps its own
return address (`ra`, which the call replaces): `addi sp, sp, -16; sd ra,
8(sp); call name; ld ra, 8(sp); addi sp, sp, 16`.
-/

@[expose] public section

namespace VG.Impl.CallRa.RISCV64

open VG.RISCV64

/-- A call of `name`, whose code is `body`, in a frame that keeps `ra`. -/
def callRa (name : String) (body : Prog isa) : Prog isa := .frame (.push .ra) (.call name body) (.pop .ra)

end VG.Impl.CallRa.RISCV64
