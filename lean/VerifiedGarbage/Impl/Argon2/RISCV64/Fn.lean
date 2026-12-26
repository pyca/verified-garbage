module

public import VerifiedGarbage.Impl.Argon2.RISCV64.Derive
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64.Args

/-!
# Argon2 on RISC-V: the function as emitted

`vg_argon2` in a frame that holds its frame record and copies of its
arguments on the stack (`framedArgs`), then its cleanup
(`Impl.Scrub.RISCV64.scrubAll`): the caller-saved registers cleared (it
returns nothing), and the 416 bytes of stack that frame, its own frames and
those of the functions it calls use zeroed. The cleanup follows the frame
because four of the arguments on the stack are 32-bit words, whose high
halves the copies would otherwise leave behind. The arguments themselves are
in the caller's frame, among the buffers, which the caller owns.
-/

@[expose] public section

namespace VG.Impl.Argon2.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed framedArgs)

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)

/-- `vg_argon2`, as emitted. -/
def derive : Prog isa := scrubAll 0 416 (framedArgs 10 Impl.Argon2.RISCV64.Derive.derive)

end VG.Impl.Argon2.RISCV64.Fn
