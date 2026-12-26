module

public import VerifiedGarbage.Impl.Blake2.RISCV64.Stream
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64

/-!
# BLAKE2b and BLAKE2s on RISC-V, as emitted

Each streaming function, then its cleanup (`Impl.Scrub.RISCV64.scrubAll rb W`):
the zeroing of the `W` bytes of stack its frames use (none for `init`, the
336-byte frame of `update` and `finalize`), and the clearing of the
caller-saved registers, `a0` included (none returns a value), so that it
returns without secret residue. The functions that call others (`update`
and `finalize`) run in a frame that holds their frame record
(`Impl.Frame.RISCV64.framed`), so that a profiler can follow them.
-/

@[expose] public section

namespace VG.Impl.Blake2.RISCV64.Fn

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)
open VG.Impl.Frame.RISCV64 (framed)

/-- `vg_blake2b_init`, as emitted. -/
def initB : Prog isa := scrubAll 0 0 (Stream.init Spec.Blake2.b)

/-- `vg_blake2b_update`, as emitted. -/
def updateB : Prog isa := framed (scrubAll 0 336 (Stream.update Spec.Blake2.b))

/-- `vg_blake2b_finalize`, as emitted. -/
def finalizeB : Prog isa := framed (scrubAll 0 336 (Stream.finalize Spec.Blake2.b))

/-- `vg_blake2s_init`, as emitted. -/
def initS : Prog isa := scrubAll 0 0 (Stream.init Spec.Blake2.s)

/-- `vg_blake2s_update`, as emitted. -/
def updateS : Prog isa := framed (scrubAll 0 336 (Stream.update Spec.Blake2.s))

/-- `vg_blake2s_finalize`, as emitted. -/
def finalizeS : Prog isa := framed (scrubAll 0 336 (Stream.finalize Spec.Blake2.s))

end VG.Impl.Blake2.RISCV64.Fn
