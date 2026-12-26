module

public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# A function with a frame record (64-bit little-endian PowerPC)

`framed c` runs `c` in a frame that holds the function's frame record as
the ELFv2 ABI lays it out (§2.2.3.1, "General Stack Frame Requirements"):
`mflr r0`, `std r0, 16(r1)`, `stdu r1, -32(r1)` (`pushLr`), `c`,
`addi r1, r1, 32` (`popLr`). The return address is in the LR save
doubleword of the caller's frame, and the frame's back chain at its stack
pointer leads to the caller's frame, so while `c` runs, a profiler that
follows the back chains (Linux's `perf_callchain_user_64`) finds the
function's caller. `c` keeps the link register itself, as every function
does.
-/

@[expose] public section

namespace VG.Impl.Frame.PPC64LE

open VG.PPC64LE

/-- `c`, in a frame of 32 bytes, its header alone, whose function saved its
return address in its caller's frame. -/
def framed (c : Prog isa) : Prog isa :=
  .frame .pushLr c .popLr

end VG.Impl.Frame.PPC64LE
