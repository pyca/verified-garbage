module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# A function with a frame record (x86-64)

`framed c` runs `c` in a frame that holds the function's frame record (psABI
§3.2.2, Figure 3.3, "Stack Frame with Base Pointer"): `push rbp`,
`mov rbp, rsp`, then `push rbx` and `c`, `pop rbx`, `pop rbp`. So while `c`
runs, `rbp` points to the caller's `rbp`, right below the return address,
and the frame pointer leads a profiler to the function's caller. The push and
pop of `rbx` keep `rsp` where `c` expects it modulo 16 (8 below a multiple of
16, as on entry), and, unlike `sub rsp, 8`, leave the flags alone, which a
function's cleanup leaves defined (`NoResidue`).
-/

@[expose] public section

namespace VG.Impl.Frame.X86_64

open VG.X86_64

/-- `c`, in a frame of 16 bytes that holds its frame record. -/
def framed (c : Prog isa) : Prog isa :=
  .frame (.push [.rbp]) (.seq (.block [.mov .rbp (.reg .rsp)]) (.frame (.push [.rbx]) c (.pop .rbx 1)))
    (.pop .rbp 1)

end VG.Impl.Frame.X86_64
