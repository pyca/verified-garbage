module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Saving the caller's registers in a frame (x86-64)

`withSave rs c` runs the code `c` inside a frame whose push stores the
registers `rs` below the stack pointer (`save rs`, a `push r64` for each)
and whose pop loads them back (`restore rs`, a `pop r64` for each, the last
first). The frame's slots are not writable, so the code keeps them, and the
unwind information says where each register of `rs` is while the code runs
(`.cfi_offset`, `TCB/Unwind.lean`): a debugger or profiler walking the stack
from inside `c` finds the caller's values of `rs` and of the frame pointer
`rbp`, which libunwind needs to go on past the function.

`saved` is the callee-saved registers but `rsp`, in the order the frame
pushes them: a function that writes any of them lists those it writes.
-/

@[expose] public section

namespace VG.Impl.Save.X86_64

open VG.X86_64

/-- The callee-saved registers that a frame may save (System V AMD64 psABI
§3.2.1: `rbx`, `rbp`, `r12`–`r15`; `rsp` is the frame's own). -/
def saved : List Reg := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `c` inside a frame that saves `rs` (none: `c` itself). -/
def withSave (rs : List Reg) (c : Prog isa) : Prog isa :=
  match rs with
  | [] => c
  | rs => .frame (.save rs) c (.restore rs)

end VG.Impl.Save.X86_64
