module

public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-!
# Saving `rbp` around a scratch frame with stack arguments (x86-64)

`withSaveArgScratch bytes m c` is `withStackArgScratch` for code `c` of a
function whose scratch buffer is passed on the stack after `m` other stack
arguments, inside a frame that saves `rbp` (`withSave [.rbp]`): one frame of
`bytes` bytes below the saved register holds what `c` expects at and above
its stack pointer (`setArgs`: a quadword standing for its return address, a
copy of the `m` stack arguments, read from `bytes + 8` bytes up, past the
frame and the saved `rbp`, and the buffer's address), and the buffer, the
rest of the frame. It does what `withSaveArgs` around `withStackArgScratch`
does with one frame and one copy of the arguments. With `bytes ≡ 8
(mod 16)`, `c` runs with the stack aligned as on entry.

The copies lie in the frame, below the caller's stack pointer, where the
cleanup that follows the function (`Impl.Scrub.X86_64.scrubAll`, after the
pop of `rbp`) wipes them with the rest of the stack it used.
-/

@[expose] public section

namespace VG.Impl.Save.X86_64

open VG.X86_64 VG.Impl.StackScratch.X86_64

/-- The frame of `withSaveArgScratch`, inside the frame that saves `rbp`. -/
def argScratchFrame (bytes m : Nat) (c : Prog isa) : Prog isa :=
  .frame (.subRsp bytes) (.seq (.block (setArgs (bytes + 8) m)) c) (.addRsp bytes)

/-- `c`, whose scratch buffer is passed on the stack after `m` other stack
arguments, with the buffer in a frame of `bytes` bytes below a frame that
saves `rbp`. -/
def withSaveArgScratch (bytes m : Nat) (c : Prog isa) : Prog isa :=
  withSave [.rbp] (argScratchFrame bytes m c)

end VG.Impl.Save.X86_64
