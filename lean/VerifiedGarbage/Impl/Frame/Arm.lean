module

public import VerifiedGarbage.Impl.StackScratch.Arm

/-!
# A function with a frame record (32-bit ARM)

`framed m c` runs `c`, whose stack arguments take `m` four-byte slots, in a
frame that holds the function's frame record: `push {r11, lr}`, `mov r11, sp`.
So while `c` runs, `r11` points to the caller's `r11`, right below the return
address (the layout that LLVM gives A32 code), and the frame pointer leads a
profiler to the function's caller. `c` keeps `lr`, as every function does, so
only `r11` is loaded back.

If the function has stack arguments, a second frame below the record holds a
copy of them, where `c` expects them: at `sp`.
-/

@[expose] public section

namespace VG.Impl.Frame.Arm

open VG.Arm
open VG.Impl.StackScratch.Arm (copyArg)

/-- The bytes of the frame of the copies of `m` argument slots: them, and
padding to a multiple of 8. -/
def argFrame (m : Nat) : Nat := (4 * m + 7) / 8 * 8

/-- `mov r12, sp`, then `ldr lr, [sp, #argFrame m + 8 + 4j]; str lr, [r12, #4j]`
for each of the `m` slots `j` (the arguments are above the frame of the copies
and the record), and `lr` loaded back from the record. -/
def copyArgs (m : Nat) : List Instr :=
  .addSp .r12 0 :: ((List.range m).flatMap (copyArg (argFrame m + 8)) ++ [.ldrSp .lr (argFrame m + 4)])

/-- `c` below copies of its `m` stack argument slots, if it has any. -/
def withArgs : Nat → Prog isa → Prog isa
  | 0, c => c
  | m + 1, c => .frame (.alloc (argFrame (m + 1))) (.seq (.block (copyArgs (m + 1))) c) (.free (argFrame (m + 1)))

/-- `c`, whose stack arguments take `m` slots, in a frame that holds its frame record. -/
def framed (m : Nat) (c : Prog isa) : Prog isa :=
  .frame (.push [.r11, .lr]) (.seq (.block [.addSp .r11 0]) (withArgs m c)) (.pop .r11 8)

end VG.Impl.Frame.Arm
