module

public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-!
# Saving `rbp` in a function with stack arguments (x86-64)

`withSaveArgs b m c` is `withSave [.rbp]` for code `c` of a function with
`m` arguments on the stack, which `c` reads above its stack pointer as on
entry: the push moves them 8 bytes up, so a frame of `b` bytes below the
saved register holds a copy of them where `c` expects them (`copyArg`, from
`b + 8` bytes up, past the frame and the saved `rbp`), with the frame's
first quadword standing for `c`'s return address. The copies are zeroed
after `c` (`wipeAt`, through `r11`), as they may be secret and lie below the
caller's stack pointer. The frame's pop leaves the flags undefined in the
model, so `xor r11d, r11d` after it defines them (and leaves `r11` zero, as
the wipe did). With `b ≡ 8 (mod 16)`, `c` runs with the stack aligned as on
entry.
-/

@[expose] public section

namespace VG.Impl.Save.X86_64

open VG.X86_64 VG.Impl.StackScratch.X86_64

/-- `c`, of a function with `m` arguments on the stack, in a frame that
saves `rbp`, with a copy of the stack arguments in a frame of `b` bytes
below it, zeroed after `c`, then the flags defined. -/
def withSaveArgs (b m : Nat) (c : Prog isa) : Prog isa :=
  withSave [.rbp] (.seq (.frame (.subRsp b)
    (.seq (.block ((List.range m).flatMap (copyArg (b + 8)) ++ [.alu32 .xor .rax (.reg .rax)]))
          (.seq c (.block (wipeAt 8 m))))
    (.addRsp b)) (.block [.alu32 .xor .r11 (.reg .r11)]))

end VG.Impl.Save.X86_64
