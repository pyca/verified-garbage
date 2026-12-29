module

public import VerifiedGarbage.Impl.StackScratch.X86

/-!
# A function with a frame record (x86, 32-bit)

`framed m c` runs `c`, whose arguments take `m` four-byte slots on the stack,
in a frame that holds the function's frame record (System V i386 psABI §2.2.2,
"The Stack Frame"): `push ebp`, `mov ebp, esp`. So while `c` runs, `ebp` points
to the caller's `ebp`, right below the return address, and the frame pointer
leads a profiler to the function's caller.

Every argument is on the stack, so below the record a second frame holds what
`c` expects at and above `esp` on entry: a word where its return address would
be, and a copy of the arguments. It is padded so that `esp` is where `c`
expects it modulo 16 (4 below a multiple of 16, as on entry).

`framedWiped m c` also overwrites the copies after `c`, for a `c` that may
write its arguments, which could leave a secret there. It stores `ecx`, which
`c` leaves without anything secret in it, as `X86.NoResidue` asks: so this
changes no register or flag.
-/

@[expose] public section

namespace VG.Impl.Frame.X86

open VG.X86
open VG.Impl.StackScratch.X86 (copyArg)

/-- The bytes of the frame of the copies of `m` argument slots: them, the word
for the return address, and padding up to 12 above a multiple of 16, as the
record and the caller's return address take 8 bytes more. -/
def argFrame (m : Nat) : Nat := (4 * m + 8 + 15) / 16 * 16 - 4

/-- `mov eax, [esp + argFrame m + 8 + 4j]; mov [esp + 4 + 4j], eax` for each of
the `m` slots `j`: the arguments are above the frame of the copies, the record
and the return address. -/
def copyArgs (m : Nat) : List Instr := (List.range m).flatMap (copyArg (argFrame m + 4))

/-- `c` below a frame record and copies of its `m` argument slots, then
`after`. -/
def framedThen (m : Nat) (after : List Instr) (c : Prog isa) : Prog isa :=
  .frame (.push [.ebp])
    (.seq (.block [.mov .ebp (.reg .esp)])
      (.frame (.alloc (argFrame m)) (.seq (.block (copyArgs m)) (.seq c (.block after))) (.free (argFrame m))))
    (.pop .ebp 1)

/-- `c`, whose arguments take `m` slots, in a frame that holds its frame record. -/
def framed (m : Nat) (c : Prog isa) : Prog isa := framedThen m [] c

/-- `mov [esp + 4 + 4j], ecx` for each of the `m` slots `j`. -/
def overwriteArgs (m : Nat) : List Instr := (List.range m).map fun j => .store ⟨.esp, 4 + 4 * j⟩ .ecx

/-- `framed m c`, overwriting the copies of the arguments after `c`. -/
def framedWiped (m : Nat) (c : Prog isa) : Prog isa := framedThen m (overwriteArgs m) c

end VG.Impl.Frame.X86
