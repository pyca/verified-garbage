module

public import VerifiedGarbage.Impl.Scrub.PPC64LE

/-!
# The cleanup written out in the function (PPC64LE)

`scrubAllInline rb n cl c` runs `c`, then clears what `scrubAllShared` does
(`Impl/Scrub/PPC64LE/ClearAll.lean`), in the function itself and without a
loop: the `n - 32` bytes of a frame of `n` bytes over the stack that `c`'s
frames used, and the registers `cl` names. It is for functions of a few hundred
nanoseconds or less, whose time the shared cleanup's call and loop show in.
-/

@[expose] public section

namespace VG.Impl.Scrub.PPC64LE

open VG.PPC64LE

/-- Every volatile register but CA and `vs0`–`vs13`: what vector code without
VSX instructions or carries may write. -/
def Clear.noVsx : Clear := ⟨true, true, scratchRegs, false, vregs, []⟩

/-- The cleanup of the `n` bytes of stack below the stack pointer, in a frame of
their size, and of the registers `cl` names. -/
def inlineTail (retBits n : Nat) (cl : Clear) : Prog isa :=
  .seq (.frame (.alloc n) (.block (zeroR .r0 :: .addSp .r12 32 :: zeroRegion (n - 32))) (.free n))
    (scrubTail retBits cl)

/-- `c`, then the cleanup of the `n` bytes of stack that its frames use at
most, and of the registers `cl` names. -/
def scrubAllInline (retBits n : Nat) (cl : Clear) (c : Prog isa) : Prog isa :=
  .seq c (inlineTail retBits n cl)

end VG.Impl.Scrub.PPC64LE
