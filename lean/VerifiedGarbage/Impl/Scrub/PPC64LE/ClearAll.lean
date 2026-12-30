module

public import VerifiedGarbage.Impl.Scrub.PPC64LE

/-!
# The cleanup as one shared function (PPC64LE)

`scrubAll`'s cleanup is up to 450 bytes of code in every function it follows,
and depends only on the registers the function writes and on how much stack it
uses. `scrubAllShared` calls it instead (`clearAll`): the stack and every
volatile register but `r3` and `r4` are cleared by a function that the emitter
emits once for all that clean the same `n` bytes of stack. The bits of `r3`
above the result are left to the caller, and `r4`, which holds the caller's
return address during the call.

The function may be called to clean more stack than its caller uses, and
registers its caller never wrote.
-/

@[expose] public section

namespace VG.Impl.Scrub.PPC64LE

open VG.PPC64LE

/-- The name of the function that clears `n` bytes of stack and the volatile
registers. -/
def clearAllName (n : Nat) : String := "vg_clear_all_" ++ toString n

/-- What `clearAll` clears: every volatile register but `r3` and `r4`. -/
def clearAllRegs : Clear := ⟨true, false, [.r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, vregs, fregs⟩

/-- A call of the function that clears `n` bytes of stack below the stack
pointer and the registers `clearAllRegs`. -/
def clearAll (n : Nat) : Prog isa :=
  .call (clearAllName n) (scrubTail 64 (chunks n) clearAllRegs)

/-- The cleanup of `n` bytes of stack and of every volatile register, by a call
of `clearAll`. -/
def clearTail (retBits n : Nat) : Prog isa :=
  .seq (.block [.mflr .r4]) (.seq (clearAll n) (.block (.mtlr .r4 :: zeroR .r4 :: retFix retBits)))

/-- `scrubAll`, but for a call of its cleanup, of `n` bytes of stack. -/
def scrubAllShared (retBits n : Nat) (c : Prog isa) : Prog isa :=
  .seq c (clearTail retBits n)

end VG.Impl.Scrub.PPC64LE
