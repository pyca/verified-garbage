module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-!
# The cleanup as one shared function (x86-64)

`scrubAll`'s cleanup is 100 to 250 bytes of code in every function it
follows, and depends only on the level of the vector registers and on how much
stack the function uses. `scrubAllShared` calls it instead (`clearAll`): the
vector registers, the stack and the caller-saved registers are cleared by a
function that the emitter emits once for all that clean the same `n` bytes of
stack, and only the bits of `rax` above the result are left to the caller. The
function wipes the `n - 8` bytes below its return address, which takes the
other 8.
-/

@[expose] public section

namespace VG.Impl.Scrub.X86_64

open VG.X86_64

/-- The name of the function that clears `n` bytes of stack and every register
at the level `v`. -/
def clearAllName (v : VecLevel) (n : Nat) : String :=
  (match v with
    | .sse => "vg_clear_all_sse_"
    | .avx => "vg_clear_all_avx_"
    | .evex => "vg_clear_all_evex_") ++ toString n

/-- The chunks of stack that `clearAll` wipes, whose 16-byte granules are
aligned, since its return address takes the 8 bytes above them. -/
def clearAllCs (n : Nat) : List Nat := chunks (n - 8)

/-- A call of the function that clears every vector register at the level `v`,
`n` bytes of stack below the stack pointer of its caller and every caller-saved
register but `rax`. -/
def clearAll (v : VecLevel) (n : Nat) : Prog isa :=
  let ks := wipeKs (clearAllCs n)
  .call (clearAllName v n) (scrubTail v 64 xregs (psOf ks) (gsAll ks) ks (clearAllCs n) .avx)

/-- `scrubAll`, but for a call of its cleanup. -/
def scrubAllShared (v : VecLevel) (rb n : Nat) (c : Prog isa) : Prog isa :=
  kSeq (.seq c (.seq (clearAll v n) (.block (retFix rb)))) (kRegsOf c)

end VG.Impl.Scrub.X86_64
