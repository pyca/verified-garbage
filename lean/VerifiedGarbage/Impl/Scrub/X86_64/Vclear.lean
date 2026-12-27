module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-!
# The cleanup with its vector registers cleared by a shared function (x86-64)

`scrubAll`'s cleanup clears the vector registers in the code of every
function it follows: at the level `evex` that is 16 `vpxor`s and 16 `vpxorq`s,
160 of the about 250 bytes of the cleanup. `scrubAllCall` calls one function
that clears them instead (`vclear`, 5 bytes), whose code the emitter emits
once for every function that calls it. Its return address, which the call
leaves below the stack pointer, is among the bytes the wipe then zeroes.
-/

@[expose] public section

namespace VG.Impl.Scrub.X86_64

open VG.X86_64

/-- The name of the function that clears every vector register at the level `v`. -/
def vclearName : VecLevel → String
  | .sse => "vg_clear_vector_sse"
  | .avx => "vg_clear_vector_avx"
  | .evex => "vg_clear_vector_evex"

/-- A call of the function that clears every vector register at the level `v`
(at the level `evex` `zmm16`–`zmm31` too), as `scrubTail` clears them. -/
def vclear (v : VecLevel) : Prog isa :=
  .call (vclearName v) (.block (xregs.map (zeroX v) ++ clearHigh v))

/-- `scrubTail` of every vector register, which it clears by `vclear`. -/
def scrubTailCall (v : VecLevel) (retBits : Nat) (ps gs : List Reg) (ks cs : List Nat)
    (f : VecLevel := v) (lp : Bool := gs.contains .rcx) (lm : Nat := loopMin) : Prog isa :=
  .seq (.seq (vclear v) (.block (ps.map zeroR)))
    (.seq (mxFix f) (.seq (wipe lm lp v.wide ks cs) (.block (retFix retBits ++ gs.map zeroR))))

/-- `c`, then `scrubTailCall`. -/
def scrubWithCall (v : VecLevel) (retBits : Nat) (ps gs : List Reg) (ks cs : List Nat) (c : Prog isa)
    (f : VecLevel := v) (lm : Nat := loopMin) : Prog isa :=
  .seq c (scrubTailCall v retBits ps gs ks cs f (lm := lm))

/-- `scrubKs`, with the vector registers cleared by `vclear`. -/
def scrubKsCall (v : VecLevel) (rb n : Nat) (ks : List Nat) (c : Prog isa) (lm : Nat := loopMin) : Prog isa :=
  kSeq (scrubWithCall v rb (psOf ks) (gsAll ks) ks (chunksA n) c .avx lm) (kRegsOf c)

/-- `scrubAll`, with the vector registers cleared by `vclear`. -/
def scrubAllCall (v : VecLevel) (rb n : Nat) (c : Prog isa) (lm : Nat := loopMin) : Prog isa :=
  scrubKsCall v rb n (wipeKs (chunksA n)) c lm

end VG.Impl.Scrub.X86_64
