module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Selectors (AArch64)

A *selector* (see "Tail jumps and selectors" in `TCB/Code.lean`) is an
internal function that compares the address it is given with the address of
each function it may reach, and jumps to the one it holds: so a call of one
of several functions by its address is a direct call of the selector, which
the processor makes, with a direct jump (`b`) on to that function, with no
indirect branch.

`selectCode r sel cands` is a selector's code: for each function of
`cands` (names and code, in the order of the interface's variants, best
first) but the last, `adrp`/`add x16` of its address, `sub x16, r, x16`, and
`cbz x16` to its tail jump (`Code.tail`); the last is reached when no other
is, with no comparison. Of its tail jumps, only `sel`'s is one the model
takes: the call reaches `sel` (whose address it passes in `r`), so only
`sel` counts toward the caller's CPU features, while every call of the
selector prints as the same code, whichever it reaches.

The address is in `r`, one of `x9`–`x15`: the model's call (as a linker
veneer may, AAPCS64 §6.1.1) leaves unknown values in `x16` and `x17`, so an
address there would not reach the selector. The selector writes `x16` and
nothing else; the tail jump's veneer may change `x16`, `x17` and the flags
(`tailJmp`), as the call's does.
-/

@[expose] public section

namespace VG.Impl.Select.AArch64

open VG.AArch64

/-- The comparison of the address in `r` with `n`'s: `x16` is zero iff they
are equal. -/
def cmpTo (r : Reg) (n : String) : List Instr := [.adrSym .x16 n, .sub .x .x16 r .x16]

/-- The tail jump to `n`, whose code is `b`: the one the model takes iff `n`
is `sel`. -/
def jumpTo (sel n : String) (b : Prog isa) : Prog isa := Code.tail (.bSym n (n == sel)) b

/-- The code of a selector of the functions `cands`, by the address in `r`,
reaching `sel`. -/
def selectCode (r : Reg) (sel : String) : List (String × Prog isa) → Prog isa
  | [] => .block []
  | [(n, b)] => jumpTo sel n b
  | (n, b) :: c :: cs =>
    .seq (.block (cmpTo r n)) (.ite (.zero .x .x16) (jumpTo sel n b) (selectCode r sel (c :: cs)))

/-- The call of the selector `name` of the functions `cands`, by the
address in `r`, reaching `sel`: what replaces an indirect call of those
functions by that address. -/
def selCall (name : String) (r : Reg) (sel : String) (cands : List (String × Prog isa)) : Prog isa :=
  .call name (selectCode r sel cands)

end VG.Impl.Select.AArch64
