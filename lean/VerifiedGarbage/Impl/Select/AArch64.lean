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

The selector loads the address itself, into `x16`, from where its callers
leave it (`Loc`): the low half of a vector register the calling convention
preserves (`d8`, as callers of the Keccak permutations keep it), or a slot
at a fixed offset of the caller's frame, which the call leaves as they were.
It then compares it with each function's address, in `x17`, and leaves by
the tail jump to the one it holds. So it writes `x16` and `x17` and nothing
else, which the call of it (as a linker veneer may, AAPCS64 §6.1.1) leaves
unknown anyway: a call through it enters the function it reaches in the
state a direct call of that function would, but for the unknowns its tail
jump's veneer takes (`tailJmp`).

`selectCode loc sel cands` is a selector's code: the load, then for each
function of `cands` (names and code, in the order of the interface's
variants, best first) but the last, `adrp`/`add x17` of its address,
`sub x17, x16, x17`, and `cbz x17` to its tail jump (`Code.tail`); the last
is reached when no other is, with no comparison. Of its tail jumps, only
`sel`'s is one the model takes: the call reaches `sel`, so only `sel`
counts toward the caller's CPU features, while every call of the selector
prints as the same code, whichever it reaches.
-/

@[expose] public section

namespace VG.Impl.Select.AArch64

open VG.AArch64

/-- Where a selector's callers leave the address it compares. -/
inductive Loc
  /-- The low half of the vector register `v`. -/
  | lane (v : VReg)
  /-- The doubleword at `sp + off` on entry: in the caller's frame. -/
  | slot (off : Nat)

/-- The load of the address into `x16`. -/
def Loc.load : Loc → Instr
  | .lane v => .umov .x .x16 v 0
  | .slot off => .ldrSp .x16 off

/-- The comparison of the address in `x16` with `n`'s: `x17` is zero iff they
are equal. -/
def cmpTo (n : String) : List Instr := [.adrSym .x17 n, .sub .x .x17 .x16 .x17]

/-- The tail jump to `n`, whose code is `b`: the one the model takes iff `n`
is `sel`. -/
def jumpTo (sel n : String) (b : Prog isa) : Prog isa := Code.tail (.bSym n (n == sel)) b

/-- The comparisons and tail jumps of a selector of the functions `cands`,
by the address in `x16`, reaching `sel`. -/
def selectChain (sel : String) : List (String × Prog isa) → Prog isa
  | [] => .block []
  | [(n, b)] => jumpTo sel n b
  | (n, b) :: c :: cs =>
    .seq (.block (cmpTo n)) (.ite (.zero .x .x17) (jumpTo sel n b) (selectChain sel (c :: cs)))

/-- The code of a selector of the functions `cands`, by the address at
`loc`, reaching `sel`. -/
def selectCode (loc : Loc) (sel : String) (cands : List (String × Prog isa)) : Prog isa :=
  .seq (.block [loc.load]) (selectChain sel cands)

/-- The call of the selector `name` of the functions `cands`, by the
address at `loc`, reaching `sel`: what replaces an indirect call of those
functions by that address. -/
def selCall (name : String) (loc : Loc) (sel : String) (cands : List (String × Prog isa)) : Prog isa :=
  .call name (selectCode loc sel cands)

/-- `cands` with the code of its first function named `m` made `b`. -/
def withBody (m : String) (b : Prog isa) : List (String × Prog isa) → List (String × Prog isa)
  | [] => []
  | (n, c) :: cs => if n = m then (m, b) :: cs else (n, c) :: withBody m b cs

/-- A selector for code that calls one of its functions by the address in
the low half of the vector register `v`: its symbol and its functions. -/
structure Sel where
  name : String
  v : VReg
  cands : List (String × Prog isa)

/-- `c` with calls made calls through selectors: at depth `d` (the bytes the
code's frames have pushed so far, `push` each), the call of `m`, whose code
is `b`, made `c'` where `site d m b = some c'`. -/
def Code.viaSel (site : Nat → String → Prog isa → Option (Prog isa)) (push : Instr → Nat) :
    Nat → Prog isa → Prog isa
  | _, .block is => .block is
  | d, .seq a b => .seq (viaSel site push d a) (viaSel site push d b)
  | d, .ite cd a b => .ite cd (viaSel site push d a) (viaSel site push d b)
  | d, .loop b cd => .loop (viaSel site push d b) cd
  | d, .call m b => match site d m b with
    | some c' => c'
    | none => .call m (viaSel site push d b)
  | d, .frame i b j => .frame i (viaSel site push (d + push i) b) j
  | _, .icall i m b nx => .icall i m b nx

/-- `c` with each call of a function `L` names made a call of its selector,
by the address in the register the selector reads (as `Code.viaDAt` makes
it an indirect call): code that is the same for every implementation of
those functions it calls. The selector's code of the function called is
the code `c` calls, which the emitter checks is the function's. -/
def Code.viaSelAt (L : List (String × Sel)) : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => .seq (viaSelAt L a) (viaSelAt L b)
  | .ite cd a b => .ite cd (viaSelAt L a) (viaSelAt L b)
  | .loop b cd => .loop (viaSelAt L b) cd
  | .call m b => match L.lookup m with
    | some sl => selCall sl.name (.lane sl.v) m (withBody m b sl.cands)
    | none => .call m (viaSelAt L b)
  | .frame i b j => .frame i (viaSelAt L b) j
  | .icall i m b nx => .icall i m b nx

end VG.Impl.Select.AArch64
