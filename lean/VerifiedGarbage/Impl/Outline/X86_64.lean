module

public import VerifiedGarbage.Impl.Weierstrass.X86_64

/-!
# Repeated code as calls of shared functions, on x86-64

`Code.outline F H fs c` is `c` with each piece of its blocks that one of `fs`
recognizes (`Shared.site`) replaced by the function's arguments in registers and
a call of it, and so for the functions `c` calls, each `n` with those of `F n`:
as that depends on the name alone, a function that several codes call stays one.
The function runs as the piece does, but may leave other values in the registers its arguments are in
(`Shared.dirty`), so the two codes return in the same state only where nothing
reads those before they are written again: `Code.dead` checks that
(`Proof/Framework/X86_64/Outline.lean`).
-/

@[expose] public section

namespace VG.X86_64

/-- A function that runs as a piece of code written out in many places. -/
structure Shared where
  name : String
  body : List Instr
  /-- The registers it may leave other values in than the piece of code does. -/
  dirty : List Reg
  /-- If the code begins with such a piece, how many instructions it is and
  those that set the function's arguments. -/
  site : List Instr → Option (Nat × List Instr)

/-- The first of `fs` that recognizes how `l` begins. -/
def findShared : List Shared → List Instr → Option (Shared × Nat × List Instr)
  | [], _ => none
  | f :: fs, l => match f.site l with
    | some (k, args) => some (f, k, args)
    | none => findShared fs l

/-- `Code.outline` of the block `l`, `acc` (reversed) before it, in at most `n` steps. -/
def outlineBlock (fs : List Shared) : Nat → List Instr → List Instr → Prog isa
  | 0, acc, l => .block (acc.reverse ++ l)
  | _ + 1, acc, [] => .block acc.reverse
  | n + 1, acc, i :: l => match findShared fs (i :: l) with
    | none => outlineBlock fs n (i :: acc) l
    | some (f, k, args) => .seq (.block (acc.reverse ++ args)) <|
        .seq (.call f.name (.block f.body)) (outlineBlock fs n [] ((i :: l).drop k))

/-- `c` with the pieces of code that `fs` recognize as calls of them, and in
each function `n` that `c` calls those that `F n` do. A sequence that `H` is
true of (code run too often to pay for the calls) stays as it is. -/
def _root_.VG.Code.outline (F : String → List Shared) (H : Prog isa → Bool) : List Shared → Prog isa → Prog isa
  | fs, .block l => outlineBlock fs l.length [] l
  | fs, .seq a b =>
    let fs := bif H (.seq a b) then [] else fs
    .seq (a.outline F H fs) (b.outline F H fs)
  | fs, .ite c t e => .ite c (t.outline F H fs) (e.outline F H fs)
  | fs, .loop b c => .loop (b.outline F H fs) c
  | _, .call n b => .call n (b.outline F H (F n))
  | _, .frame i b j => .frame i b j
  | _, .icall i n b nx => .icall i n b nx

end VG.X86_64
