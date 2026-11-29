module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.TCB.Code

/-! # Moving repeated code into functions, on x86-64

`Code.outline F c` is `c` with the code of the functions `F` (`OutFn`),
wherever it is in a block, as a call of the function: the `len` instructions
from where `at` holds, which nothing else of the code starts with. What the
code computes depends on neither (`Exec.outline`,
`Proof/Framework/X86_64/Outline.lean`), and the emitter checks that every call
of a name runs the same code. -/

@[expose] public section

namespace VG.X86_64

/-- A function that repeated code is moved to: its name, whether its code
starts here, and how many instructions it has after its first. -/
structure OutFn where
  name : String
  starts : Instr → List Instr → Bool
  len : Nat

/-- The instructions `l` of a block, after those of `acc` (in reverse), the
code of the functions `F` as calls of them. The first argument bounds the
recursion: the length of `l`, or more. -/
def outlineBlock (F : List OutFn) : Nat → List Instr → List Instr → Prog isa
  | 0, acc, l => .block (acc.reverse ++ l)
  | _ + 1, acc, [] => .block acc.reverse
  | k + 1, acc, i :: l =>
    match F.find? (fun f => f.starts i l) with
    | none => outlineBlock F k (i :: acc) l
    | some f => .seq (.block acc.reverse) <| .seq (.call f.name (.block (i :: l.take f.len)))
        (outlineBlock F k [] (l.drop f.len))

/-- `c`, the code of the functions `F` in its blocks as calls of them. -/
def _root_.VG.Code.outline (F : List OutFn) : Prog isa → Prog isa
  | .block l => outlineBlock F l.length [] l
  | .seq a b => .seq (a.outline F) (b.outline F)
  | .ite c t e => .ite c (t.outline F) (e.outline F)
  | .loop b c => .loop (b.outline F) c
  | .call n b => .call n (b.outline F)
  | .frame i b j => .frame i (b.outline F) j
  | .icall i n b nx => .icall i n b nx

/-- `Code.outline` but in loops, whose code stays inline. -/
def _root_.VG.Code.outlineOut (F : List OutFn) : Prog isa → Prog isa
  | .block l => outlineBlock F l.length [] l
  | .seq a b => .seq (a.outlineOut F) (b.outlineOut F)
  | .ite c t e => .ite c (t.outlineOut F) (e.outlineOut F)
  | .loop b c => .loop b c
  | .call n b => .call n (b.outlineOut F)
  | .frame i b j => .frame i (b.outlineOut F) j
  | .icall i n b nx => .icall i n b nx

/-- `Code.outline` but in the functions `keep`, whose code stays as it is. -/
def _root_.VG.Code.outlineBut (keep : List String) (F : List OutFn) : Prog isa → Prog isa
  | .block l => outlineBlock F l.length [] l
  | .seq a b => .seq (a.outlineBut keep F) (b.outlineBut keep F)
  | .ite c t e => .ite c (t.outlineBut keep F) (e.outlineBut keep F)
  | .loop b c => .loop (b.outlineBut keep F) c
  | .call n b => .call n (if keep.contains n then b else b.outlineBut keep F)
  | .frame i b j => .frame i (b.outlineBut keep F) j
  | .icall i n b nx => .icall i n b nx

/-- `c` with every call replaced by the code it calls. -/
def _root_.VG.Code.flatCalls : Prog isa → Prog isa
  | .block l => .block l
  | .seq a b => .seq a.flatCalls b.flatCalls
  | .ite c t e => .ite c t.flatCalls e.flatCalls
  | .loop b c => .loop b.flatCalls c
  | .call _ b => b.flatCalls
  | .frame i b j => .frame i b.flatCalls j
  | .icall i n b nx => .icall i n b nx

end VG.X86_64
