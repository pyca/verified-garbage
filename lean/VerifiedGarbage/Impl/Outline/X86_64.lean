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

/-! ## Equality of instructions

`Shared.site` compares pieces of code instruction by instruction. The kernel evaluates the derived equality
slowly (a case for every pair of instructions, and a proof in each), so `Instr.same` compares the fields of
those that most pieces are of as numbers. -/

def sameInt : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

def Reg.same (a b : Reg) : Bool := Nat.beq a.ctorIdx b.ctorIdx

def MemOp.same (a b : MemOp) : Bool :=
  sameInt a.disp b.disp && (a.base.same b.base && (a.index == b.index && Nat.beq a.scale b.scale))

def Src.same : Src → Src → Bool
  | .reg a, .reg b => a.same b
  | .imm a, .imm b => Nat.beq a.toNat b.toNat
  | .mem a, .mem b => a.same b
  | _, _ => false

def Instr.same (i j : Instr) : Bool :=
  match i with
  | .mov d x => match j with
    | .mov d' x' => d.same d' && x.same x'
    | _ => false
  | .store m r => match j with
    | .store m' r' => r.same r' && m.same m'
    | _ => false
  | .alu op d x => match j with
    | .alu op' d' x' => Nat.beq op.ctorIdx op'.ctorIdx && (d.same d' && x.same x')
    | _ => false
  | i => i == j

/-- Whether `l` begins with `p`. -/
def startsWith : List Instr → List Instr → Bool
  | [], _ => true
  | _ :: _, [] => false
  | i :: p, j :: l => i.same j && startsWith p l

/-- A function that runs as a piece of code written out in many places. -/
structure Shared where
  name : String
  body : List Instr
  /-- The registers it may leave other values in than the piece of code does. -/
  dirty : List Reg
  /-- The constructors (bits, by their index) of the instructions that a piece of code it replaces may begin
  with: the only ones where `site` is asked, so that evaluating `Code.outline` passes the others quickly. -/
  heads : Nat
  /-- If the code begins with such a piece, how many instructions it is and
  those that set the function's arguments. -/
  site : List Instr → Option (Nat × List Instr)

/-- The bit of `i`'s constructor in `Shared.heads`. -/
def Instr.headBit (i : Instr) : Nat := 1 <<< i.ctorIdx

/-- Whether the constructor of index `k` is one of `m`. -/
def hasHead (m k : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m k) 2) 1

/-- The constructors that a piece of code one of `fs` replaces may begin with. -/
def headsOf : List Shared → Nat
  | [] => 0
  | f :: fs => f.heads ||| headsOf fs

/-- The first of `fs` that recognizes how `l` begins, `k` the index of its first instruction's constructor. -/
def findAt (k : Nat) (l : List Instr) : List Shared → Option (Shared × Nat × List Instr)
  | [] => none
  | f :: fs => bif hasHead f.heads k then
      match f.site l with
      | some (n, args) => some (f, n, args)
      | none => findAt k l fs
    else findAt k l fs

/-- The first of `fs` that recognizes how `i :: l` begins. -/
def findShared (fs : List Shared) (i : Instr) (l : List Instr) : Option (Shared × Nat × List Instr) :=
  bif hasHead (headsOf fs) i.ctorIdx then findAt i.ctorIdx (i :: l) fs else none

/-- `Code.outline` of the block `l`, `acc` (reversed) before it, in at most `n` steps. -/
def outlineBlock (fs : List Shared) : Nat → List Instr → List Instr → Prog isa
  | 0, acc, l => .block (acc.reverse ++ l)
  | _ + 1, acc, [] => .block acc.reverse
  | n + 1, acc, i :: l => match findShared fs i l with
    | none => outlineBlock fs n (i :: acc) l
    | some (f, k, args) => .seq (.block (acc.reverse ++ args)) <|
        .seq (.call f.name (.block f.body)) (outlineBlock fs n [] ((i :: l).drop k))

/-- No instruction of the block is one that a piece of code with the heads `m` may begin with. -/
def noHead (m : Nat) : List Instr → Bool
  | [] => true
  | i :: l => bif hasHead m i.ctorIdx then false else noHead m l

/-- `c` with the pieces of code that `fs` recognize as calls of them, and in
each function `n` that `c` calls those that `F n` do. A sequence that `H` is
true of (code run too often to pay for the calls) stays as it is. -/
def _root_.VG.Code.outline (F : String → List Shared) (H : Prog isa → Bool) : List Shared → Prog isa → Prog isa
  | fs, .block l => bif noHead (headsOf fs) l then .block l else outlineBlock fs l.length [] l
  | fs, .seq a b =>
    let fs := bif H (.seq a b) then [] else fs
    .seq (a.outline F H fs) (b.outline F H fs)
  | fs, .ite c t e => .ite c (t.outline F H fs) (e.outline F H fs)
  | fs, .loop b c => .loop (b.outline F H fs) c
  | _, .call n b => .call n (b.outline F H (F n))
  | _, .frame i b j => .frame i b j
  | _, .icall i n b nx => .icall i n b nx

end VG.X86_64
