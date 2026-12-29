module

public import VerifiedGarbage.Impl.Outline.X86_64.Dead
public import VerifiedGarbage.Impl.Weierstrass.X86_64

/-!
# Repeated code as calls of shared functions, on x86-64

`Code.outline F H fs c` is `c` with each piece of its blocks that one of `fs`
recognizes (`Shared.site`) replaced by the function's arguments in registers and
a call of it, and so for the functions `c` calls, each `n` with those of `F n`:
as that depends on the name alone, a function that several codes call stays one.
The function runs as the piece does, but may leave other values in the registers its arguments are in
(`Shared.dirty`), so the two codes return in the same state only where nothing reads those before they are
written again. `Code.outlineD` tracks which registers differ as it goes (`deadStep`), and has no code where one
is read, so `Code.outline` always runs as `c` does (`SameRuns.outline`, `Proof/Framework/X86_64/Outline.lean`):
it is `c` itself if there is none.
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

/-- The fields of an instruction of the kinds that most pieces are of. -/
structure Instr.Key where
  kind : Nat
  a : Reg
  b : Reg
  x : Src
  op : AluOp := .add
  c : Cond := .e

/-- The fields of `i`, none if it is of another kind. One match with nothing else in it: the kernel copies all the cases
of a match on an instruction, over a hundred, wherever one of them mentions a variable. -/
def Instr.key : Instr → Option Instr.Key
  | .mov d x => some { kind := 0, a := d, b := d, x }
  | .store m r => some { kind := 1, a := r, b := r, x := .mem m }
  | .alu op d x => some { kind := 2, a := d, b := d, x, op }
  | .mulx hi lo x => some { kind := 3, a := hi, b := lo, x }
  | .adcx d x => some { kind := 4, a := d, b := d, x }
  | .adox d x => some { kind := 5, a := d, b := d, x }
  | .mul r => some { kind := 6, a := r, b := r, x := .imm 0 }
  | .cmov c d x => some { kind := 7, a := d, b := d, x, c }
  | _ => none

def Instr.Key.same (p q : Instr.Key) : Bool :=
  Nat.beq p.kind q.kind && (p.a.same q.a && (p.b.same q.b && (p.x.same q.x && (Nat.beq p.op.ctorIdx q.op.ctorIdx &&
    Nat.beq p.c.ctorIdx q.c.ctorIdx))))

def Instr.same (i j : Instr) : Bool :=
  match i.key with
  | none => i == j
  | some p => match j.key with
    | none => false
    | some q => p.same q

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

/-- `Code.outlineD` of the block `l`, `acc` (reversed) before it, in at most `n` steps. -/
def outlineBlock (fs : List Shared) : Nat → List Instr → List Instr → List Reg → Option (Prog isa × List Reg)
  | 0, acc, l, D => (deadStepsF l D).map (.block (acc.reverse ++ l), ·)
  | _ + 1, acc, [], D => some (.block acc.reverse, D)
  | n + 1, acc, i :: l, D => match findShared fs i l with
    | none => (deadStepF i D).bind (outlineBlock fs n (i :: acc) l)
    | some (f, k, args) => (deadStepsF ((i :: l).take k) D).bind fun D =>
        (outlineBlock fs n [] ((i :: l).drop k) (addRegs D f.dirty)).map fun p =>
          (.seq (.block (acc.reverse ++ args)) (.seq (.call f.name (.block f.body)) p.1), p.2)

/-- `deadSteps`, which nothing differs before or after. -/
def deadPlain (l : List Instr) : List Reg → Option (List Reg)
  | [] => some []
  | q :: D => deadStepsF l (q :: D)

/-- No instruction of the block is one that a piece of code with the heads `m` may begin with. -/
def noHead (m : Nat) : List Instr → Bool
  | [] => true
  | i :: l => bif hasHead m i.ctorIdx then false else noHead m l

/-- A loop whose body `f` gives, if the registers that differ before each iteration settle in `n` steps. -/
def outlineLoop (c : Cond) (f : List Reg → Option (Prog isa × List Reg)) : Nat → List Reg → Option (Prog isa × List Reg)
  | 0, _ => none
  | n + 1, D => (f D).bind fun p => if p.2.all D.contains then some (.loop p.1 c, p.2) else outlineLoop c f n (addRegs D p.2)

/-- `c` with the pieces of code that `fs` recognize as calls of them, and in
each function `n` that `c` calls those that `F n` do, and the registers that
differ after it from after `c`, from states that differ in `D`; none if `c`
reads one that differs. A sequence that `H` is true of (code run too often to
pay for the calls) stays as it is. -/
def _root_.VG.Code.outlineD (F : String → List Shared) (H : Prog isa → Bool) :
    List Shared → Prog isa → List Reg → Option (Prog isa × List Reg)
  | fs, .block l, D => bif noHead (headsOf fs) l then (deadPlain l D).map (.block l, ·) else outlineBlock fs l.length [] l D
  | fs, .seq a b, D =>
    let fs := bif H (.seq a b) then [] else fs
    (a.outlineD F H fs D).bind fun p => (b.outlineD F H fs p.2).map fun q => (.seq p.1 q.1, q.2)
  | fs, .ite c t e, D =>
    (t.outlineD F H fs D).bind fun p => (e.outlineD F H fs D).map fun q => (.ite c p.1 q.1, addRegs p.2 q.2)
  | fs, .loop b c, D => outlineLoop c (b.outlineD F H fs) 8 D
  | _, .call n b, D => (b.outlineD F H (F n) D).map fun p => (.call n p.1, p.2)
  | _, .frame i b j, [] => some (.frame i b j, [])
  | _, .icall i n b nx, [] => some (.icall i n b nx, [])
  | _, .frame .., _ :: _ | _, .icall .., _ :: _ => none

/-- `Code.outlineD`'s code where no register differs after it, and otherwise `c`. Irreducible, as unification would
otherwise evaluate it. -/
@[irreducible] def _root_.VG.Code.outline (F : String → List Shared) (H : Prog isa → Bool) (fs : List Shared) (c : Prog isa) : Prog isa :=
  match c.outlineD F H fs [] with
  | some (c', []) => c'
  | _ => c

end VG.X86_64
