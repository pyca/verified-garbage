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
  /-- Instructions of the constructors that a piece of code it replaces is of: `site` is only asked where the
  code has the same (`sites`), so that evaluating `Code.outline` passes the rest quickly. -/
  like : List Instr
  /-- If the code begins with such a piece, how many instructions it is and
  those that set the function's arguments. -/
  site : List Instr → Option (Nat × List Instr)

/-! `Code.outline` asks where in a block a piece may begin of all its instructions at once: the kernel evaluates a few
operations on large numbers much faster than a comparison at every instruction. -/

/-- The indexes of the instructions' constructors, and one, as the digits to the base 65536 of a number, the first the
lowest. -/
def kinds : List Instr → Nat
  | [] => 0
  | i :: l => Nat.add (Nat.succ i.ctorIdx) (Nat.mul 65536 (kinds l))

/-- The digit `k` is 0 where the digits of `ks` from `k` on are the `kinds` of the instructions, `one` a number whose
digits are 1. -/
def differ (one : Nat) : Nat → List Instr → Nat
  | _, [] => 0
  | ks, i :: l => Nat.lor (Nat.xor ks (Nat.mul (Nat.succ i.ctorIdx) one)) (differ one (Nat.div ks 65536) l)

/-- The digits, 0 or 32768, of the instructions of a block of the `kinds` `ks` from which on it has the constructors of
the first eight of one of `fs`. -/
def sites (one ks : Nat) : List Shared → Nat
  | [] => 0
  | f :: fs => Nat.lor (Nat.xor (Nat.mul 32768 one)
      (Nat.land (Nat.mul 32768 one) (Nat.add (differ one ks (f.like.take 8)) (Nat.mul 32767 one)))) (sites one ks fs)

/-- The first of `fs` that recognizes how `l` begins, where `ks`, its `kinds`, begins as those of `f.like`. -/
def findShared (ks : Nat) (l : List Instr) : List Shared → Option (Shared × Nat × List Instr)
  | [] => none
  | f :: fs => bif Nat.beq (Nat.mod ks (Nat.pow 65536 f.like.length)) (kinds f.like) then
      match f.site l with
      | some (n, args) => some (f, n, args)
      | none => findShared ks l fs
    else findShared ks l fs

/-- How many of the lowest digits of `m` are 0, for `ws` the powers of 2, by halves. (The kernel evaluates `Nat.log2` bit
by bit.) -/
def zeros : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, m => bif Nat.beq (Nat.mod m (Nat.pow 65536 w)) 0 then Nat.add w (zeros ws (Nat.div m (Nat.pow 65536 w)))
    else zeros ws m

/-- `deadSteps`, which nothing differs before or after. -/
def deadPlain (l : List Instr) : List Reg → Option (List Reg)
  | [] => some []
  | q :: D => deadStepsF l (q :: D)

/-- `Code.outlineD` of the block `l`, of the `kinds` `ks`, `acc` before it, that asks `fs` where `m` has a digit that is not 0
(`sites`), the first of these, one for each element of a list. -/
def outlineBlock (fs : List Shared) : List Instr → Nat → Nat → List Instr → List Instr → List Reg →
    Option (Prog isa × List Reg)
  | [], _, _, acc, l, D => (deadPlain l D).map (.block (acc ++ l), ·)
  | _ :: n, m, ks, acc, l, D => bif Nat.beq m 0 then (deadPlain l D).map (.block (acc ++ l), ·) else
    let p := zeros [1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] m
    match findShared (Nat.div ks (Nat.pow 65536 p)) (l.drop p) fs with
    | none => (deadPlain (l.take (p + 1)) D).bind
        (outlineBlock fs n (Nat.div m (Nat.pow 65536 (p + 1))) (Nat.div ks (Nat.pow 65536 (p + 1))) (acc ++ l.take (p + 1)) (l.drop (p + 1)))
    | some (f, k, args) => (deadPlain (l.take p) D).bind fun D => (deadPlain ((l.drop p).take k) D).bind fun D =>
        (outlineBlock fs n (Nat.div m (Nat.pow 65536 (p + k))) (Nat.div ks (Nat.pow 65536 (p + k))) []
          ((l.drop p).drop k) (addRegs D f.dirty)).map fun q =>
          (.seq (.block (acc ++ (l.take p ++ args))) (.seq (.call f.name (.block f.body)) q.1), q.2)

/-- `Code.outlineD` of the block `l`. -/
def outlineBlocks (fs : List Shared) (l : List Instr) (D : List Reg) : Option (Prog isa × List Reg) :=
  match fs with
  | [] => (deadPlain l D).map (.block l, ·)
  | f :: fs =>
    let ks := kinds l
    outlineBlock (f :: fs) l (sites (Nat.div (Nat.pow 65536 l.length) 65535) ks (f :: fs)) ks [] l D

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
  | fs, .block l, D => outlineBlocks fs l D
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
