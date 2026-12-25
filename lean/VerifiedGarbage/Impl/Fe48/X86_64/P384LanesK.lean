module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Lanes

/-!
# Linear combinations of lanes, with masked additions

As `Lanes.genLin`, but each term is added to (or taken from) only the output lanes that have it, by a masked `vpaddq`
or `vpsubq` (`kAddSub`, `kAddSubBcst`): a term of lane `s` of an input in a slot is the quadword at that lane's
address, broadcast to every lane (`{1to4}`), so it needs neither a permutation nor a mask from the table of
constants. The masks are in `k2`–`k7`, set at the block's start from `eax`: `k2`–`k5` the single lanes, `k6` and
`k7` the block's two commonest masks of several lanes; any other mask is taken lane by lane.

Nothing here is trusted or proved: what a block computes is checked.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.LanesK

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.Lanes

/-- A term group: input `v`'s lane `s`, multiple `c`, sign; `m` the output lanes that have it. -/
structure KG where
  v : Nat
  s : Nat
  c : Nat
  neg : Bool
  m : Nat
  deriving Inhabited, BEq

def addK (gs : List KG) (k : Nat) (t : LT) : List KG :=
  match gs.findIdx? (fun g => g.v == t.v && g.s == t.k && g.c == t.c && g.neg == t.neg) with
  | some i => gs.modify i fun g => { g with m := g.m ||| 2 ^ k }
  | none => gs ++ [⟨t.v, t.k, t.c, t.neg, 2 ^ k⟩]

def kgroups (ls : List (List LT)) : List KG :=
  (List.range 4).foldl (fun gs k => (ls.getD k []).foldl (fun gs t => addK gs k t) gs) []

/-- The input whose every lane is the output's same lane, plainly, if any. -/
def identIn (ls : List (List LT)) : Option Nat :=
  (List.range 8).find? fun v => (List.range 4).all fun k => (ls.getD k []).contains ⟨v, k, 1, false⟩

def dropIdent (ls : List (List LT)) (v : Nat) : List (List LT) :=
  (List.range 4).map fun k => (ls.getD k []).erase ⟨v, k, 1, false⟩

/-- The opmask register of mask `m`, given the block's two of several lanes. -/
def kOf (m6 m7 : Nat) (m : Nat) : Option KReg :=
  if m == 1 then some .k2 else if m == 2 then some .k3 else if m == 4 then some .k4 else if m == 8 then some .k5
  else if m == m6 then some .k6 else if m == m7 then some .k7 else none

/-- The opmask registers that cover `m`. -/
def ksOf (m6 m7 m : Nat) : List KReg :=
  match kOf m6 m7 m with
  | some k => [k]
  | none => (List.range 4).filterMap fun k => if m.testBit k then kOf m6 m7 (2 ^ k) else none

def kadd (neg : Bool) (d : Nat) (k : KReg) (t : Nat) : Instr := .kAddSub neg (vreg d) k (vreg d) (vreg t)

/-- The cost and code of a group (`Lanes.Grp`: one input, multiple and sign, a source lane for each output lane
that has the term) into `d`, with input `v`'s limb in register `src v` or at address `slot v`: by permuting its
register and one masked addition, or (for an input in a slot, multiple 1) one masked broadcast addition for each of
its source lanes. -/
def grpK (bs : Reg) (m6 m7 : Nat) (isSlot : Nat → Bool) (src : Nat → Option Nat) (slot : Nat → Nat) (d : Nat) (g : Grp) : List Instr :=
  let addM (m t : Nat) : List Instr :=
    if m == 15 then [if g.neg then sub d d t else add d d t] else (ksOf m6 m7 m).map fun k => kadd g.neg d k t
  let perm : Option (List Instr) := (src g.v).map fun r =>
    let (c1, t) := if g.ident && g.c == 1 then ([], r)
      else if g.ident then ([mov 30 r], 30) else ([Instr.eop (.vpermq (vreg 30) (vreg r) (BitVec.ofNat 8 g.imm))], 30)
    c1 ++ scale 30 31 g.c ++ addM g.mask t
  let lanes : List Nat := ((List.range 4).filterMap fun k => g.src.getD k none).eraseDups
  let bc : Option (List Instr) := if g.c == 1 && isSlot g.v then some (lanes.flatMap fun sl =>
      let m := (List.range 4).foldl (fun m k => if g.src.getD k none == some sl then m + 2 ^ k else m) 0
      let a := at_ bs (slot g.v + 8 * sl)
      (ksOf m6 m7 m).map fun k => .kAddSubBcst g.neg (vreg d) k (vreg d) a)
    else none
  match perm, bc with
  | some p, some b => if b.length < p.length then b else p
  | some p, none => p
  | none, some b => b
  | none, none => []

/-- An output's code into `d`. -/
def outK (bs : Reg) (m6 m7 : Nat) (isSlot : Nat → Bool) (src : Nat → Option Nat) (slot : Nat → Nat) (d : Nat) (o : OutV) : List Instr :=
  match groups o.ls with
  | [] => [.eop (.bin .vpxorq (vreg d) (vreg d) (vreg d))]
  | g :: rest =>
    let first : Option (List Instr) :=
      if !g.neg && g.mask == 15 && g.c == 1 then
        match src g.v with
        | some r => some (if g.ident then (if r == d then [] else [mov d r]) else [.eop (.vpermq (vreg d) (vreg r) (BitVec.ofNat 8 g.imm))])
        | none => none
      else none
    match first with
    | some c => c ++ rest.flatMap (grpK bs m6 m7 isSlot src slot d)
    | none => [.eop (.bin .vpxorq (vreg d) (vreg d) (vreg d))] ++ (g :: rest).flatMap (grpK bs m6 m7 isSlot src slot d)

/-- Whether a group of an input in a slot is taken by permuting it (as `grpK` chooses). -/
def wantsReg (g : Grp) : Bool :=
  let lanes : List Nat := ((List.range 4).filterMap fun k => g.src.getD k none).eraseDups
  let ks (m : Nat) : Nat := if m == 1 || m == 2 || m == 4 || m == 8 then 1 else 2
  let bcost := lanes.foldl (fun a sl =>
    a + ks ((List.range 4).foldl (fun m k => if g.src.getD k none == some sl then m + 2 ^ k else m) 0)) 0
  let pcost := (if g.ident then 0 else 1) + 1
  g.c != 1 || pcost ≤ bcost

/-- Limb `j` of the outputs. -/
def limbK (bs : Reg) (ins : List Nat) (outs : List OutV) (m6 m7 j : Nat) : List Instr :=
  let regIns := ins.filter (· < 32)
  let todo := outs.filter fun o => !o.kept ins
  -- slot inputs some group permutes: loaded into registers from 16
  let ldIns := (List.range ins.length).filter fun v => decide (32 ≤ ins.getD v 0) &&
    todo.any fun o => (groups o.ls).any fun g => g.v == v && wantsReg g
  let nl := ldIns.length
  let src (v : Nat) : Option Nat := let b := ins.getD v 0
    if b < 32 then some (b + j) else if ldIns.contains v then some (16 + ldIns.idxOf v) else none
  let slot (v : Nat) : Nat := 32 * (ins.getD v 0 - 32) + 32 * j
  let loads := ldIns.zipIdx.map fun (v, i) => Instr.evLoad (vreg (16 + i)) (at_ bs (slot v))
  let reads (o : OutV) (v : Nat) : Bool := o.ls.any fun l => l.any fun t => t.v == v
  -- an output into a register that is an input can go there straight when no output from it on reads that input
  let free (i : Nat) (o : OutV) : Bool := o.b < 32 && (!regIns.contains o.b ||
    (List.range ins.length).all fun v => ins.getD v 0 != o.b || (todo.drop i).all fun o' => !reads o' v)
  let dest (i : Nat) (o : OutV) : Nat := if free i o then o.b + j else 16 + nl + i
  let step (acc : List Instr × List (List (List LT) × Nat)) (oi : OutV × Nat) : List Instr × List (List (List LT) × Nat) :=
    let (o, i) := oi
    let d := dest i o
    match plainOf ins o, decide (o.b < 32) with
    | some v, false =>
      (match src v with
       | some r => (acc.1 ++ [Instr.evStore (at_ bs (32 * (o.b - 32) + 32 * j)) (vreg r)], acc.2)
       | none => (acc.1 ++ [Instr.evLoad (vreg 30) (at_ bs (slot v)), Instr.evStore (at_ bs (32 * (o.b - 32) + 32 * j)) (vreg 30)], acc.2))
    | _, _ =>
      match acc.2.findSome? fun (l, r) => (permOf o.ls l).map fun imm => (r, imm) with
      | some (r, imm) => (acc.1 ++ [.eop (.vpermq (vreg d) (vreg r) (BitVec.ofNat 8 imm))], acc.2 ++ [(o.ls, d)])
      | none => (acc.1 ++ outK bs m6 m7 (fun v => decide (32 ≤ ins.getD v 0)) src slot d o, acc.2 ++ [(o.ls, d)])
  let (body, _) := todo.zipIdx.foldl step ([], [])
  let fin := todo.zipIdx.flatMap fun (o, i) =>
    if dest i o == 16 + nl + i && !(decide (32 ≤ o.b) && (plainOf ins o).isSome) then
      (if o.b < 32 then [mov (o.b + j) (16 + nl + i)] else [Instr.evStore (at_ bs (32 * (o.b - 32) + 32 * j)) (vreg (16 + nl + i))])
    else []
  loads ++ body ++ fin

/-- `x` into `l` after every element `y` with `le y x` at its start: a stable insertion. -/
def insBy (le : Nat → Nat → Bool) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if le y x then y :: insBy le x l else x :: y :: l

/-- A stable sort by `le`, written by structural recursion so that the kernel evaluates it. -/
def sortBy (le : Nat → Nat → Bool) (l : List Nat) : List Nat := l.foldl (fun acc x => insBy le x acc) []

/-- The masks of several lanes the groups use, the commonest first. -/
def multiMasks (outs : List OutV) : List Nat :=
  let ms := outs.flatMap fun o => ((groups o.ls).map Grp.mask).filter
    fun m => m != 1 && m != 2 && m != 4 && m != 8 && m != 15
  let cnt (m : Nat) := ms.countP (· == m)
  sortBy (fun a b => cnt a ≥ cnt b) ms.eraseDups

def setK (k : KReg) (m : Nat) : List Instr := [.mov32 .rax (.imm (BitVec.ofNat 32 m)), .kmovwK k .rax]

/-- The single-lane masks, `k2`–`k5`, which every block uses: set once before the blocks. -/
def kInit : List Instr := setK .k2 1 ++ setK .k3 2 ++ setK .k4 4 ++ setK .k5 8

/-- A move then an operation on its copy, as one operation of three registers. -/
def peep : List Instr → List Instr
  | .eop (.vmovdqa64 d r) :: .eop (.bin op d' a t) :: rest =>
    if d' == d && a == d && (op == .vpaddq || op == .vpsubq) then
      .eop (.bin op d r (if t == d then r else t)) :: peep rest
    else .eop (.vmovdqa64 d r) :: peep (.eop (.bin op d' a t) :: rest)
  | .eop (.vmovdqa64 d r) :: .eop (.shift sh d' a n) :: rest =>
    if d' == d && a == d then .eop (.shift sh d r n) :: peep rest
    else .eop (.vmovdqa64 d r) :: peep (.eop (.shift sh d' a n) :: rest)
  | i :: rest => i :: peep rest
  | [] => []

/-- An output that is its own input, unchanged: in a slot (`OutV.kept`) or in registers. -/
def keptK (ins : List Nat) (o : OutV) : Bool :=
  (List.range ins.length).any fun v => ins.getD v 0 == o.b &&
    (List.range 4).all fun k => o.ls.getD k [] == [⟨v, k, 1, false⟩]

/-- The outputs a linear block computes, in order: outputs into registers that are inputs last, so that they can go
there straight. -/
def genTodo (ins : List Nat) (outs : List OutV) : List OutV :=
  let todo0 := outs.filter fun o => !keptK ins o
  let regOut (o : OutV) : Bool := o.b < 32 && ins.contains o.b
  todo0.filter (fun o => !regOut o) ++ todo0.filter regOut

/-- Its two masks of several lanes. -/
def genM6 (ins : List Nat) (outs : List OutV) : Nat := (multiMasks (genTodo ins outs)).getD 0 16
def genM7 (ins : List Nat) (outs : List OutV) : Nat := (multiMasks (genTodo ins outs)).getD 1 16

/-- Its work, after the masks are set. -/
def genBody (ins : List Nat) (outs : List OutV) : List Instr :=
  peep ((List.range 8).flatMap (limbK .rdi ins (genTodo ins outs) (genM6 ins outs) (genM7 ins outs)))

/-- The code of a linear block, as `Lanes.genLin`'s (`mb` unused). -/
def genLinK (_mb : Nat) (ins : List Nat) (outs : List OutV) : List Instr :=
  (if genM6 ins outs < 16 then setK .k6 (genM6 ins outs) else []) ++
    (if genM7 ins outs < 16 then setK .k7 (genM7 ins outs) else []) ++ genBody ins outs

/-! ## Prototype: a block as a loop over the limbs, with the products' operands and result in slots -/

/-- A block as a loop over the limbs: place 0 read is the slot at `pin`, places 0 and 8 written are the slots at `pa`
and `pb` (offsets in the working space; 0 drops the output). Its inputs and the outputs it computes. -/
def loopIns (pin : Nat) (ins : List Nat) : List Nat :=
  ins.map fun b => if b == 0 then pin / 32 + 32 else b

def loopOuts (pin pa pb : Nat) (ins : List Nat) (outs : List OutV) : List OutV :=
  ((outs.filter fun o => (o.b != 8 || pb != 0) && (o.b != 0 || pa != 0)).map fun o =>
    { o with b := if o.b == 0 then pa / 32 + 32 else if o.b == 8 then pb / 32 + 32 else o.b }).filter
    fun o => !keptK (loopIns pin ins) o

/-- Its two masks of several lanes. -/
def loopM6 (pin pa pb : Nat) (ins : List Nat) (outs : List OutV) : Nat := (multiMasks (loopOuts pin pa pb ins outs)).getD 0 16
def loopM7 (pin pa pb : Nat) (ins : List Nat) (outs : List OutV) : Nat := (multiMasks (loopOuts pin pa pb ins outs)).getD 1 16

/-- The masks set, `r11` at the first limb and the count. -/
def loopPre (pin pa pb : Nat) (ins : List Nat) (outs : List OutV) : List Instr :=
  let m6 := loopM6 pin pa pb ins outs
  let m7 := loopM7 pin pa pb ins outs
  (if m6 < 16 then setK .k6 m6 else []) ++ (if m7 < 16 then setK .k7 m7 else []) ++
    [.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 8)]

/-- One limb's work, through `r11`. -/
def loopBody (pin pa pb : Nat) (ins : List Nat) (outs : List OutV) : List Instr :=
  peep (limbK .r11 (loopIns pin ins) (loopOuts pin pa pb ins outs) (loopM6 pin pa pb ins outs) (loopM7 pin pa pb ins outs) 0)

def loopLin (pin pa pb : Nat) (ins : List Nat) (outs : List OutV) : Prog isa :=
  .seq (.block (loopPre pin pa pb ins outs))
    (.loop (.block (loopBody pin pa pb ins outs ++ [.alu .add .r11 (.imm 32), .alu .sub .rcx (.imm 1)])) .ne)

/-- `ymm0`–`ymm7` (and `ymm8`–`ymm15`) from the slots at `r8` (and `r9`). -/
def ldA : List Instr := (List.range 8).map fun j => Instr.evLoad (vreg j) (at_ .r8 (32 * j))
def ldB : List Instr := (List.range 8).map fun j => Instr.evLoad (vreg (8 + j)) (at_ .r9 (32 * j))
/-- `ymm0`–`ymm7` into the slot at `r8`. -/
def stR : List Instr := (List.range 8).map fun j => Instr.evStore (at_ .rdx (32 * j)) (vreg j)
/-- `ymm0`–`ymm7` into the slot at `off`. -/
def stAt (off : Nat) : List Instr := (List.range 8).map fun j => Instr.evStore (at_ .rdi (off + 32 * j)) (vreg j)

end VG.Impl.Fe48.X86_64.LanesK
