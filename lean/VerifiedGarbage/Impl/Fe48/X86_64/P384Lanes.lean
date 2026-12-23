module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384NCode

/-!
# Linear combinations of lanes of vectors of four field elements, a limb at a time

`genLin` writes the code of a linear block: each output vector's lanes are sums of multiples of lanes of the input
vectors (in `ymm` registers, or in slots of the working space), computed limb by limb. Terms of one input, sign and
multiple are taken together: the input's limb permuted (`vpermq`) so that each output lane sees its term's lane,
the lanes without that term cleared (`vpandq` with a mask from the table of constants), multiplied by shifts and
additions, and added to or taken from the output. An output that is an input kept in its slot needs no code.

Nothing here is trusted or proved: what a block computes is checked (`linChkS`, `Proof/Fe48/X86_64/FldS.lean`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.Lanes

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- A term of a lane: `c` times lane `k` of input `v`, taken away if `neg`. -/
structure LT where
  v : Nat
  k : Nat
  c : Nat := 1
  neg : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- An output: the place of its first limb, and the terms of each of its four lanes. -/
structure OutV where
  b : Nat
  ls : List (List LT)
  deriving Repr, Inhabited

/-- The masks of lanes `m`, for `m` from 0 to 15: lane `k` all ones where bit `k` of `m` is set. -/
def maskWords : List Nat := (List.range 16).flatMap fun m => (List.range 4).map fun k => if m.testBit k then 2 ^ 64 - 1 else 0

/-- Terms of one input, multiple and sign, for each output lane the input lane, if any. -/
structure Grp where
  v : Nat
  c : Nat
  neg : Bool
  src : List (Option Nat)
  deriving Inhabited

def addTerm (gs : List Grp) (k : Nat) (t : LT) : List Grp :=
  match gs.findIdx? (fun g => g.v == t.v && g.c == t.c && g.neg == t.neg && (g.src.getD k none).isNone) with
  | some i => gs.modify i fun g => { g with src := g.src.set k (some t.k) }
  | none => gs ++ [⟨t.v, t.c, t.neg, (List.replicate 4 none).set k (some t.k)⟩]

/-- An output's terms by groups, those added first. -/
def groups (ls : List (List LT)) : List Grp :=
  let gs := (List.range 4).foldl (fun gs k => (ls.getD k []).foldl (fun gs t => addTerm gs k t) gs) []
  gs.filter (fun g => !g.neg) ++ gs.filter (·.neg)

def Grp.mask (g : Grp) : Nat := (List.range 4).foldl (fun m k => if (g.src.getD k none).isSome then m + 2 ^ k else m) 0
def Grp.ident (g : Grp) : Bool := (List.range 4).all fun k => match g.src.getD k none with | some s => s == k | none => true
def Grp.imm (g : Grp) : Nat := (List.range 4).foldl (fun a k => a + ((g.src.getD k none).getD k) * 4 ^ k) 0

/-- Whether an output is input `v`, at its place, unchanged. -/
def OutV.kept (ins : List Nat) (o : OutV) : Bool :=
  32 ≤ o.b && (List.range ins.length).any fun v => ins.getD v 0 == o.b &&
    (List.range 4).all fun k => o.ls.getD k [] == [⟨v, k, 1, false⟩]

def add (d a b : Nat) : Instr := .eop (.bin .vpaddq (vreg d) (vreg a) (vreg b))
def sub (d a b : Nat) : Instr := .eop (.bin .vpsubq (vreg d) (vreg a) (vreg b))
def mov (d a : Nat) : Instr := .eop (.vmovdqa64 (vreg d) (vreg a))

/-- `r` multiplied by `c`, its bits from the top (`bits` of them below the top one), with `t` holding `r`. -/
def scaleGo (r t c : Nat) : Nat → List Instr
  | 0 => []
  | n + 1 => add r r r :: (if c.testBit n then [add r r t] else []) ++ scaleGo r t c n

def scale (r t c : Nat) : List Instr :=
  if c ≤ 1 then [] else if c &&& (c - 1) = 0 then [.eop (.shift .vpsllq (vreg r) (vreg r) (BitVec.ofNat 8 (Nat.log2 c)))]
  else mov t r :: scaleGo r t c (Nat.log2 c)

/-- The registers of the masks: mask `ms[i]` in `ymm (mbase + i)`. -/
def maskReg (mbase : Nat) (ms : List Nat) (m : Nat) : Nat := mbase + ms.idxOf m

/-- A group's value, into `d` if it is the output's first (`first`), else added to or taken from `d`, with input `v`'s
limb in register `src v`. -/
def grpCode (mbase : Nat) (ms : List Nat) (src : Nat → Nat) (d : Nat) (first : Bool) (g : Grp) : List Instr :=
  let s := src g.v
  let T := if first then d else 30
  let plain := g.ident && g.mask == 15 && g.c == 1
  let val : List Instr × Nat :=
    if plain then ([], s) else
    let (c1, r) := if g.ident then ([], s) else ([.eop (.vpermq (vreg T) (vreg s) (BitVec.ofNat 8 g.imm))], T)
    let (c2, r) := if g.mask == 15 then (c1, r) else (c1 ++ [.eop (.bin .vpandq (vreg T) (vreg r) (vreg (maskReg mbase ms g.mask)))], T)
    let (c3, r) := if g.c == 1 then (c2, r) else ((if r == T then c2 else c2 ++ [mov T r]) ++ scale T 31 g.c, T)
    (c3, r)
  if first then
    if g.neg then [.eop (.bin .vpxorq (vreg d) (vreg d) (vreg d))] ++ (val.1.map fun i => i) ++ [sub d d val.2]
    else val.1 ++ (if val.2 == d then [] else [mov d val.2])
  else val.1 ++ [if g.neg then sub d d val.2 else add d d val.2]

/-- The first group taken away needs its value apart from `d`: a first group that is taken away is computed as `0 - x`. -/
def outCode (mbase : Nat) (ms : List Nat) (src : Nat → Nat) (d : Nat) (o : OutV) : List Instr :=
  let gs := groups o.ls
  match gs with
  | [] => [.eop (.bin .vpxorq (vreg d) (vreg d) (vreg d))]
  | g :: rest =>
    (if g.neg then [.eop (.bin .vpxorq (vreg d) (vreg d) (vreg d))] ++ grpCode mbase ms src d false g else grpCode mbase ms src d true g) ++
      rest.flatMap (grpCode mbase ms src d false)

/-- The lane of `o'` that each lane of `o` is, if `o` is `o'` permuted. -/
def permOf (o o' : List (List LT)) : Option Nat :=
  (List.range 4).foldl (fun acc k => acc.bind fun a =>
    ((List.range 4).find? fun k' => o'.getD k' [] == o.getD k []).map fun k' => a + k' * 4 ^ k) (some 0)

/-- Whether an output is input `v`'s lanes, unchanged. -/
def plainOf (ins : List Nat) (o : OutV) : Option Nat :=
  (List.range ins.length).find? fun v => (List.range 4).all fun k => o.ls.getD k [] == [⟨v, k, 1, false⟩]

/-- The inputs in slots that the outputs other than kept ones read: only those are loaded. -/
def slotUsed (ins : List Nat) (outs : List OutV) : List Nat :=
  (List.range ins.length).filter fun v => decide (32 ≤ ins.getD v 0) &&
    (outs.filter fun o => !o.kept ins).any fun o => o.ls.any fun l => l.any fun t => t.v == v

/-- Limb `j` of the outputs. -/
def limbCode (ins : List Nat) (outs : List OutV) (ms : List Nat) (j : Nat) : List Instr :=
  let nl := (slotUsed ins outs).length
  let mbase := 16 + nl + (outs.filter fun o => !o.kept ins).length
  let slotIns := slotUsed ins outs
  let loads := slotIns.zipIdx.map fun (v, i) => Instr.evLoad (vreg (16 + i)) (at_ .rdi (32 * (ins.getD v 0 - 32) + 32 * j))
  let src (v : Nat) : Nat := let b := ins.getD v 0; if b < 32 then b + j else 16 + slotIns.idxOf v
  let regIns := (ins.filter (· < 32))
  let todo := outs.filter fun o => !o.kept ins
  let dest (i : Nat) (o : OutV) : Nat := if o.b < 32 ∧ !regIns.contains o.b then o.b + j else 16 + nl + i
  -- each output: its code, and the register its value is in (none: stored straight from an input)
  let step (acc : List Instr × List (List (List LT) × Nat)) (oi : OutV × Nat) : List Instr × List (List (List LT) × Nat) :=
    let (o, i) := oi
    let d := dest i o
    match plainOf ins o, decide (o.b < 32) with
    | some v, false => (acc.1 ++ [Instr.evStore (at_ .rdi (32 * (o.b - 32) + 32 * j)) (vreg (src v))], acc.2)
    | _, _ =>
      match acc.2.findSome? fun (l, r) => (permOf o.ls l).map fun imm => (r, imm) with
      | some (r, imm) => (acc.1 ++ [.eop (.vpermq (vreg d) (vreg r) (BitVec.ofNat 8 imm))], acc.2 ++ [(o.ls, d)])
      | none => (acc.1 ++ outCode mbase ms src d o, acc.2 ++ [(o.ls, d)])
  let (body, _) := todo.zipIdx.foldl step ([], [])
  let fin := todo.zipIdx.flatMap fun (o, i) =>
    if dest i o == 16 + nl + i && !(decide (32 ≤ o.b) && (plainOf ins o).isSome) then
      (if o.b < 32 then [mov (o.b + j) (16 + nl + i)] else [Instr.evStore (at_ .rdi (32 * (o.b - 32) + 32 * j)) (vreg (16 + nl + i))])
    else []
  loads ++ body ++ fin

/-- The masks the outputs' groups use, other than all lanes. -/
def masksOf (outs : List OutV) : List Nat :=
  (outs.flatMap fun o => (groups o.ls).map Grp.mask).foldl (fun ms m => if m == 15 || ms.contains m then ms else ms ++ [m]) []

/-- The code of a linear block from the inputs at places `ins` (from 0 or 8, registers; from 32, slots) to the outputs
`outs`, with the masks of lanes at byte `mb` of the table of constants (`maskWords`). -/
def genLin (mb : Nat) (ins : List Nat) (outs : List OutV) : List Instr :=
  let ms := masksOf (outs.filter fun o => !o.kept ins)
  let mbase := 16 + (slotUsed ins outs).length + (outs.filter fun o => !o.kept ins).length
  ms.zipIdx.map (fun (m, i) => Instr.evLoad (vreg (mbase + i)) (at_ .r10 (mb + 32 * m))) ++
    (List.range 8).flatMap (limbCode ins outs ms)

end VG.Impl.Fe48.X86_64.Lanes
