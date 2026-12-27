module

public import VerifiedGarbage.Impl.P256.X86_64.Ifma.Vec

/-!
# Registers for straight-line vector code, slots used again

`Ifma.alloc`'s allocation, but a slot of the working space whose value is dead
is used again for the next value stored, and a multiplication takes a factor
that has no register from its slot (`evMadd52Load`, on `ymm` registers only), so that long blocks need
fewer slots, loads and spills.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.AllocR

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

/-- The allocation as it goes: the register of each value that has one, with
the place of its next use; the slot of each value that was stored; the free
registers; the number of slots used; and the instructions, the last first. -/
structure ASR where
  reg : List (Nat × Nat × Nat)
  slot : List (Nat × Nat)
  free : List Nat
  nslots : Nat
  out : List Instr
  /-- The register each value is wanted in, if it is free when the value is made. -/
  want : List (Nat × Nat) := []
  /-- Slots whose values are dead. -/
  fslots : List Nat := []
  /-- Whether a multiplication may take a factor from its slot. -/
  memMadd : Bool := true

/-- The register of `v`, if it has one. -/
def ASR.regOf (a : ASR) (v : Nat) : Option Nat := (a.reg.find? fun e => e.1 == v).map (·.2.1)

def ASR.drop (a : ASR) (v : Nat) : ASR := { a with reg := a.reg.filter fun e => !(e.1 == v) }

def ASR.emit (a : ASR) (i : Instr) : ASR := { a with out := i :: a.out }

/-- Take the register of `v`, storing it if it is not yet stored. -/
def ASR.spill (c : Cfg) (a : ASR) (v : Nat) : ASR × Nat :=
  let r := (a.regOf v).getD 0
  let a := a.drop v
  if (find a.slot v).isNone then
    match true, a.fslots with
    | true, f :: fs =>
      ({ a with slot := (v, f) :: a.slot, fslots := fs, out := estore c.z (c.smem f) (vreg r) :: a.out }, r)
    | _, _ =>
      ({ a with slot := (v, a.nslots) :: a.slot, nslots := a.nslots + 1,
                out := estore c.z (c.smem a.nslots) (vreg r) :: a.out }, r)
  else (a, r)

/-- A register: the highest free one, else that of the value (not in `keep`)
used furthest ahead. -/
def ASR.getReg (c : Cfg) (a : ASR) (keep : List Nat) : ASR × Nat :=
  match a.free with
  | f :: fs =>
    let r := fs.foldl max f
    ({ a with free := a.free.erase r }, r)
  | [] =>
    let lt (x y : Nat × Nat × Nat) : Bool := x.2.2 < y.2.2 || (x.2.2 == y.2.2 && x.1 < y.1)
    let cand := a.reg.filter fun e => !keep.contains e.1
    let best := cand.foldl (fun b e => if lt b e then e else b) (cand.headD (0, 0, 0))
    a.spill c best.1

/-- A register for the value `v`: the one it is wanted in, if that is free, else `getReg`'s. -/
def ASR.getRegFor (c : Cfg) (a : ASR) (v : Nat) (keep : List Nat) : ASR × Nat :=
  match find a.want v with
  | some r => if a.free.contains r then ({ a with free := a.free.erase r }, r) else a.getReg c keep
  | none => a.getReg c keep

/-- `v` in a register, loaded from its slot if it has none; its next use is at `idx`. -/
def ASR.ensure (c : Cfg) (a : ASR) (v idx : Nat) (keep : List Nat) : ASR :=
  match a.regOf v with
  | some _ => a
  | none =>
    let (a, r) := a.getReg c keep
    { a with reg := (v, r, idx) :: a.reg, out := eload c.z (vreg r) (c.smem ((find a.slot v).getD 0)) :: a.out }

/-- The register of `v`, which has one. -/
def ASR.r (a : ASR) (v : Nat) : VReg := vreg ((a.regOf v).getD 0)

/-- A constant in a register of its own: the one the value `v` is wanted in, if it is free. -/
def ASR.const (c : Cfg) (a : ASR) (k : K4) (keep : List Nat) (v : Nat := atEnd) : ASR × Nat :=
  let (a, r) := a.getRegFor c v keep
  (a.emit (econst c.z (vreg r) (c.kmem k)), r)

/-- Free the registers of the values `vs`. -/
def ASR.release (a : ASR) (vs : List Nat) : ASR :=
  vs.foldl (fun a v => match a.regOf v with
    | some r => { a.drop v with free := r :: a.free }
    | none => a) a

/-- The register for the result of an operation that writes over `acc`:
`acc`'s own if this is its last use (and it is not also `rest`'s), else a
copy. -/
def ASR.over (c : Cfg) (a : ASR) (acc : Nat) (keep dying rest : List Nat) (v : Nat := atEnd) : ASR × Nat × List Nat :=
  if dying.contains acc ∧ ¬ rest.contains acc then
    let r := (a.regOf acc).getD 0
    (a.drop acc, r, dying.erase acc)
  else
    let (a, r) := a.getRegFor c v keep
    (a.emit (emov c.z (vreg r) (a.r acc)), r, dying)

/-- One operation, numbered `idx`, with the next uses `ann` of its value and
of the values it takes: these into registers, then its instructions. -/
def ASR.stepCore (c : Cfg) (a : ASR) (op : Op) (idx : Nat) (ann : Option Nat × List (Option Nat)) : ASR :=
  let srcs := op.srcs
  let nexts := srcs.zip ann.2
  let dying := (nexts.filter fun e => e.2.isNone).map (·.1) |>.eraseDups
  -- a multiplication's factor that has no register is taken from its slot (where `memMadd`), but on `zmm` registers, whose
  -- products take no factor from memory in the model, it is loaded first
  let msrc : Option Nat := match a.memMadd && !c.z, op with
    | true, .madd _ acc x y =>
      let inSlot := fun v => (a.regOf v).isNone && (find a.slot v).isSome && !(acc == some v)
      if inSlot y && !(x == y) then some y else if inSlot x then some x else none
    | _, _ => none
  let a := (srcs.filter fun s => !(msrc == some s)).foldl (fun a s => a.ensure c s idx srcs) a
  let msl : Nat := (msrc.bind (find a.slot ·)).getD 0
  -- the result in `r`, and the next uses of the values taken
  let bind (a : ASR) (r : Nat) : ASR :=
    let reg := a.reg.map fun e => match nexts.find? fun x => x.1 == e.1 with
      | some x => (e.1, e.2.1, x.2.getD atEnd)
      | none => e
    match ann.1 with
    | some n => { a with reg := (idx, r, n) :: reg }
    | none => { a with reg := reg, free := r :: a.free }
  -- an operation of its sources' registers into any register
  let plain (mk : VReg → Instr) : ASR :=
    let a' := a.release dying
    let (a', r) := a'.getRegFor c idx []
    bind (a'.emit (mk (vreg r))) r
  match op with
  | .reg _ => a
  | .ld b d => plain fun r => eload c.z r (at_ b d)
  | .const k => plain fun r => econst c.z r (c.kmem k)
  | .zero => plain fun r => ebin c.z .vpxorq r r r
  | .slr x n k =>
    match (if n = 48 ∧ k = 16 then c.sh else none) with
    | some o =>
      let (a, t) := a.getRegFor c idx srcs
      let a := (a.emit (econst c.z (vreg t) (at_ c.cb o))).emit (ebin c.z .vpshufb (vreg t) (a.r x) (vreg t))
      bind (a.release dying) t
    | none =>
    let a' := a.release dying
    let (a', r) := a'.getRegFor c idx []
    let a' := a'.emit (eshift c.z .vpsllq (vreg r) (a.r x) (BitVec.ofNat 8 n))
    bind (a'.emit (eshift c.z .vpsrlq (vreg r) (vreg r) (BitVec.ofNat 8 k))) r
  | .sel m x y =>
    let (a, r, dying) := a.over c x srcs dying [y, m] idx
    let a := a.emit (eblend c.z (vreg r) (a.r y) (a.r m))
    bind (a.release dying) r
  | .add x y => plain fun r => ebin c.z .vpaddq r (a.r x) (a.r y)
  | .sub x y => plain fun r => ebin c.z .vpsubq r (a.r x) (a.r y)
  | .sll x n => plain fun r => eshift c.z .vpsllq r (a.r x) (BitVec.ofNat 8 n)
  | .srl x n => plain fun r => eshift c.z .vpsrlq r (a.r x) (BitVec.ofNat 8 n)
  | .sra x n => plain fun r => esra c.z r (a.r x) (BitVec.ofNat 8 n)
  | .perm x o => plain fun r => eperm c.z r (a.r x) (BitVec.ofNat 8 o)
  | .addc x k =>
    let (a, t) := a.const c k srcs idx
    let a := a.emit (ebin c.z .vpaddq (vreg t) (a.r x) (vreg t))
    bind (a.release dying) t
  | .andc x k =>
    let (a, t) := a.const c k srcs idx
    let a := a.emit (ebin c.z .vpandq (vreg t) (a.r x) (vreg t))
    bind (a.release dying) t
  | .blend x y m =>
    let (a, t) := a.const c (K4.lanes m) srcs
    let (a, r, dying) := a.over c x srcs dying [y] idx
    let a := a.emit (eblend c.z (vreg r) (a.r y) (vreg t))
    bind ({ a with free := t :: a.free }.release dying) r
  | .madd h acc x y =>
    let (a, r, dying) := match acc with
      | some z => a.over c z srcs dying [x, y] idx
      | none =>
        let (a, r) := a.getRegFor c idx srcs
        (a.emit (ebin c.z .vpxorq (vreg r) (vreg r) (vreg r)), r, dying)
    let i := match msrc with
      | some m => .evMadd52Load h (vreg r) (a.r (if m == y then x else y)) (c.smem msl)
      | none => emadd c.z h (vreg r) (a.r x) (a.r y)
    let a := a.emit i
    bind (a.release dying) r
  | .maddc h acc x k =>
    let (a, r, dying) := match acc with
      | some z => a.over c z srcs dying [x] idx
      | none =>
        let (a, r) := a.getRegFor c idx srcs
        (a.emit (ebin c.z .vpxorq (vreg r) (vreg r) (vreg r)), r, dying)
    let a := a.emit (.evMadd52Load h (vreg r) (a.r x) (c.kmem k))
    bind (a.release dying) r

/-- `stepCore`, then with `Cfg.reuse` the slots of the values that died there are free again. -/
def ASR.step (c : Cfg) (a : ASR) (op : Op) (idx : Nat) (ann : Option Nat × List (Option Nat)) : ASR :=
  let a' := a.stepCore c op idx ann
  if true then
    let dying := ((op.srcs.zip ann.2).filter fun e => e.2.isNone).map (·.1)
    dying.foldl (fun a v => match find a.slot v with
      | some i => { a with slot := a.slot.filter (fun e => !(e.1 == v)), fslots := i :: a.fslots }
      | none => a) a'
  else a'

/-- Where `v` is: its register, else its slot. -/
def ASR.loc (a : ASR) (v : Nat) : Loc :=
  match a.regOf v with
  | some r => .reg r
  | none => .slot ((find a.slot v).getD 0)

/-- The operations from the one numbered `idx`, with their next uses, a piece at a time. -/
def allocGo (c : Cfg) (cuts : List (Nat × List Nat)) :
    List (Op × Option Nat × List (Option Nat)) → Nat → ASR × List (List Instr) × List (List Loc) →
      ASR × List (List Instr) × List (List Loc)
  | [], _, st => st
  | (op, ann) :: rest, idx, (a, ps, ls) =>
    match cuts.find? fun e => e.1 == idx with
    | some e =>
      let a' : ASR := { a with slot := a.slot.filter (fun x => (a.regOf x.1).isNone), out := [] }
      allocGo c cuts rest (idx + 1) (a'.step c op idx ann, a.out.reverse :: ps, e.2.map a.loc :: ls)
    | none => allocGo c cuts rest (idx + 1) (a.step c op idx ann, ps, ls)

/-- The code of a block, in pieces: each value of `outs` is left in the
register given with it; a new piece starts before each operation of `cuts`,
and with the pieces come the places, there, of the values given with it (a
value that has a register then is no longer taken to be in its slot, so that
each has one place). -/
def allocCuts (c : Cfg) (ops : List Op) (cuts : List (Nat × List Nat)) (outs : List (Nat × Nat))
    (memMadd : Bool := true) : List (List Instr) × List (List Loc) :=
  let ov := outs.map (·.1)
  let ann := annOf ops ov
  let oa := ops.zip ann
  -- what the registers hold when the block starts, where it is used
  let live : List (Nat × Nat × Nat) := oa.zipIdx.filterMap fun ((op, an), idx) => match op, an.1 with
    | .reg r, some n => some (idx, r, n)
    | _, _ => none
  let a : ASR := ⟨live, [], (List.range 32).filter fun r => !(live.any fun e => e.2.1 == r), 0, [], wants ops outs, [], memMadd⟩
  let (a, ps, ls) := allocGo c cuts oa 0 (a, [], [])
  let a := outs.foldl (fun a o => a.ensure c o.1 atEnd ov) a
  let ms := outs.filterMap fun o =>
    let r := (a.regOf o.1).getD 0
    if r == o.2 then none else some (o.2, r)
  let used := outs.map (·.2) ++ outs.map fun o => (a.regOf o.1).getD 0
  let tmp := ((List.range 32).reverse.find? fun r => !used.contains r).getD 31
  (((a.out.reverse ++ pmove c.z tmp (2 * ms.length + 1) ms) :: ps).reverse, ls.reverse)

/-- The code of a block in one piece. -/
def alloc (c : Cfg) (ops : List Op) (outs : List (Nat × Nat)) (memMadd : Bool := true) : List Instr :=
  (allocCuts c ops [] outs memMadd).1.flatten

end VG.Impl.Fe48.X86_64.AllocR
