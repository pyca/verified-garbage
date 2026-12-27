module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6

/-!
# P-521 four-lane steps that also run as eight lanes

The steps of `P521C6`, written so that each instruction, on `zmm` registers with every offset in the working
space doubled, does in each 256-bit half what it does on `ymm` registers (`Proof/Fe48/X86_64/Halves.lean`): no
instruction reads one quadword for every lane (a broadcast reads one address, which differs between the halves),
and a product loads its factors into registers first (the model's products take no factor from memory on `zmm`
registers). Linear blocks take each input in a slot into a register and permute it there, as `LanesK.grpK` does
where that is shorter; a sum reads its bias's lane 0 as a whole slot, permuted.

Nothing here is trusted or proved: what a block computes is checked.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Half

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.Lanes
open VG.Impl.Fe48.X86_64.LanesK (outK peep)

/-- Limb `j` of the outputs, as `LanesK.limbK`, with every input in a slot that an output reads loaded first. -/
def limbR (bs : Reg) (ins : List Nat) (outs : List OutV) (m6 m7 j : Nat) : List Instr :=
  let regIns := ins.filter (· < 32)
  let todo := outs.filter fun o => !LanesK.keptK ins o
  let ldIns := (List.range ins.length).filter fun v => decide (32 ≤ ins.getD v 0) &&
    todo.any fun o => (groups o.ls).any fun g => g.v == v
  let nl := ldIns.length
  let src (v : Nat) : Option Nat := let b := ins.getD v 0
    if b < 32 then some (b + j) else if ldIns.contains v then some (16 + ldIns.idxOf v) else none
  let slot (v : Nat) : Nat := 32 * (ins.getD v 0 - 32) + 32 * j
  let loads := ldIns.zipIdx.map fun (v, i) => Instr.evLoad (vreg (16 + i)) (at_ bs (slot v))
  let reads (o : OutV) (v : Nat) : Bool := o.ls.any fun l => l.any fun t => t.v == v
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
      | none => (acc.1 ++ outK bs m6 m7 (fun _ => false) src slot d o, acc.2 ++ [(o.ls, d)])
  let (body, _) := todo.zipIdx.foldl step ([], [])
  let fin := todo.zipIdx.flatMap fun (o, i) =>
    if dest i o == 16 + nl + i && !(decide (32 ≤ o.b) && (plainOf ins o).isSome) then
      (if o.b < 32 then [mov (o.b + j) (16 + nl + i)] else [Instr.evStore (at_ bs (32 * (o.b - 32) + 32 * j)) (vreg (16 + nl + i))])
    else []
  loads ++ body ++ fin

/-- One limb of a linear block, through `r11`, as `LanesK.loopBody`. -/
def loopBody (ins : List Nat) (outs : List OutV) : List Instr :=
  peep (limbR .r11 (LanesK.loopIns 0 ins) (LanesK.loopOuts 0 0 0 ins outs) (LanesK.loopM6 0 0 0 ins outs)
    (LanesK.loopM7 0 0 0 ins outs) 0)

/-- A linear block as a loop over the 11 limbs, as `P521C6.loopLin`. -/
def loopLin (ins : List Nat) (outs : List OutV) : Prog isa :=
  .seq (.block (P521C6.kpre (LanesK.loopM6 0 0 0 ins outs) (LanesK.loopM7 0 0 0 ins outs) ++
      [.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 11)]))
    (.loop (.block (loopBody ins outs ++ [.alu .add .r11 (.imm 32), .alu .sub .rcx (.imm 1)])) .ne)

/-- Limb `j` of a sum's bias, as `P521C6.biasI`: lane 0 of the slot at `cs` in every lane, by a permutation. -/
def biasI (cs c j : Nat) : List Instr :=
  if c = 0 then [] else
    [.evLoad (vreg 22) (at_ .rdi (cs + 32 * j)), .eop (.vpermq (vreg 22) (vreg 22) 0)] ++
      (if c = 3 then [.eop (.bin .vpaddq (vreg (11 + j)) (vreg (11 + j)) (vreg 22))] else []) ++
      [.eop (.shift .vpsllq (vreg 22) (vreg 22) 1), .eop (.bin .vpaddq (vreg (11 + j)) (vreg (11 + j)) (vreg 22))]

/-- Limb `j` of a sum, as `P521C6.sumI`. -/
def sumI (cs : Nat) (k : P521C6.SumK) (c j : Nat) : List Instr :=
  (match k with
    | .add => [.eop (.bin .vpaddq (vreg (11 + j)) (vreg (11 + j)) (vreg j))]
    | .sub => [.eop (.bin .vpsubq (vreg (11 + j)) (vreg (11 + j)) (vreg j))]
    | .dsub => [.eop (.shift .vpsllq (vreg (11 + j)) (vreg (11 + j)) 1),
        .eop (.bin .vpsubq (vreg (11 + j)) (vreg (11 + j)) (vreg j))]) ++ biasI cs c j

/-- A sum's work on the registers. -/
def sumBody (cs : Nat) (k : P521C6.SumK) (c : Nat) : List Instr := (List.range 11).flatMap (sumI cs k c)

/-- A product of `P521K.mulK` that loads each factor from its slot into a register before it uses it. -/
def mulKCode : List Instr := AllocR.alloc P521K.cfgK P521K.mulKBlk.1 P521K.mulKBlk.2.zipIdx false

/-- A sum of the slots at `a` and `b` into the slot at `o`, as `P521C6.sumC`, the bias at `cs`. -/
def sumC (cs : Nat) (k : P521C6.SumK) (c a b o : Nat) : Prog isa :=
  .seq (.block (P521C6.leaL [(.r8, a), (.r9, b), (.rdx, o)]))
    (.call (P521C6.sumName k c) (.block (P521K.ldA11 ++ (P521K.ldB11 ++ (sumBody cs k c ++ P521K.stS11)))))

/-- A step's code, as `P521C6.Step.progs`, its product's code given. -/
def Step.progs (cs : Nat) (mk : List Instr) : P521C6.Step → List (Prog isa)
  | .lin ins outs => [loopLin ins outs]
  | .mul ca cb a b o => [.block [], P521C6.prodC (P521C6.mulName ca cb (o != 0))
      (.seq (.block (P521K.carsW ca cb)) (.call "vg_p521_mulk_ifma" (.block mk))) false a b o]
  | .car a o => [.block [], P521C6.prodC (P521C6.carName (o != 0)) (.block P521K.carA) true a 0 o]
  | .sum k c a b o => [sumC cs k c a b o]

/-- Steps in order, the bias at `cs`. -/
def steps (cs : Nat) (mk : List Instr) (l : List P521C6.Step) : Prog isa := P521C6.seqP (l.flatMap (Step.progs cs mk))

end VG.Impl.Fe48.X86_64.P521Half
