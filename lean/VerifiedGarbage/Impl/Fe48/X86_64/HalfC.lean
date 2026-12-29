module

public import VerifiedGarbage.Impl.Rsa.X86_64.CrtIfma
public import VerifiedGarbage.Impl.Fe48.X86_64.Halves

/-!
# Eight-lane code whose halves are two copies of four-lane code

`flatP` reads code on `zmm` registers as the straight-line code on `ymm` registers that it does in each 256-bit half: its
pointers followed, its loops over limbs (`rax` counting down from 64 by 8) and calls written out, and each
operand in the working space replaced by its place in a half's own (`Proof/Fe48/X86_64/HalfC.lean`), where the slots are
rows of 32 bytes at `rdi`, not 64, and the constants that the code broadcasts, words of a static at `r10`, are rows of four
copies there.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.HalfC

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- What a register holds: an address in the working space, or a number. -/
inductive Val where
  | ptr (o : Nat)
  | num (n : Nat)
  deriving DecidableEq

/-- What is known of the registers. -/
abbrev Regs := List (Reg × Val)

def getV : Regs → Reg → Option Val
  | [], _ => none
  | (q, v) :: l, r => if q = r then some v else getV l r

def setV (r : Reg) (v : Val) : Regs → Regs
  | [] => [(r, v)]
  | (q, w) :: l => if q = r then (r, v) :: l else (q, w) :: setV r v l

/-- Where an operand's base is in the working space. -/
def baseO (e : Regs) (r : Reg) : Option Nat :=
  if r = .rdi then some 0 else match getV e r with
    | some (.ptr o) => some o
    | _ => none

/-- What an operand's index adds. -/
def idxO (e : Regs) (m : MemOp) : Option Nat :=
  match m.index with
  | none => some 0
  | some i => match getV e i with
    | some (.num n) => some (n * m.scale)
    | _ => none

/-- An operand's offset in the working space. -/
def offO (e : Regs) (m : MemOp) : Option Nat :=
  (baseO e m.base).bind fun b => (idxO e m).bind fun i =>
    if 0 ≤ (b : Int) + i + m.disp then some ((b : Int) + i + m.disp).toNat else none

/-- An operand's offset in the constants, which are at `r10`. -/
def offK (e : Regs) (m : MemOp) : Option Nat :=
  if m.base = .r10 then (idxO e m).bind fun i => if 0 ≤ (i : Int) + m.disp then some ((i : Int) + m.disp).toNat else none else none

/-- A half's place of a slot's row: the slots are at 1088. -/
def rowO (e : Regs) (m : MemOp) : Option Nat :=
  (offO e m).bind fun o => if 1088 ≤ o ∧ o % 64 = 0 ∧ o + 64 ≤ 6784 then some ((o - 1088) / 2) else none

/-- A half's row of a constant that is broadcast. -/
def cstO (e : Regs) (m : MemOp) : Option MemOp :=
  (offK e m).bind fun o => if o % 8 = 0 ∧ o < 272 then some (at_ .r10 (4 * o))
    else if o % 8 = 0 ∧ 304 ≤ o ∧ o < 368 then some (at_ .rdi (2848 + 4 * (o - 304))) else none

/-- An instruction on vectors in a half. -/
def flatV (e : Regs) : Instr → Option Instr
  | .e5op o => match o with
    | .bin o d a b => some (.eop (.bin o d a b))
    | .shift o d a n => some (.eop (.shift o d a n))
    | .vpermq d a o => some (.eop (.vpermq d a o))
    | .vpmadd52 h d a b => some (.eop (.vpmadd52 h d a b))
    | .vpternlogq d a b n => some (.eop (.vpternlogq d a b n))
    | .vpsraq d a n => some (.eop (.vpsraq d a n))
    | .vmovdqa64 d a => some (.eop (.vmovdqa64 d a))
    | _ => none
  | .e5Load d m => (rowO e m).map fun v => .evLoad d (at_ .rdi v)
  | .e5Store m r => (rowO e m).map fun v => .evStore (at_ .rdi v) r
  | .emem .vpbroadcastq d m => (cstO e m).map (.evLoad d)
  | .e5Broadcast d m => if offK e m = some 272 then some (.evLoad d (at_ .r10 1088)) else none
  | .ekop (.bin .vpaddq a b) d k false => if k ≠ .k0 ∧ k ≠ .k7 then some (.kAddSub false d k a b) else none
  | .ekop (.bin .vpsubq a b) d k false => if k ≠ .k0 ∧ k ≠ .k7 then some (.kAddSub true d k a b) else none
  | _ => none

/-- The general registers that the code may write. -/
def chg : List Reg := [.rax, .rcx, .rdx, .r8, .rbx]

/-- What an instruction on general registers makes known. -/
def flatG (e : Regs) : Instr → Option Regs
  | .lea r m => if r = .rdi ∨ r ∉ chg then none else (offO e m).map fun o => setV r (.ptr o) e
  | .mov32 r (.imm v) => if r = .rdi ∨ r ∉ chg then none else some (setV r (.num v.toNat) e)
  | _ => none

/-- Straight-line code in a half, and what is known after it. -/
def flatL (e : Regs) : List Instr → Option (List Instr × Regs)
  | [] => some ([], e)
  | i :: is => match flatV e i with
    | some j => (flatL e is).map fun r => (j :: r.1, r.2)
    | none => (flatG e i).bind fun e' => flatL e' is

/-- The end of a pass of a loop over limbs. -/
def dec : Instr := .alu .sub .rax (.imm 8)

/-- The body's pass at each count from `n` down. -/
def flatN (e : Regs) (body : List Instr) : Nat → Option (List Instr)
  | 0 => some []
  | n + 1 => (body.mapM (flatV (setV .rax (.num (8 * (n + 1))) e))).bind fun l =>
    (flatN e body n).map (l ++ ·)

/-- A loop over limbs. -/
def limbs (body : List Instr) : Prog isa := .loop (.block (body ++ [dec])) .ne

/-- Code in a half, and what is known after it. -/
def flatP (e : Regs) : Prog isa → Option (List Instr × Regs)
  | .block l => flatL e l
  | .seq a b => (flatP e a).bind fun r => (flatP r.2 b).map fun q => (r.1 ++ q.1, q.2)
  | .call _ b => flatP e b
  | .loop (.block l) .ne => if l.getLast? = some dec ∧ getV e .rax = some (.num 64) then
      (flatN e l.dropLast 8).map fun r => (r, setV .rax (.num 0) e) else none
  | _ => none

/-! ## Slots -/

/-- The slot at `r` to the registers from `b`, and back. -/
def ld (b : Nat) (r : Reg) : List Instr := (List.range 8).map fun j => .e5Load (vreg (b + j)) (at_ r (64 * j))
def st (r : Reg) : List Instr := (List.range 8).map fun j => .e5Store (at_ r (64 * j)) (vreg j)

/-! ## Products -/

/-- An instruction of a four-lane product (`P384NCode.lean`) on `zmm`: its constants, rows at `r10`, are broadcast from words,
and its slot is row 88 of the working space. `xmm16` is free where a factor is a constant. -/
def wideI : Instr → List Instr
  | .eop o => (Halves.wideO o).toList.map .e5op
  | .evLoad d m => if m.base = .rdi then [.e5Load d (at_ .rdi 6720)] else
      if m.disp = 1088 then [.e5Broadcast d (at_ .r10 272)] else [.emem .vpbroadcastq d (at_ .r10 (m.disp.toNat / 4))]
  | .evStore _ r => [.e5Store (at_ .rdi 6720) r]
  | .evMadd52Load h d a m => [.emem .vpbroadcastq (.hi .xmm16) (at_ .r10 (m.disp.toNat / 4)), .e5op (.vpmadd52 h d a (.hi .xmm16))]
  | _ => []

/-- What `wideI` does in a half. -/
def viewI : Instr → List Instr
  | .evLoad d m => [.evLoad d (if m.base = .rdi then at_ .rdi 2816 else m)]
  | .evStore _ r => [.evStore (at_ .rdi 2816) r]
  | .evMadd52Load h d a m => [.evLoad (.hi .xmm16) m, .eop (.vpmadd52 h d a (.hi .xmm16))]
  | i => [i]

end VG.Impl.Fe48.X86_64.HalfC
