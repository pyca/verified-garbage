module

public import VerifiedGarbage.Impl.Rsa.X86_64.CrtIfma

/-!
# 512-bit code from 256-bit code

`wideC` writes four-lane code on `zmm` registers, each instruction doing in each 256-bit half what it does on `ymm`
registers with every offset in the working space halved (the pointer registers, `isPtr`, hold offsets from `rdi`).
`Proof/Fe48/X86_64/Halves.lean` proves that the copy does that.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.Halves

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-- The registers that hold offsets in the working space (`base` plus them in a half). -/
def isPtr : Reg → Bool
  | .r8 | .r9 | .rdx | .r10 | .r11 => true
  | _ => false

/-- The opmask registers whose bits 7:4 are bits 3:0. -/
def symK : KReg → Bool
  | .k2 | .k3 | .k4 | .k5 | .k6 | .k7 => true
  | _ => false

/-- The operand that both halves access through for a half's operand: `[rdi + 2 d]` for `[rdi + d]`, and
`[rdi + 2 p + 2 d]` for `[p + d]`. -/
def wideM (m : MemOp) : MemOp :=
  if m.base = .rdi then { base := .rdi, disp := 2 * m.disp } else { base := .rdi, index := some m.base, scale := 2, disp := 2 * m.disp }

def okM (m : MemOp) : Bool :=
  m.index == none && (m.base == .rdi || isPtr m.base) && decide (0 ≤ m.disp) && decide (m.disp % 32 = 0)

/-- The instruction on `zmm` registers that does in each half what `o` does. -/
def wideO : EOp → Option E5Op
  | .bin o d a b => some (.bin o d a b)
  | .shift o d a n => some (.shift o d a n)
  | .vpermq d a o => some (.vpermq d a o)
  | .vpmadd52 h d a b => some (.vpmadd52 h d a b)
  | .vpternlogq d a b n => some (.vpternlogq d a b n)
  | .vpsraq d a n => some (.vpsraq d a n)
  | .vmovdqa64 d a => some (.vmovdqa64 d a)
  | _ => none

/-- The end of a limb loop's body: the pointer to the next limb, and the count. -/
def tailV : List Instr := [.alu .add .r11 (.imm 32), .alu .sub .rcx (.imm 1)]
def tailZ : List Instr := [.lea .r11 { base := .r11, disp := 32 }, .alu .sub .rcx (.imm 1)]

/-- The instruction on `zmm` registers for a half's instruction, if it has one. -/
def wide1 : Instr → Option Instr
  | .eop o => (wideO o).map .e5op
  | .evLoad d m => if okM m then some (.e5Load d (wideM m)) else none
  | .evStore m r => if okM m then some (.e5Store (wideM m) r) else none
  | .kAddSub sub d k a b => if symK k then some (.ekop (.bin (if sub then .vpsubq else .vpaddq) a b) d k false) else none
  | .lea p m => if isPtr p && m == at_ .rdi m.disp.toNat && decide (0 ≤ m.disp) && decide (m.disp.toNat % 32 = 0) &&
      decide (m.disp.toNat < 2 ^ 31) then some (.mov32 p (.imm (BitVec.ofNat 32 m.disp.toNat))) else none
  | .mov32 .rax (.imm v) => if v.toNat < 16 then some (.mov32 .rax (.imm (BitVec.ofNat 32 (17 * v.toNat)))) else none
  | .mov32 .rcx (.imm v) => some (.mov32 .rcx (.imm v))
  | .kmovwK k .rax => if symK k then some (.kmovwK k .rax) else none
  | _ => none

/-- The code on `zmm` registers for a half's code. -/
def wideL : List Instr → Option (List Instr)
  | [] => some []
  | .alu .add .r11 (.imm 32) :: .alu .sub .rcx (.imm 1) :: r => (wideL r).map (tailZ ++ ·)
  | i :: r => (wide1 i).bind fun i' => (wideL r).map (i' :: ·)

def wideP : Prog isa → Option (Prog isa)
  | .block l => (wideL l).map .block
  | .seq a b => (wideP a).bind fun a' => (wideP b).map (.seq a')
  | .loop b c => (wideP b).map (.loop · c)
  | _ => none

/-- As `wideP`, also through calls: each function called is the 512-bit one of the 256-bit one's, named by `nm`. -/
def wideC (nm : String → String) : Prog isa → Option (Prog isa)
  | .block l => (wideL l).map .block
  | .seq a b => (wideC nm a).bind fun a' => (wideC nm b).map (.seq a')
  | .loop b c => (wideC nm b).map (.loop · c)
  | .call n b => (wideC nm b).map (.call (nm n))
  | _ => none

end VG.Impl.Fe48.X86_64.Halves
