module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ

/-!
# Hamburg's signed comb with a top comb, its rounds one loop

`TCombCfg.combHJT` (`Impl/Weierstrass/X86_64/TCombHJ.lean`) with its rounds as one loop
(`combHJTL`), so that the code of a comb's entry, its addition and the top comb's is emitted
once: the round lives in `xmm8`, from `s - 1` down, which the digits add to the window's index
(`hdigitR`, `hsignMaskR`) through `rdx`. Each round doubles `A` but the first (round `s - 1`),
then loads the top comb's entry into `A` (the first round) or adds it, then adds its full combs'
from the last down (`stepHJR`). The field arithmetic uses every general register but `rbx`,
`rdi`, `rbp` and `rsp`, so no general register can hold the round.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.TCombCfg

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- `winIndex`, then the round in `xmm8` added: `rcx = w rbx + xmm8`. -/
def winIndexR (w : Nat) : List Instr := winIndex w ++ [.movqR .rdx .xmm8, .alu .add .rcx (.reg .rdx)]

/-- `hdigit` of the round in `xmm8`. -/
def hdigitR (s : Nat) : List Instr :=
  winIndexR (K.w * s) ++ hornerStride s K.bits (K.w - 1) ++
  [.movzx8 .rdx (winByte (K.bits + (K.w - 1) * s)), .alu .sub .rdx (.imm 1),
    .alu .and .rdx (.imm (BitVec.ofNat 32 (K.H - 1))), .alu .xor .rax (.reg .rdx),
    .alu .add .rax (.imm 1), .mov .r8 (.reg .rax)]

/-- `hsignMask` of the round in `xmm8`. -/
def hsignMaskR (s : Nat) : List Instr :=
  winIndexR (K.w * s) ++ [.movzx8 .rax (winByte (K.bits + (K.w - 1) * s)), .alu .sub .rax (.imm 1),
    .mov .rcx (.reg .rax)]

/-- `hnegY` of the round in `xmm8`. -/
def hnegYR (s : Nat) : List Instr :=
  Mont.X86_64.sub K.M K.neg K.zero K.E.y ++ K.hsignMaskR s ++ sel K.M.n K.E.y K.E.y K.neg

/-- `stepHJ` of the round in `xmm8`. -/
def stepHJR (s : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigitR s)) <|
  .seq K.selectL <|
  .seq (.block (K.hnegYR s)) <|
  .seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))) <|
  .block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])

/-- `rax = xmm8`, compared with `s - 1`: whether this is the first round. -/
def firstRound (s : Nat) : List Instr := [.movqR .rax .xmm8, .alu .cmp .rax (.imm (BitVec.ofNat 32 (s - 1)))]

/-- The round in `xmm8` counted down; `CF` its borrow after round `0`. -/
def nextRound : List Instr := [.movqR .rax .xmm8, .alu .sub .rax (.imm 1), .xop (.movq .xmm8 .rax)]

/-- The round in `xmm8`: `A` doubled but in the first round (`s - 1`), the top comb's entry
(`Kt`) loaded into `A` in the first round, else added, the full combs' added from the last down
(`stepHJR`); then the round counted down (`nextRound`), which borrows after round `0`. -/
def roundHJL (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block (firstRound s)) <|
  .seq (.ite .e (.block []) K.dblHJ) <|
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigitR s)) <|
  .seq Kt.selH <|
  .seq (.block (Kt.hnegYR s ++ firstRound s)) <|
  .seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
    (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))) (.block K.copyZ))) <|
  .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
  .seq (.loop (K.stepHJR s) .ne) <|
  .block nextRound

/-- `xmm8 = s - 1`, the first round. -/
def startRounds (s : Nat) : List Instr := [.mov32 .rax (.imm (BitVec.ofNat 32 (s - 1))), .xop (.movq .xmm8 .rax)]

/-- `combHJT` with its rounds one loop (`roundHJL`, the round in `xmm8` from `s - 1` down);
then `A` in projective coordinates (`outOpsZ`, `outFix`). -/
def combHJTL (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block (startRounds s)) <|
  .seq (.loop (K.roundHJL Kt s) .ae) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)

end VG.Impl.Weierstrass.X86_64.TCombCfg
