module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ

/-!
# Hamburg's signed comb with a top comb, its rounds one loop

`TCombCfg.combHJT` (`Impl/Weierstrass/X86_64/TCombHJ.lean`) with its rounds as one loop
(`combHJTL`), so that the code of a comb's entry, its addition and the top comb's is emitted
once: the round lives in `rsi`, from `s - 1` down, which the digits add to the window's index
(`hdigitR`, `hsignMaskR`), and the caller's `rsi` is kept in `xmm8` around the loop. Each round
doubles `A` but the first (`rsi = s - 1`), then loads the top comb's entry into `A` (the first
round) or adds it, then adds its full combs' from the last down (`stepHJR`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.TCombCfg

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- `winIndex`, then the round `rsi` added: `rcx = w rbx + rsi`. -/
def winIndexR (w : Nat) : List Instr := winIndex w ++ [.alu .add .rcx (.reg .rsi)]

/-- `hdigit` of round `rsi`. -/
def hdigitR (s : Nat) : List Instr :=
  winIndexR (K.w * s) ++ hornerStride s K.bits (K.w - 1) ++
  [.movzx8 .rdx (winByte (K.bits + (K.w - 1) * s)), .alu .sub .rdx (.imm 1),
    .alu .and .rdx (.imm (BitVec.ofNat 32 (K.H - 1))), .alu .xor .rax (.reg .rdx),
    .alu .add .rax (.imm 1), .mov .r8 (.reg .rax)]

/-- `hsignMask` of round `rsi`. -/
def hsignMaskR (s : Nat) : List Instr :=
  winIndexR (K.w * s) ++ [.movzx8 .rax (winByte (K.bits + (K.w - 1) * s)), .alu .sub .rax (.imm 1),
    .mov .rcx (.reg .rax)]

/-- `hnegY` of round `rsi`. -/
def hnegYR (s : Nat) : List Instr :=
  Mont.X86_64.sub K.M K.neg K.zero K.E.y ++ K.hsignMaskR s ++ sel K.M.n K.E.y K.E.y K.neg

/-- `stepHJ` of round `rsi`. -/
def stepHJR (s : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigitR s)) <|
  .seq K.selectL <|
  .seq (.block (K.hnegYR s)) <|
  .seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))) <|
  .block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])

/-- Round `rsi`: `A` doubled but in the first round (`rsi = s - 1`), the top comb's entry
(`Kt`) loaded into `A` in the first round, else added, the full combs' added from the last down
(`stepHJR`); then `rsi -= 1`, which borrows after round `0`. -/
def roundHJL (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block [.alu .cmp .rsi (.imm (BitVec.ofNat 32 (s - 1)))]) <|
  .seq (.ite .e (.block []) K.dblHJ) <|
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigitR s)) <|
  .seq Kt.selH <|
  .seq (.block (Kt.hnegYR s ++ [.alu .cmp .rsi (.imm (BitVec.ofNat 32 (s - 1)))])) <|
  .seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
    (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))) (.block K.copyZ))) <|
  .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
  .seq (.loop (K.stepHJR s) .ne) <|
  .block [.alu .sub .rsi (.imm 1)]

/-- `combHJT` with its rounds one loop (`roundHJL`, `rsi` from `s - 1` down), the caller's
`rsi` kept in `xmm8`; then `A` in projective coordinates (`outOpsZ`, `outFix`). -/
def combHJTL (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block [.xop (.movq .xmm8 .rsi), .mov32 .rsi (.imm (BitVec.ofNat 32 (s - 1)))]) <|
  .seq (.loop (K.roundHJL Kt s) .ae) <|
  .seq (fprogB K.cold K.outOpsZ) (.block (K.outFix ++ [.movqR .rsi .xmm8]))

end VG.Impl.Weierstrass.X86_64.TCombCfg
