import VerifiedGarbage.TCB.Rust
import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86_64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.X86_64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86_64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.X86_64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86_64

namespace VG.Impl.Weierstrass.X86_64.TCombCfg
open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- `winIndex`, then the round `rsi` added. -/
def winIndexR (w : Nat) : List Instr := winIndex w ++ [.alu .add .rcx (.reg .rsi)]

def hdigitR (s : Nat) : List Instr :=
  winIndexR (K.w * s) ++ hornerStride s K.bits (K.w - 1) ++
  [.movzx8 .rdx (winByte (K.bits + (K.w - 1) * s)), .alu .sub .rdx (.imm 1),
    .alu .and .rdx (.imm (BitVec.ofNat 32 (K.H - 1))), .alu .xor .rax (.reg .rdx),
    .alu .add .rax (.imm 1), .mov .r8 (.reg .rax)]

def hsignMaskR (s : Nat) : List Instr :=
  winIndexR (K.w * s) ++ [.movzx8 .rax (winByte (K.bits + (K.w - 1) * s)), .alu .sub .rax (.imm 1),
    .mov .rcx (.reg .rax)]

def hnegYR (s : Nat) : List Instr :=
  Mont.X86_64.sub K.M K.neg K.zero K.E.y ++ K.hsignMaskR s ++ sel K.M.n K.E.y K.E.y K.neg

def stepHJR (s : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigitR s)) <|
  .seq K.selectL <|
  .seq (.block (K.hnegYR s)) <|
  .seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))) <|
  .block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])

/-- Round `rsi`: doubled but in the first round, its top comb loaded (first round) or added,
its full combs; then `rsi -= 1` (borrow after round 0). -/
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

def combHJTL (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block [.vop (.vmovq .xmm8 .rsi), .mov32 .rsi (.imm (BitVec.ofNat 32 (s - 1)))]) <|
  .seq (.loop (K.roundHJL Kt s) .ae) <|
  .seq (fprogB K.cold K.outOpsZ) (.block (K.outFix ++ [.movqR .rsi .xmm8]))

end VG.Impl.Weierstrass.X86_64.TCombCfg

namespace VG.Impl.Ecdsa.X86_64.Cfg
open VG.X86_64 VG.Impl.Weierstrass.X86_64
def gMulGTL (c : Cfg) (d : CombData) (s t : Nat) (tsT : String) : Prog isa :=
  .call c.combGFn ((c.combCfgGT d s).combHJTL ((c.combCfgGT d s).topCfg s t tsT) s)
end VG.Impl.Ecdsa.X86_64.Cfg

open VG VG.Rust VG.Impl.Ecdsa.X86_64

def T : EmitTarget := EmitTarget.of VG.X86_64.target VG.X86_64.emitter

def dump (p : Prog VG.X86_64.isa) (out : String) : IO Unit := do
  match p with
  | .call n b =>
    let lines := bodyLines T (T.printer.function b)
    IO.FS.writeFile (out ++ ".tmpl") (template T.printer.call lines)
    IO.FS.writeFile (out ++ ".s") (String.intercalate "\n" ((n ++ ":") :: assembly T.printer.call lines))
  | _ => throw (IO.userError "not a call")

def main (args : List String) : IO Unit := do
  let d := args.headD "."
  dump (brainpoolp224r1SF.gMulGTL brainpoolp224r1Comb 2 4 brainpoolp224r1Top.1) (d ++ "/bp224")
  dump (brainpoolp256r1SF.gMulGTL brainpoolp256r1Comb 2 2 brainpoolp256r1Top.1) (d ++ "/bp256")
  dump (brainpoolp320r1SF.gMulGTL brainpoolp320r1Comb 2 4 brainpoolp320r1Top.1) (d ++ "/bp320")
  dump (brainpoolp384r1SF.gMulGTL brainpoolp384r1Comb 2 6 brainpoolp384r1Top.1) (d ++ "/bp384")
  dump (brainpoolp512r1SF.gMulGTL brainpoolp512r1Comb 2 4 brainpoolp512r1Top.1) (d ++ "/bp512")
  dump brainpoolp224r1CombG (d ++ "/bp224o")
