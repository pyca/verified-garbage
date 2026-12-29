module

public import VerifiedGarbage.Impl.Frame.X86_64

/-!
# Registers that differ between two runs (x86-64)

`deadStep i D`: of the registers `D` that may differ before the instruction `i`,
those that still do after it. An instruction that reads one of them has none
(`Proof/Framework/X86_64/Dead.lean`: from states that differ only in `D`, it
runs the same).
-/

@[expose] public section

namespace VG.X86_64

/-- `i` reads or writes `q` without naming it. -/
def _root_.VG.X86_64.Instr.implicit (q : Reg) : Instr → Bool
  | .shiftCl .. => q == .rcx
  | .mul _ => q == .rax || q == .rdx
  | .mulx .. => q == .rdx
  | _ => false

/-- `i` writes `q`, all 64 bits, and does not read it. -/
def Instr.kills (q : Reg) : Instr → Bool
  | .mov d src | .mov32 d src => d == q && src.noReg q
  | .movImm64 d _ | .movqR d _ | .leaSym d _ => d == q
  | .lea d m | .movzx8 d m | .movzx16 d m => d == q && m.noReg q
  | .alu32 .xor d (.reg r) => d == q && r == q
  | .mul r => q == .rdx && r != .rdx
  | .mulx hi lo src => (hi == q || lo == q) && q != .rdx && src.noReg q
  | _ => false

/-- `i` neither reads nor writes `q`: `Instr.regFree` without what is unnamed, and with `neg`, `kmovw`, `vpblendmq`, `ekop` and `emem`. -/
def Instr.free (q : Reg) : Instr → Bool
  | .neg d => d != q
  | .kmovwK _ r => r != q
  | .emem _ _ m => m.noReg q
  | .vpblendmq .. | .ekop .. => true
  | i => i.regFree q && !i.implicit q

/-- The registers of `D` that still differ after `i`; none if it reads one. -/
def deadStep (i : Instr) : List Reg → Option (List Reg)
  | [] => some []
  | q :: D => if i.free q then (deadStep i D).map (q :: ·)
    else if i.kills q then deadStep i D else none

/-- `deadStep` of the instructions of `l` in turn. -/
def deadSteps : List Instr → List Reg → Option (List Reg)
  | [], D => some D
  | i :: l, D => (deadStep i D).bind (deadSteps l)

/-- `D` and the registers of `E`. -/
def addRegs (D E : List Reg) : List Reg := D ++ E.filter (!D.contains ·)

end VG.X86_64
