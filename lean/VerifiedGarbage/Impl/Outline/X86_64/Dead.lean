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

/-! `deadStep` asks each register of `D` of every instruction. Most name none of them, which one conjunction of bits
finds (`deadStepF`). -/

/-- The bit of a register. -/
def Reg.bit (r : Reg) : Nat := Nat.shiftLeft 1 r.ctorIdx

def MemOp.bits (m : MemOp) : Nat := match m.index with
  | none => m.base.bit
  | some r => Nat.lor m.base.bit r.bit

def Src.bits : Src → Nat
  | .reg r => r.bit
  | .imm _ => 0
  | .mem m => m.bits

def VOp.bits : VOp → Nat
  | .vmovq _ r | .vmovd _ r => r.bit
  | _ => 0

def EOp.bits : EOp → Nat
  | .vmovq _ r => r.bit
  | _ => 0

/-- The registers that `i` may read or write: all of them, if not one of the instructions that most code is of. -/
def Instr.bits : Instr → Nat
  | .mov d s | .alu _ d s | .mov32 d s | .alu32 _ d s | .cmov _ d s | .adcx d s | .adox d s => Nat.lor d.bit s.bits
  | .store m r => Nat.lor m.bits r.bit
  | .mulx hi lo s => Nat.lor (Reg.bit .rdx) (Nat.lor hi.bit (Nat.lor lo.bit s.bits))
  | .mul r => Nat.lor (Reg.bit .rax) (Nat.lor (Reg.bit .rdx) r.bit)
  | .lea d m => Nat.lor d.bit m.bits
  | .shift _ d _ | .movImm64 d _ => d.bit
  | .vop op => op.bits
  | .eop op => op.bits
  | .evLoad _ m | .evBroadcastLoad _ m | .evStore m _ | .evMadd52Load _ _ _ m | .emem _ _ m => m.bits
  | .vpblendmq .. | .ekop .. => 0
  | _ => 65535

/-- The registers of a list. -/
def bitsOf : List Reg → Nat
  | [] => 0
  | r :: D => Nat.lor r.bit (bitsOf D)

/-- `deadStep`. -/
def deadStepF (i : Instr) (D : List Reg) : Option (List Reg) := match D with
  | [] => some []
  | q :: D => bif Nat.beq (Nat.land i.bits (bitsOf (q :: D))) 0 then some (q :: D) else deadStep i (q :: D)

/-- `deadStep` of the instructions of `l` in turn. -/
def deadSteps : List Instr → List Reg → Option (List Reg)
  | [], D => some D
  | i :: l, D => (deadStep i D).bind (deadSteps l)

/-- `deadSteps`. -/
def deadStepsF : List Instr → List Reg → Option (List Reg)
  | [], D => some D
  | i :: l, D => (deadStepF i D).bind (deadStepsF l)

/-- `D` and the registers of `E`. -/
def addRegs (D E : List Reg) : List Reg := D ++ E.filter (!D.contains ·)

end VG.X86_64
