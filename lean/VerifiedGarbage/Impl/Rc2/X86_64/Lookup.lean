module

public import VerifiedGarbage.Spec.Rc2
public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Constant-time RC2 selection on baseline x86-64

All candidates are visited in a fixed order. The secret index is compared
with each public candidate using arithmetic, never used as an address or
branch condition. Subtracting one from `x XOR i` borrows exactly when
`x = i`; `sbb r10, r10` turns that borrow into the selection mask.
-/

@[expose] public section

namespace VG.Impl.Rc2.X86_64

open VG.X86_64

def memOp (base : Reg) (offset : Nat) : MemOp := { base, disp := Int.ofNat offset }
def rr (dst src : Reg) : Instr := .mov dst (.reg src)
def imm (dst : Reg) (n : Nat) : Instr := .mov dst (.imm (BitVec.ofNat 32 n))

/-- Load the little-endian 16-bit word `i` of the round's row, which `rcx`
points at, into `r8`. -/
def loadKey (i : Nat) : List Instr := [.movzx16 .r8 (memOp .rcx (2 * i))]

end VG.Impl.Rc2.X86_64
