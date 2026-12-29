module

public import VerifiedGarbage.TCB.Code
public import VerifiedGarbage.Spec.Rsa
public import VerifiedGarbage.Impl.Ffdh.VettedGroups
import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Impl.Bignum.Arm.CompareBytes

/-! Exact vetted-domain recognition with one shared table and one comparison loop. -/

@[expose] public section
namespace VG.Impl.Ffdh.Arm.VettedGroups
open VG VG.Arm

export VG.Impl.Ffdh.VettedGroups (Group groups wordBytes tableBytes tableWord tableWords)
namespace Group
export VG.Impl.Ffdh.VettedGroups.Group (domain bytes)
end Group
def recognize : List Group → Nat → List Byte → Nat
  | [], _, _ => 0
  | g :: gs, k, dom =>
    if g.len = k ∧ dom = g.domain.take dom.length then g.bits else recognize gs k dom

def tableSym : String := "VG_FFDH_VETTED_GROUPS"
def tableConsts : List (String × List (BitVec 64)) := [(tableSym, tableWords)]

/-- The table pointer stays at a record until the next one is tried. The existing RSA
byte comparator preserves the public outer-loop registers. -/
def header : List Instr :=
  [.ldr .r5 .r4 0, .cmp .r5 (.reg .r6), .dp .add .r5 .r5 (.shifted .r5 .lsl 1), .mov .r2 (.imm 1)]

def compareArgs : List Instr :=
  [.mov .r0 (.reg .r9), .dp .add .r1 .r4 (.imm 8), .mov .lr (.reg .r10), .mov .r2 (.imm 0)]

def compare : Prog isa := .seq (.block compareArgs) VG.Impl.Bignum.Arm.compareBytes

def matched : List Instr := [.ldr .r5 .r4 4, .mov .r7 (.imm 0)]
def next : List Instr :=
  [.dp .add .r4 .r4 (.reg .r5), .dp .add .r4 .r4 (.imm 8), .mov .r5 (.imm 0), .subs .r7 .r7 (.imm 1)]

def finish : Prog isa :=
  .seq (.block [.cmp .r2 (.imm 0)])
    (.seq (.ite .eq (.block matched) (.block next)) (.block [.cmp .r7 (.imm 0)]))

def step : Prog isa :=
  .seq (.block header) (.seq (.ite .eq compare (.block [])) finish)

def loop : Prog isa := .loop step .ne

/-- Return the vetted cap in r5, zero when no complete domain matches.
The workspace pointer r0 is restored and memory is unchanged. -/
def entry : List Instr :=
  [.mov .r8 (.reg .r0), .ldrSp .r9 24, .ldrSp .r10 28,
    .ldrSp .r6 32, .adrSym .r4 tableSym, .mov .r7 (.imm 10)]

def code : Prog isa := .seq (.block entry) (.seq loop (.block [.mov .r0 (.reg .r8)]))

end VG.Impl.Ffdh.Arm.VettedGroups
