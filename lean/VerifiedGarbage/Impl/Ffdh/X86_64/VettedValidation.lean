module

public import VerifiedGarbage.Impl.Ffdh.VettedGroups
public import VerifiedGarbage.Impl.MlKem.X86_64.Common
import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Impl.RsaPkcs1Sig.X86_64.Encode
public import VerifiedGarbage.TCB.X86_64.Isa

/-! Exact standard-domain recognition before the selected general validator.
Only two public argument words are saved in the existing scratch header. -/

@[expose] public section
namespace VG.Impl.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Impl.Ffdh.VettedGroups

def tableSym : String := "VG_FFDH_VETTED_GROUPS_X64"
def tableConsts : List (String × List (BitVec 64)) := [(tableSym, tableWords)]

def entry : List Instr := [.mov .r9 (.reg .rcx),
  .store (at_ .r9 128) .rsi, .store (at_ .r9 136) .rdx]

/-- `rsi` is at a record: `rdx` is 1, which `compare` replaces, and `ZF`
says whether the record's modulus has the domain's length. -/
def header : List Instr := [.mov32 .rax (.mem (at_ .rsi 0)), .mov32 .rdx (.imm 1),
  .alu .cmp .rax (.mem (at_ .r9 136))]

def compareArgs : List Instr := [.alu .add .rsi (.imm 8), .mov .rcx (.mem (at_ .r9 128))]

/-- `ZF` is set if the record's group is the domain. -/
def record : Prog isa := .seq (.block header)
  (.seq (.ite .e (.seq (.seq (.block compareArgs) VG.Impl.RsaPkcs1Sig.X86_64.compare)
    (.block [.alu .sub .rsi (.imm 8)])) (.block []))
    (.block [.alu .test .rdx (.reg .rdx)]))

/-- The record's width into `rax`, leaving `ZF` set, which ends the loop. -/
def found : List Instr := [.mov32 .rax (.mem (at_ .rsi 4))]

/-- `rsi` past the record, `ZF` set if that is the table's end, and `rax` 0. -/
def next : List Instr := [.mov32 .rax (.mem (at_ .rsi 0)), .mov .rcx (.reg .rax),
  .alu .add .rcx (.reg .rax), .alu .add .rcx (.reg .rax), .alu .add .rsi (.reg .rcx),
  .alu .add .rsi (.imm 8), .leaSym .rax tableSym, .alu .add .rax (.imm (BitVec.ofNat 32 17744)),
  .alu .cmp .rax (.reg .rsi), .mov32 .rax (.imm 0)]

def step : Prog isa := .seq record (.ite .e (.block found) (.block next))

/-- `rax` is the width of the table's group that is the domain, or 0. -/
def scan : Prog isa := .seq (.block [.leaSym .rsi tableSym]) (.loop step .ne)

def restore : List Instr := [.mov .rsi (.mem (at_ .r9 128)),
  .mov .rdx (.mem (at_ .r9 136)), .mov .rcx (.reg .r9)]

def code (fallback : Prog isa) : Prog isa := .seq (.seq (.block entry) scan)
  (.seq (.block [.alu .test .rax (.reg .rax)])
    (.ite .ne (.block [.mov32 .rax (.imm 1)]) (.seq (.block restore) fallback)))

end VG.Impl.Ffdh.X86_64.VettedValidation
