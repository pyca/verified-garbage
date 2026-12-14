module

public import VerifiedGarbage.Impl.TripleDes.X86.Block

@[expose] public section

namespace VG.Impl.TripleDes.X86.Key
open VG.X86 VG.Impl.TripleDes.X86

def save : List Instr := saveWithArg 4
def restore : List Instr := blockRestore
/-- The key's words of the component that the round-key pointer starts (at `schedule + 128c`,
the key's at `key + 8c`). -/
def keyPtr : List Instr :=
  [.mov .edx (.mem (memOp .ebp 16)), .alu .sub .edx (.mem (memOp .esp 12)), .shift .shr .edx 4,
    .alu .add .edx (.mem (memOp .esp 4))]
def readKey : List Instr :=
  [.mov .edi (.mem (memOp .edx 0)), .mov .esi (.mem (memOp .edx 4)), .bswap .edi, .bswap .esi]
def loadHead : List Instr := keyPtr ++ readKey
def loadTail : List Instr :=
  [rr .esi .ebx, rr .edi .eax, imm .eax 0, .store (memOp .ebp 20) .eax]
def load : List Instr :=
  loadHead ++ permuteCode Spec.TripleDes.pc1 64 32 28 .eax .ebx .esi .edi .ecx ++ loadTail
def rotate28 (r : Reg) (n : Nat) : List Instr :=
  [rr .eax r, .shift .shr .eax (28 - n), .shift .ror r (32 - n),
    .alu .xor r (.reg .eax), .alu .and r (.imm 268435455)]
def rotate (n : Nat) : Prog isa := .block (rotate28 .esi n ++ rotate28 .edi n)
def rotation : Prog isa :=
  .seq (.block [.mov .eax (.mem (memOp .ebp 20)), .alu .cmp .eax (.imm 2)])
    (.ite .b (rotate 1)
      (.seq (.block [.alu .cmp .eax (.imm 8)]) (.ite .e (rotate 1)
        (.seq (.block [.alu .cmp .eax (.imm 15)]) (.ite .e (rotate 1) (rotate 2))))))
def storeTail : List Instr :=
  [.mov .edx (.mem (memOp .ebp 16)), .mov .ecx (.mem (memOp .ebp 20)),
    .store (memOp .edx 0) .eax, .store (memOp .edx 4) .ebx,
    .alu .add .edx (.imm 8), .store (memOp .ebp 16) .edx,
    .alu .add .ecx (.imm 1), .store (memOp .ebp 20) .ecx, .alu .cmp .ecx (.imm 16)]
def storeRound : List Instr :=
  permuteCode Spec.TripleDes.pc2 56 28 32 .eax .ebx .edi .esi .ecx ++ storeTail
def component : Prog isa :=
  .seq (.block load) (.loop (.seq rotation (.block storeRound)) .ne)
/-- The round-key pointer at the schedule, before the first component. -/
def start : List Instr := [.mov .edx (.mem (memOp .esp 12)), .store (memOp .ebp 16) .edx]
/-- ZF when the components done, `(pointer − schedule) / 16`, are the key's length (two or three). -/
def more : List Instr :=
  [.mov .eax (.mem (memOp .esp 8)), .mov .edx (.mem (memOp .ebp 16)), .alu .sub .edx (.mem (memOp .esp 12)),
    .shift .shr .edx 4, .alu .cmp .eax (.reg .edx)]
def copyWords (n : Nat) : List Instr :=
  (List.range n).flatMap fun j =>
    [.mov .eax (.mem (memOp .edx (4 * j))), .store (memOp .edx (256 + 4 * j)) .eax]
def copyThird : List Instr := ([.mov .edx (.mem (memOp .esp 12))] : List Instr) ++ copyWords 32
def expandKey : Prog isa :=
  .seq (.block save) (.seq (.block start) (.seq (.loop (.seq component (.block more)) .ne)
    (.seq (.block [.mov .eax (.mem (memOp .esp 8)), .alu .cmp .eax (.imm 16)])
      (.seq (.ite .e (.block copyThird) (.block [])) (.block restore)))))
end VG.Impl.TripleDes.X86.Key
