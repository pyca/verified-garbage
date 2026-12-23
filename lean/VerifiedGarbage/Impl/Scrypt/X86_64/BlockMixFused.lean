module

public import VerifiedGarbage.Impl.Scrypt.X86_64.BlockMix

/-! Scalar BlockMix retaining its words across Salsa invocations: words 0–11
but 7 in their registers (`inReg`), words 7 and 12–15 in their slots in
scratch[0, 20). Loop metadata lives in scratch[24, 56) (`b + 128k`,
`y + 64k`, `y + 64 (r + k)` and the count of pairs left), scratch[56, 64) is
a temporary, and scratch[64, 112) retains the caller's saved registers.
During the rounds `rdi` holds word 7, and the block being written, which it
holds around them, waits in `xmm0`. -/

@[expose] public section

namespace VG.Impl.Scrypt.X86_64
open VG.X86_64

def fusedSetup : List Instr :=
  ([.store (at_ .r13 24) .rbx, .store (at_ .r13 32) .rdx,
   .store (at_ .r13 40) .r12, .store (at_ .r13 48) .r14,
   .mov .rsi (.reg .r13), .mov .rdi (.reg .r15)] : List Instr) ++ load

/-- XOR the retained X with the next input and save the feed-forward words:
the words in registers here (word 7 is in its slot, `fusedXorSlot`). -/
def fusedXorWord (k : Nat) : List Instr :=
  if inReg k then
    [.alu32 .xor (wreg k) (.mem (at_ .rax (4 * k))), .store32 (at_ .rdi (4 * k)) (wreg k)]
  else []

/-- The same for a word in its slot, through `rcx`. -/
def fusedXorSlot (k : Nat) : List Instr :=
  [.mov32 .rcx (.mem (at_ .rsi (slotOff k))), .alu32 .xor .rcx (.mem (at_ .rax (4 * k))),
   .store32 (at_ .rdi (4 * k)) .rcx, .store32 (at_ .rsi (slotOff k)) .rcx]

/-- The `n`th word in a slot: 12–15, then 7 (`slotOff (slotWord n) = 4 n`). -/
def slotWord (n : Nat) : Nat := if n < 4 then 12 + n else 7

def fusedXor : List Instr :=
  (List.range 12).flatMap fusedXorWord ++ ([.store (at_ .rsi 56) .rcx] : List Instr) ++
  (List.range 5).flatMap (fun n => fusedXorSlot (slotWord n)) ++ ([.mov .rcx (.mem (at_ .rsi 56))] : List Instr)

def fusedFinishWord (k : Nat) : List Instr :=
  finishWord k ++ if inReg k then [] else [.store32 (at_ .rsi (slotOff k)) .rax]

/-- The block being written, `y + 64k` or `y + 64 (r + k)`. -/
def dstOff (odd : Bool) : Nat := if odd then 40 else 32

/-- `rdi` waits in `xmm0` while it holds word 7 for the rounds, which use no
vector register. -/
def fusedCore : Prog isa :=
  .seq (.block (fusedXor ++ [.xop (.movq .xmm0 .rdi), .mov32 .rdi (.mem (at_ .rsi (slotOff 7)))])) <|
  .seq (rounds 4) <|
  .block ([.store32 (at_ .rsi (slotOff 7)) .rdi, .movqR .rdi .xmm0] ++
    (List.range 16).flatMap fusedFinishWord)

def fusedHead (offset : Nat) (odd : Bool) : List Instr :=
  [.mov .rax (.mem (at_ .rsi 24)), .alu .add .rax (.imm (BitVec.ofNat 32 offset)),
    .mov .rdi (.mem (at_ .rsi (dstOff odd)))]

def fusedHalf (offset : Nat) (odd : Bool) : Prog isa :=
  .seq (.block (fusedHead offset odd)) fusedCore

def fusedAdvance (off inc : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .rsi off)), .alu .add .rax (.imm (BitVec.ofNat 32 inc)),
   .store (at_ .rsi off) .rax]

def fusedTail : List Instr :=
  fusedAdvance 24 128 ++ fusedAdvance 32 64 ++ fusedAdvance 40 64 ++
    ([.mov .rax (.mem (at_ .rsi 48)), .alu .sub .rax (.imm 1), .store (at_ .rsi 48) .rax] : List Instr)

def fusedBody : Prog isa :=
  .seq (fusedHalf 0 false) <| .seq (fusedHalf 64 true) (.block fusedTail)

def blockMixFused : Prog isa :=
  .seq (.block (bmPrologue ++ fusedSetup)) <|
  .seq (.loop fusedBody .ne) (.block (bmSaved.map fun (r, d) => .mov r (.mem (at_ .rsi d))))
end VG.Impl.Scrypt.X86_64
