module

public import VerifiedGarbage.Impl.Mont.X86

/-! Eight words per carry-chain iteration, with scalar iterations for the tail. -/

@[expose] public section
namespace VG.Impl.Rsa.X86.Chain
open VG VG.X86 VG.Impl.Mont.X86

def word (op : AluOp) (d : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .ebp d)), .alu op .eax (.mem (at_ .ebx d)),
   .store (at_ .edi d) .eax]

def chunk (op : AluOp) (k : Nat) : List Instr :=
  [.alu .add .ecx (.reg .ecx)] ++ (List.range k).flatMap (fun j => word op (4*j)) ++
  [.alu .sbb .ecx (.reg .ecx), .alu .add .ebp (.imm (BitVec.ofNat 32 (4*k))),
   .alu .add .ebx (.imm (BitVec.ofNat 32 (4*k))),
   .alu .add .edi (.imm (BitVec.ofNat 32 (4*k))),
   .alu .sub .edx (.imm (BitVec.ofNat 32 (4*k)))]

def loop (op : AluOp) : Prog isa :=
  .loop (.seq (.block [.alu .cmp .edx (.imm 32)])
    (.seq (.ite .ae (.block (chunk op 8)) (.block (chunk op 1)))
      (.block [.alu .cmp .edx (.imm 0)]))) .ne

/-- The internal function that runs `loop op`. -/
def name : AluOp → String
  | .sbb => "vg_rsa_chain_sbb"
  | _ => "vg_rsa_chain_adc"

/-- `loop op` as a call of the internal function `name op`. -/
def call (op : AluOp) : Prog isa := .call (name op) (loop op)

/-! ### The carry in the output's next word

The same loop with `a` at `ebx` and `b` at `ecx`, and the carry, as a mask,
in the word of the output that the next chunk writes first: the loop stores
it there (`eax` zero, before the first chunk, then each chunk's mask when
another follows), and each chunk loads it into `eax` for its carry flag. The
last chunk's mask goes to `ecx`. It needs neither `ebp` nor `esi`. -/

def wordS (op : AluOp) (d : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .ebx d)), .alu op .eax (.mem (at_ .ecx d)),
   .store (at_ .edi d) .eax]

def chunkS (op : AluOp) (k : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .edi 0)), .alu .add .eax (.reg .eax)] ++
  (List.range k).flatMap (fun j => wordS op (4*j)) ++
  [.alu .sbb .eax (.reg .eax), .alu .add .ebx (.imm (BitVec.ofNat 32 (4*k))),
   .alu .add .ecx (.imm (BitVec.ofNat 32 (4*k))),
   .alu .add .edi (.imm (BitVec.ofNat 32 (4*k))),
   .alu .sub .edx (.imm (BitVec.ofNat 32 (4*k)))]

def bodyS (op : AluOp) : Prog isa :=
  .loop (.seq (.block [.alu .cmp .edx (.imm 32)])
    (.seq (.ite .ae (.block (chunkS op 8)) (.block (chunkS op 1)))
      (.seq (.block [.alu .cmp .edx (.imm 0)])
        (.ite .ne (.block [.store (at_ .edi 0) .eax]) (.block []))))) .ne

def loopS (op : AluOp) : Prog isa :=
  .seq (.block [.store (at_ .edi 0) .eax]) (.seq (bodyS op) (.block [.mov .ecx (.reg .eax)]))

/-- The internal function that runs `loopS op`. -/
def nameS : AluOp → String
  | .sbb => "vg_rsa_chain_sbb_s"
  | _ => "vg_rsa_chain_adc_s"

/-- `loopS op` as a call of the internal function `nameS op`. -/
def callS (op : AluOp) : Prog isa := .call (nameS op) (loopS op)

end VG.Impl.Rsa.X86.Chain
