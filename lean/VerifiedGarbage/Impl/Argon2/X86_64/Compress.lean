module

public import VerifiedGarbage.Spec.Argon2
public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Argon2 compression G on x86-64

Baseline scalar instructions. The inputs and output are 1024-byte blocks;
`rcx` points to the 4096-byte scratch allocation. `[0,1024)` holds R = X XOR Y,
`[1024,2048)` holds the permuted copy. Once the inputs have been copied,
`rdi` holds the output pointer across multiplications (which overwrite `rdx`).
The fixed-count loops save `r12` in the unused part of scratch. The four words of each GB
are loaded into `r8`–`r11` and stored back after it. The counters and memory cursors depend only on the public pointers and fixed block dimensions.
-/

@[expose] public section

namespace VG.Impl.Argon2.X86_64

open VG.X86_64

def at_ (base : Reg) (offset : Nat) : MemOp := { base, disp := offset }

def atWord (base : Reg) (plane i offset : Nat) : MemOp := at_ base (plane + 8 * (i - offset))

/-- Add with the doubled low-half product. `a` and `b` are distinct from
`rax`, `rdx` and `rsi`, which are temporaries. -/
def addMul (a b : Reg) : List Instr := [
  .mov32 .rax (.reg a), .mov32 .rsi (.reg b), .mul .rsi,
  .alu .add a (.reg b), .alu .add a (.reg .rax), .alu .add a (.reg .rax)]

/-- Half of GB, parameterized by its two rotation counts. -/
def halfGB (r1 r2 : Nat) : List Instr :=
  addMul .r8 .r9 ++
  ([.alu .xor .r11 (.reg .r8), .shift .ror .r11 r1] : List Instr) ++
  addMul .r10 .r11 ++
  ([.alu .xor .r9 (.reg .r10), .shift .ror .r9 r2] : List Instr)

/-- GB, on the four caller-saved registers r8–r11. -/
def gb : List Instr := halfGB 32 24 ++ halfGB 16 63

/-- GB on words `a,b,c,d` of the permuted scratch block. -/
def gbAt (a b c d : Nat) (offset : Nat := 0) : Prog isa :=
  .seq (.block [
    .mov .r8 (.mem (atWord .rcx 1024 a offset)),
    .mov .r9 (.mem (atWord .rcx 1024 b offset)),
    .mov .r10 (.mem (atWord .rcx 1024 c offset)),
    .mov .r11 (.mem (atWord .rcx 1024 d offset))]) <|
  .seq (.block gb) (.block [
    .store (atWord .rcx 1024 a offset) .r8,
    .store (atWord .rcx 1024 b offset) .r9,
    .store (atWord .rcx 1024 c offset) .r10,
    .store (atWord .rcx 1024 d offset) .r11])

/-- P over a row or column selected by `index`. -/
def permuteAt (index : Fin 16 → Fin 128) (offset : Nat := 0) : Prog isa :=
  let step (a b c d : Fin 16) := gbAt (index a).val (index b).val (index c).val (index d).val offset
  .seq (step 0 4 8 12) <| .seq (step 1 5 9 13) <|
  .seq (step 2 6 10 14) <| .seq (step 3 7 11 15) <|
  .seq (step 0 5 10 15) <| .seq (step 1 6 11 12) <|
  .seq (step 2 7 8 13) (step 3 4 9 14)

/-- Copy one word of X XOR Y to both scratch blocks. -/
def initWord (i : Nat) (offset : Nat := 0) : List Instr := [
  .mov .rax (.mem (atWord .rdi 0 i offset)), .alu .xor .rax (.mem (atWord .rsi 0 i offset)),
  .store (atWord .rcx 0 i offset) .rax, .store (atWord .rcx 1024 i offset) .rax]

/-- XOR the original R into one permuted word and write the output. -/
def finishWord (i : Nat) (offset : Nat := 0) : List Instr := [
  .mov .rax (.mem (atWord .rcx 1024 i offset)), .alu .xor .rax (.mem (atWord .rcx 0 i offset)),
  .store (atWord .rdi 0 i offset) .rax]

/-- A fixed count is public regardless of the data the loop transforms. -/
def counted (r : Reg) (n : Nat) (body : Prog isa) : Prog isa :=
  .seq (.block [.mov r (.imm (BitVec.ofNat 32 n))])
    (.loop (.seq body (.block [.alu .sub r (.imm 1)])) .ne)

/-- Copy eight words per iteration so the pointer updates are amortized. -/
def initLoop : Prog isa :=
  .seq (counted .r9 16 (.block ((List.range 8).flatMap (fun i => initWord i) ++
      [.alu .add .rdi (.imm 64), .alu .add .rsi (.imm 64), .alu .add .rcx (.imm 64)])))
    (.block [.alu .sub .rcx (.imm 1024)])

def finishLoop : Prog isa :=
  counted .r9 16 (.block ((List.range 8).flatMap (fun i => finishWord i) ++
    [.alu .add .rdi (.imm 64), .alu .add .rcx (.imm 64)]))

def permuteLoop (index : Fin 16 → Fin 128) (stride : Nat) : Prog isa :=
  .seq (counted .r12 8 (.seq (permuteAt index) (.block [.alu .add .rcx (.imm (BitVec.ofNat 32 stride))])))
    (.block [.alu .sub .rcx (.imm (BitVec.ofNat 32 (8 * stride)))])

def compress : Prog isa :=
  .seq initLoop <|
  .seq (.block [.mov .rdi (.reg .rdx), .store (at_ .rcx 2048) .r12]) <|
  .seq (permuteLoop (Spec.Argon2.rowIndex 0) 128) <|
  .seq (permuteLoop (Spec.Argon2.colIndex 0) 16) <|
  .seq (.block [.mov .r12 (.mem (at_ .rcx 2048))]) finishLoop

end VG.Impl.Argon2.X86_64
