module
public import VerifiedGarbage.Impl.Bignum.X86_64


/-! Keep the doubling and diagonal-addition carries live across square words. -/

@[expose] public section

namespace VG.Impl.Bignum.X86_64.AdxSquareGrouped
open VG VG.X86_64 VG.Impl.Bignum.X86_64

def word (dst addend : Reg) : List Instr :=
  [.adcx dst (.reg dst), .adox dst (.reg addend)]

def injectCarry : List Instr :=
  [.alu .add .rcx (.reg .r15), .alu .adc .rax (.imm 0)]

def addPair : List Instr := word .r11 .rcx ++ word .r12 .rax

def initialPair : List Instr :=
  ([.mulx .rax .rcx (.reg .rdx)] : List Instr) ++ injectCarry ++
  ([.alu32 .xor .rsi (.reg .rsi)] : List Instr) ++ addPair

def pair : List Instr :=
  ([.mulx .rax .rcx (.reg .rdx)] : List Instr) ++ word .r11 .rcx ++ word .r12 .rax

def close : List Instr :=
  [.mov32 .r15 (.imm 0), .adcx .r15 (.reg .rsi), .adox .r15 (.reg .rsi)]

/-- `[r9 + 4 r14 + d]`: input word `i` (and up) for `r14 = 2 i`. -/
def half9 (d : Int := 0) : MemOp := { base := .r9, index := some .r14, scale := 4, disp := d }

def head (k : Nat) : List Instr :=
  [.mov .rdx (.mem (half9 ((8*k : Nat) : Int))),
   .mov .r11 (.mem (ix .r8 .r14 ((16*k : Nat) : Int))),
   .mov .r12 (.mem (ix .r8 .r14 ((16*k+8 : Nat) : Int)))]

def store (k : Nat) : List Instr :=
  [.store (ix .r8 .r14 ((16*k : Nat) : Int)) .r11, .store (ix .r8 .r14 ((16*k+8 : Nat) : Int)) .r12]

def step (k : Nat) (core : List Instr) : Prog isa :=
  .seq (.block (head k)) (.seq (.block core) (.block (store k)))

def group : Prog isa := seqs [step 0 initialPair, step 1 pair, step 2 pair, step 3 pair,
  .block (close ++ ([.alu .add .r14 (.imm 8), .alu .cmp .r14 (.reg .r10)] : List Instr))]

def diagonal : Prog isa :=
  .seq (.block [.alu32 .xor .r15 (.reg .r15), .alu32 .xor .r14 (.reg .r14)])
    (.loop group .ne)

/-- Eight words a group: half as many closes of the two carry chains, whose
carry feeds the next group's first word. -/
def group8 : Prog isa := seqs [step 0 initialPair, step 1 pair, step 2 pair, step 3 pair,
  step 4 pair, step 5 pair, step 6 pair, step 7 pair,
  .block (close ++ ([.alu .add .r14 (.imm 16), .alu .cmp .r14 (.reg .r10)] : List Instr))]

def diagonal8 : Prog isa :=
  .seq (.block [.alu32 .xor .r15 (.reg .r15), .alu32 .xor .r14 (.reg .r14)])
    (.loop group8 .ne)

end VG.Impl.Bignum.X86_64.AdxSquareGrouped
