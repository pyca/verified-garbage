module

public import VerifiedGarbage.Impl.Rc2.X86_64.Sse2KeyLookup

/-! # RC2 block encryption and decryption on baseline x86-64 -/

@[expose] public section

namespace VG.Impl.Rc2.X86_64

open VG.X86_64

/-- Four 16-bit state words, zero-extended in callee-saved registers. -/
def wordReg (i : Nat) : Reg := #[Reg.r12, .r13, .r14, .r15][i % 4]!

def blockSave : List Instr :=
  (List.range 4).map fun i => .store (memOp .rdx (8 * i)) (wordReg i)

def blockRestore : List Instr :=
  (List.range 4).map fun i => .mov (wordReg i) (.mem (memOp .rdx (8 * i)))

def unpackWord (i : Nat) : List Instr :=
  [rr (wordReg i) .rax] ++
    (if i = 0 then [] else [.shift .shr (wordReg i) (16 * i)]) ++
    ([.alu .and (wordReg i) (.imm 65535)] : List Instr)

def blockLoad : List Instr :=
  ([.mov .rax (.mem (memOp .rsi 0))] : List Instr) ++ (List.range 4).flatMap unpackWord

/-- Rotate a zero-extended 16-bit word left by `s` (1–15), with `rax` as
temporary. A 64-bit rotate implements the left shift because the input's
upper 48 bits are zero. -/
def rotate16 (r : Reg) (s : Nat) : List Instr :=
  [rr .rax r, .shift .shr .rax (16 - s), .shift .ror r (64 - s),
   .alu .or r (.reg .rax), .alu .and r (.imm 65535)]

/-- The composite word in `r10`, and word `i` of the round's row of the
key schedule in `r8`. -/
def mixInputs (i : Nat) : List Instr :=
  [rr .r10 (wordReg (i + 3)), .alu .and .r10 (.reg (wordReg (i + 2))),
   rr .r11 (wordReg (i + 3)), .alu .xor .r11 (.imm (-1)),
   .alu .and .r11 (.reg (wordReg (i + 1))), .alu .add .r10 (.reg .r11)] ++ loadKey i

def mix (i : Nat) : List Instr :=
  mixInputs i ++
    ([.alu .add (wordReg i) (.reg .r8), .alu .add (wordReg i) (.reg .r10),
      .alu .and (wordReg i) (.imm 65535)] : List Instr) ++
    rotate16 (wordReg i) (Spec.Rc2.rotation i)

def reverseMix (i : Nat) : List Instr :=
  rotate16 (wordReg i) (16 - Spec.Rc2.rotation i) ++ mixInputs i ++
    ([.alu .sub (wordReg i) (.reg .r8), .alu .sub (wordReg i) (.reg .r10),
     .alu .and (wordReg i) (.imm 65535)] : List Instr)

def mash (direction : Spec.Rc2.Direction) (i : Nat) : List Instr :=
  [rr .rax (wordReg (i + 3))] ++ Sse2.keyLookup ++
    ([.alu (if direction = .encrypt then .add else .sub) (wordReg i) (.reg .rax),
     .alu .and (wordReg i) (.imm 65535)] : List Instr)

/-- The order of the words in a round. -/
def order : Spec.Rc2.Direction → List Nat
  | .encrypt => [0, 1, 2, 3]
  | .decrypt => [3, 2, 1, 0]

/-- A mixing round, with the round's four key words at `rcx`; then `rcx` to
the next round's, and the zero flag clear if the low bit of `r9` is set (a
mashing round follows), which moves out. -/
def mixRound (d : Spec.Rc2.Direction) : List Instr :=
  (match d with
    | .encrypt => (order d).flatMap mix ++ ([.alu .add .rcx (.imm 8)] : List Instr)
    | .decrypt => (order d).flatMap reverseMix ++ ([.alu .sub .rcx (.imm 8)] : List Instr)) ++
  [rr .rax .r9, .shift .shr .r9 1, .alu .and .rax (.imm 1)]

/-- A round; then the zero flag set if it was the last (`r9` is 1). -/
def round (d : Spec.Rc2.Direction) : Prog isa :=
  .seq (.block (mixRound d))
    (.seq (.ite .ne (.block ((order d).flatMap (mash d))) (.block []))
      (.block [.alu .cmp .r9 (.imm 1)]))

/-- The rounds a mashing round follows, the fifth and the eleventh, a bit
each, and a 1 above the last round's. -/
def mashBits : Nat := 0x10410

def roundSetup : Spec.Rc2.Direction → List Instr
  | .encrypt => [rr .rcx .rdi, imm .r9 mashBits]
  | .decrypt => [rr .rcx .rdi, .alu .add .rcx (.imm 120), imm .r9 mashBits]

def packWord (i : Nat) : List Instr :=
  [rr .rcx (wordReg i), .shift .ror .rcx (64 - 16 * i), .alu .or .rax (.reg .rcx)]

def blockStore : List Instr :=
  [rr .rax (wordReg 0)] ++ [1, 2, 3].flatMap packWord ++ ([.store (memOp .rsi 0) .rax] : List Instr)

def blockCode (d : Spec.Rc2.Direction) : Prog isa :=
  .seq (.block (blockSave ++ blockLoad ++ roundSetup d))
    (.seq (.loop (round d) .ne) (.block (blockStore ++ blockRestore)))

def encryptBlock : Prog isa := blockCode .encrypt
def decryptBlock : Prog isa := blockCode .decrypt

end VG.Impl.Rc2.X86_64
