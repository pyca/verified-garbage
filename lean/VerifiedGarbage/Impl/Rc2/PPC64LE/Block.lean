module

public import VerifiedGarbage.Impl.Rc2.PPC64LE.Lookup
public import VerifiedGarbage.Spec.Rc2

/-! # RC2 block encryption and decryption on PPC64LE

`vg_rc2_{en,de}crypt_block(schedule = r3, data = r4, scratch = r5)`. The
four words are kept zero-extended in `r6`–`r9`. The sixteen rounds are a
loop, in which `r5` points to the round's four key words. A mix computes
`a & b` and `c & ~a` (as `c XOR (a & c)`) from the neighbouring words, adds
them and the key word, masks the sum to 16 bits and rotates it with two
shifts. A key word at a public index is read with `lwz` at its offset (two
bytes lower and a shift for a round's last), and the sum's high bits are
discarded. A mashing round follows the rounds of two rows; a mash looks up
the key word at the secret index by a scan of the schedule (`keyLookup`).
Only volatile registers are used, and no stack: the working space is not
used.
-/

@[expose] public section

namespace VG.Impl.Rc2.PPC64LE

open VG.PPC64LE

def wordReg (i : Nat) : Reg := #[Reg.r6, .r7, .r8, .r9][i % 4]!

/-- The block at `r4`, a doubleword, into the four words. -/
def blockLoad : List Instr :=
  [.load .d .r11 .r4 0, .lsl .r6 .r11 48, .lsr .d .r6 .r6 48, .lsl .r7 .r11 32, .lsr .d .r7 .r7 48,
   .lsl .r8 .r11 16, .lsr .d .r8 .r8 48, .lsr .d .r9 .r11 48]

/-- The four words to the block at `r4`, a doubleword. -/
def blockStore : List Instr :=
  [.lsl .r11 .r7 16, .logic .or .r11 .r11 .r6, .lsl .r12 .r8 32, .logic .or .r11 .r11 .r12,
   .lsl .r12 .r9 48, .logic .or .r11 .r11 .r12, .store .d .r11 .r4 0]

/-- Key word `i` of the row at `r5` (and, but for `i = 3`, the next one above
it) into `r12`. -/
def loadKey (i : Nat) : List Instr :=
  if i < 3 then [.load .w .r12 .r5 (2 * i)] else [.load .w .r12 .r5 4, .lsr .w .r12 .r12 16]

/-- Rotate the (zero-extended) word in `r` left by `s` bits, through `r0`. -/
def rotate16 (r : Reg) (s : Nat) : List Instr :=
  [.lsl .r0 r s, .lsr .d r r (16 - s), .logic .or r r .r0] ++ mask r 16

/-- `a & b` into `r10`, `c & ~a` into `r11` (`a`, `b`, `c` the words before
`i`), and key word `i` of the round into `r12`. -/
def mixInputs (i : Nat) : List Instr :=
  ([.logic .and .r10 (wordReg (i + 3)) (wordReg (i + 2)),
    .logic .and .r11 (wordReg (i + 3)) (wordReg (i + 1)),
    .logic .xor .r11 (wordReg (i + 1)) .r11] : List Instr) ++ loadKey i

def addInputs (r : Reg) : List Instr :=
  ([.add r r .r12, .add r r .r10, .add r r .r11] : List Instr) ++ mask r 16

def subInputs (r : Reg) : List Instr :=
  ([.sub r r .r12, .sub r r .r10, .sub r r .r11] : List Instr) ++ mask r 16

def mix (i : Nat) : List Instr :=
  mixInputs i ++ addInputs (wordReg i) ++ rotate16 (wordReg i) (Spec.Rc2.rotation i)

def reverseMix (i : Nat) : List Instr :=
  rotate16 (wordReg i) (16 - Spec.Rc2.rotation i) ++ mixInputs i ++ subInputs (wordReg i)

/-- `q := 2 (w & 63)` for the word `w` before `i`. -/
def mashIndex (i : Nat) : List Instr := [.lsl .r10 (wordReg (i + 3)) 58, .lsr .d .r10 .r10 57]

def adjust (sub : Bool) (r : Reg) : List Instr :=
  [if sub then .sub r r .r11 else .add r r .r11] ++ mask r 16

def mash (direction : Spec.Rc2.Direction) (i : Nat) : Prog isa :=
  .seq (.block (mashIndex i)) (.seq keyLookup (.block (adjust (direction == .decrypt) (wordReg i))))

/-- The order of the words in a round. -/
def order (direction : Spec.Rc2.Direction) : List Nat :=
  match direction with
  | .encrypt => List.range 4
  | .decrypt => [3, 2, 1, 0]

def mashRound (direction : Spec.Rc2.Direction) : Prog isa :=
  (order direction).foldr (fun i rest => .seq (mash direction i) rest) (.block [])

def mixRound (direction : Spec.Rc2.Direction) : List Instr :=
  match direction with
  | .encrypt => (order .encrypt).flatMap mix
  | .decrypt => (order .decrypt).flatMap reverseMix

/-- The offsets of the rows of the schedule after whose rounds a mashing
round follows. -/
def mashRows (direction : Spec.Rc2.Direction) : Nat × Nat :=
  match direction with
  | .encrypt => (32, 80)
  | .decrypt => (40, 88)

/-- `r11` zero if a mashing round follows. -/
def mashTest (direction : Spec.Rc2.Direction) : List Instr :=
  [.sub .r11 .r5 .r3, .subi .r12 .r11 (mashRows direction).1, .subi .r11 .r11 (mashRows direction).2,
   .mul .r11 .r11 .r12]

/-- `r11` zero if the round was the last, and `r5` to the next round's row. -/
def nextRow (direction : Spec.Rc2.Direction) : List Instr :=
  match direction with
  | .encrypt => [.sub .r11 .r5 .r3, .subi .r11 .r11 120, .addi .r5 .r5 8]
  | .decrypt => [.sub .r11 .r5 .r3, .subi .r5 .r5 8]

def round (direction : Spec.Rc2.Direction) : Prog isa :=
  .seq (.block (mixRound direction ++ mashTest direction))
    (.seq (.ite (.zero .d .r11) (mashRound direction) (.block [])) (.block (nextRow direction)))

def rounds (direction : Spec.Rc2.Direction) : Prog isa := .loop (round direction) (.nonzero .d .r11)

/-- `r5` to the first round's row. -/
def firstRow (direction : Spec.Rc2.Direction) : List Instr :=
  [.addi .r5 .r3 (match direction with | .encrypt => 0 | .decrypt => 120)]

def blockCode (direction : Spec.Rc2.Direction) : Prog isa :=
  .seq (.block (blockLoad ++ firstRow direction)) (.seq (rounds direction) (.block blockStore))

def encryptBlock : Prog isa := blockCode .encrypt
def decryptBlock : Prog isa := blockCode .decrypt

end VG.Impl.Rc2.PPC64LE
