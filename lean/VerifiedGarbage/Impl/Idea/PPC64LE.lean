module

public import VerifiedGarbage.TCB.PPC64LE.Isa
public import VerifiedGarbage.Impl.Idea.Key

/-!
# IDEA on PPC64LE

The same algorithms as on x86-64 (`Impl/Idea/X86_64.lean`), with `r0`
holding the mask `0xffff` and `r11`, `r12` ⊙'s working registers.

## ⊙ without branches

`mulCode` computes `r12 := r11 ⊙ r12` on the low 16 bits of each, using
only `r11` and `r12`: each operand `x` becomes `((x - 1) & 0xffff) + 1`, its
residue in `1 … 2¹⁶` (0 stands for 2¹⁶); `mulld` (whose timing does not
depend on its operands; see `TCB/PPC64LE/Isa.lean`) gives the product
`p ≤ 2³²`; and since `2¹⁶ ≡ -1`, `p ≡ lo - hi` modulo 2¹⁶ + 1 for
`lo = p & 0xffff`, `hi = p >> 16`, which the code corrects to `0 … 2¹⁶` by
adding `2¹⁶ + 1` times the sign bit of the 64-bit difference: no branch,
no division.

## `vg_idea_expand_key` (`key = r3`, `schedule = r4`)

The key, as a 128-bit big-endian number (`Spec.Idea.keyValue`), is loaded
into `r5` (its high half) and `r6`: `swapBytes` and `swapHalves` reverse the
bytes of a doubleword. The next eight subkeys are the number's eight 16-bit
windows, from the highest: each half has the four of a doubleword of the
schedule, in the reverse order, which `swapHalves` turns round (into `r10`).
Between groups of eight the number is rotated left by 25 bits (`rotate`).
All of this is rotations and selections between two registers with a mask
(`select`; the masks are in `r7`–`r9`), through `r11` and `r12`.

## `vg_idea_invert_key` (`schedule = r3`, `inverse = r4`)

Each decryption subkey is a copy, the negation or the ⊙-inverse of an
encryption subkey (`invOp`), computed in `r12`. The inverse of `a` (`r6`) is
`a ^ (2¹⁶ - 1)`: fifteen iterations of `t := (t ⊙ t) ⊙ a` from `t = a`
(`r7`), a loop with a public count (`r5`). It is an internal function
(`inverseFn`), called for each of the eighteen inverses, and the return
address of `vg_idea_invert_key` waits in `r10` meanwhile. Four subkeys are
assembled in `r8` and stored.

## A block (`schedule = r3`, `block = r4`)

`cryptFn`, the internal function `vg_idea_crypt_block` that ECB and the modes
(`Impl/Idea/PPC64LE/Modes.lean`) call, replaces the block with its
encryption. The block is loaded into `r6`–`r9` (one 16-bit word each, a byte
at a time), run through the eight rounds and the output transformation, and
stored; `r10` holds a round's `t₀`. Subkeys are read with 32-bit loads at
their own offsets, of which the code uses the low 16 bits (the last, with a
load two bytes before it, shifted). The rounds are a loop, counted by `r5`,
which moves `r3` on by a round's six subkeys; the output transformation then
finds its four at `r3`, which is moved back at the end.

## `vg_idea_ecb` (`schedule = r3`, `data = r4`, `n = r5`)

A call for each block. The return address waits in `r30` and the count of
blocks left is in `r31`, each saved in a frame, since the block's code writes
every volatile register but its arguments.

The only branches are on `n` and the loop counts.
-/

@[expose] public section

namespace VG.Impl.Idea.PPC64LE

open VG.PPC64LE VG.Impl.Idea

/-! ## ⊙ -/

/-- `r12 := r11 ⊙ r12` (low 16 bits of each; the result zero-extended),
clobbering `r11`, with the mask `0xffff` in `r0`. -/
def mulCode : List Instr := [
  .subi .r11 .r11 1, .logic .and .r11 .r11 .r0, .addi .r11 .r11 1,
  .subi .r12 .r12 1, .logic .and .r12 .r12 .r0, .addi .r12 .r12 1,
  .mul .r11 .r11 .r12,
  .logic .and .r12 .r11 .r0, .lsr .d .r11 .r11 16,
  .sub .r12 .r12 .r11,
  .lsr .d .r11 .r12 63,
  .add .r12 .r12 .r11, .lsl .r11 .r11 16, .add .r12 .r12 .r11,
  .logic .and .r12 .r12 .r0]

/-- `r0 := 0xffff`. -/
def setMask : List Instr := [.li .r0 0, .ori .r0 .r0 0xffff]

/-! ## Key expansion -/

/-- `d := v` for a 64-bit constant: the high word with `lis` and `ori`,
shifted up by `sldi`, then the low word with `oris` and `ori`. -/
def movImm64 (d : Reg) (v : BitVec 64) : List Instr :=
  [.lis d (v.extractLsb' 48 16), .ori d d (v.extractLsb' 32 16), .lsl d d 32,
   .oris d d (v.extractLsb' 16 16), .ori d d (v.extractLsb' 0 16)]

/-- `d := (r11 & m) | (r12 & ~m)`, clobbering `r11`. -/
def select (d m : Reg) : List Instr :=
  [.logic .xor .r11 .r11 .r12, .logic .and .r11 .r11 m, .logic .xor d .r12 .r11]

/-- `d := n` with the bytes of each halfword exchanged (the mask in `r7`). -/
def swapBytes (d n : Reg) : List Instr :=
  ([.rotr .d .r11 n 8, .rotr .d .r12 n 56] : List Instr) ++ select d .r7

/-- `d := n` with its four halfwords in the reverse order (the mask in `r8`). -/
def swapHalves (d n : Reg) : List Instr :=
  ([.rotr .d .r11 n 48, .rotr .d .r12 n 16] : List Instr) ++ select d .r8

/-- The masks, and the key's halves into `r5` and `r6`. -/
def loadHalves : List Instr :=
  movImm64 .r7 0x00ff00ff00ff00ff ++ movImm64 .r8 0x0000ffff0000ffff ++
  ([.lis .r9 0x1ff, .ori .r9 .r9 0xffff, .load .d .r5 .r3 0, .load .d .r6 .r3 8] : List Instr) ++
  swapBytes .r5 .r5 ++ swapHalves .r5 .r5 ++ swapBytes .r6 .r6 ++ swapHalves .r6 .r6

/-- `r5 r6 := (r5 r6) rotated left by 25 bits`: each half rotated, and their
low 25 bits exchanged (the mask in `r9`). -/
def rotate : List Instr :=
  [.rotr .d .r5 .r5 39, .rotr .d .r6 .r6 39, .logic .xor .r11 .r5 .r6, .logic .and .r11 .r11 .r9,
   .logic .xor .r5 .r5 .r11, .logic .xor .r6 .r6 .r11]

/-- Schedule doubleword `q`, from the half `r`, stored. -/
def expandWord (r : Reg) (q : Nat) : List Instr :=
  swapHalves .r10 r ++ ([.store .d .r10 .r4 (8 * q)] : List Instr)

/-- The code of `vg_idea_expand_key`. -/
def expandCode : List Instr :=
  loadHalves ++ (List.range 6).flatMap (fun j =>
    expandWord .r5 (2 * j) ++ expandWord .r6 (2 * j + 1) ++ rotate) ++ expandWord .r5 12

def expandKey : Prog isa := .block expandCode

/-! ## Inversion -/

/-- Encryption subkey `k` into the low 16 bits of `r` (above them, other
bits): a 32-bit load at its offset, or, for the last, at 100 and a shift. -/
def loadKey (r : Reg) (k : Nat) : List Instr :=
  if k ≤ 50 then [.load .w r .r3 (2 * k)] else [.load .w r .r3 100, .lsr .d r r 16]

/-- `r := r` (`or r, s, s`). -/
def mov (d s : Reg) : Instr := .logic .or d s s

/-- `t := (t ⊙ t) ⊙ a` with `t = r7`, `a = r6`, and the count in `r5`. -/
def invStep : List Instr :=
  ([mov .r11 .r7, mov .r12 .r7] : List Instr) ++ mulCode ++
  ([mov .r11 .r12, mov .r12 .r6] : List Instr) ++ mulCode ++
  ([mov .r7 .r12, .subi .r5 .r5 1] : List Instr)

/-- The code of `vg_idea_inverse`: the ⊙-inverse of `r6` into `r12`,
zero-extended, and the mask into `r0`. -/
def inverseFn : Prog isa :=
  .seq (.block (setMask ++ ([mov .r7 .r6, .li .r5 15] : List Instr)))
    (.seq (.loop (.block invStep) (.nonzero .d .r5)) (.block [mov .r12 .r7]))

/-- The internal function's name. -/
def inverseName : String := "vg_idea_inverse"

/-- Decryption subkey `n` into `r12`, zero-extended. -/
def invWord (n : Nat) : Prog isa :=
  match invOp n with
  | (.copy, k) => .block (loadKey .r12 k ++ ([.logic .and .r12 .r12 .r0] : List Instr))
  | (.neg, k) => .block (loadKey .r9 k ++
      ([.li .r12 0, .sub .r12 .r12 .r9, .logic .and .r12 .r12 .r0] : List Instr))
  | (.inv, k) => .seq (.block (loadKey .r6 k)) (.call inverseName inverseFn)

/-- Decryption subkey `n` into its place in `r8`. -/
def invPlace (n : Nat) : List Instr :=
  if n % 4 = 0 then [mov .r8 .r12]
  else [.lsl .r12 .r12 (16 * (n % 4)), .logic .or .r8 .r8 .r12]

/-- Decryption subkeys `4q … 4q + 3`, stored. -/
def invQuad (q : Nat) : Prog isa :=
  (List.range 4).foldr (fun i rest => .seq (invWord (4 * q + i)) (.seq (.block (invPlace (4 * q + i))) rest))
    (.block [.store .d .r8 .r4 (8 * q)])

def invertKey : Prog isa :=
  .seq (.block (.mflr .r10 :: setMask))
    (.seq ((List.range 13).foldr (fun q rest => .seq (invQuad q) rest) (.block [])) (.block [.mtlr .r10]))

/-! ## A block -/

/-- `r := r ⊙ subkey` (the 32-bit word at offset `d` from `r3`). -/
def mulKey (r : Reg) (d : Nat) : List Instr :=
  ([mov .r11 r, .load .w .r12 .r3 d] : List Instr) ++ mulCode ++ ([mov r .r12] : List Instr)

/-- `r := r ⊞ subkey` (the 32-bit word at offset `d` from `r3`), zero-extended. -/
def addKey (r : Reg) (d : Nat) : List Instr :=
  [.load .w .r12 .r3 d, .add r r .r12, .logic .and r r .r0]

/-- A round, with the six subkeys at `r3`, on `r6`–`r9`. -/
def round : List Instr :=
  mulKey .r6 0 ++ mulKey .r9 6 ++ addKey .r7 2 ++ addKey .r8 4 ++
  ([.logic .xor .r11 .r6 .r8, .load .w .r12 .r3 8] : List Instr) ++
  mulCode ++
  ([mov .r10 .r12, .logic .xor .r11 .r7 .r9, .add .r11 .r11 .r10,
   .load .w .r12 .r3 10] : List Instr) ++
  mulCode ++
  ([.add .r10 .r10 .r12, .logic .and .r10 .r10 .r0,
   .logic .xor .r6 .r6 .r12, .logic .xor .r8 .r8 .r12,
   .logic .xor .r7 .r7 .r10, .logic .xor .r9 .r9 .r10,
   mov .r11 .r7, mov .r7 .r8, mov .r8 .r11] : List Instr)

/-- Word `k` of the block at `r4` into `r`, big-endian (through `r11`). -/
def loadWord (r : Reg) (k : Nat) : List Instr :=
  [.lbz r .r4 (2 * k), .lsl r r 8, .lbz .r11 .r4 (2 * k + 1), .logic .or r r .r11]

/-- The block at `r4` into `r6`–`r9`, one big-endian word each. -/
def load : List Instr :=
  loadWord .r6 0 ++ loadWord .r7 1 ++ loadWord .r8 2 ++ loadWord .r9 3

/-- The output transformation (the four subkeys at `r3`), with the middle words
exchanged back: `r8` gets `X₃ ⊞ Z₄₉`, `r7` `X₂ ⊞ Z₅₀`. -/
def output : List Instr :=
  mulKey .r6 0 ++
  ([mov .r11 .r9, .load .w .r12 .r3 4, .lsr .d .r12 .r12 16] : List Instr) ++ mulCode ++
  ([mov .r9 .r12] : List Instr) ++ addKey .r8 2 ++ addKey .r7 4

/-- The word in `r` to word `k` of the block at `r4`, big-endian (through `r11`). -/
def storeWord (r : Reg) (k : Nat) : List Instr :=
  [.stb r .r4 (2 * k + 1), .lsr .d .r11 r 8, .stb .r11 .r4 (2 * k)]

/-- `r6, r8, r7, r9` (Y₁ … Y₄) to the block at `r4`. -/
def store : List Instr :=
  storeWord .r6 0 ++ storeWord .r8 1 ++ storeWord .r7 2 ++ storeWord .r9 3

/-- The eight rounds, counted by `r5`, each moving `r3` on to the next one's
subkeys. -/
def rounds : Prog isa :=
  .loop (.block (round ++ ([.addi .r3 .r3 12, .subi .r5 .r5 1] : List Instr))) (.nonzero .d .r5)

/-- The block at `r4` encrypted in place, with the mask in `r0`. -/
def cryptBlock : Prog isa :=
  .seq (.block (load ++ ([.li .r5 8] : List Instr)))
    (.seq rounds (.block (output ++ store ++ ([.subi .r3 .r3 96] : List Instr))))

/-- The code of `vg_idea_crypt_block`. -/
def cryptFn : Prog isa := .seq (.block setMask) cryptBlock

/-- The internal function's name. -/
def cryptName : String := "vg_idea_crypt_block"

/-! ## ECB -/

/-- The blocks, one at least, counted by `r31`, with the return address in `r30`. -/
def ecbBlocks : Prog isa :=
  .seq (.block [.mflr .r30, mov .r31 .r5])
    (.seq (.loop (.seq (.call cryptName cryptFn) (.block [.addi .r4 .r4 8, .subi .r31 .r31 1])) (.nonzero .d .r31))
      (.block [.mtlr .r30]))

def ecb : Prog isa :=
  .ite (.zero .d .r5) (.block []) (.frame (.push .r30) (.frame (.push .r31) ecbBlocks (.pop .r31)) (.pop .r30))

end VG.Impl.Idea.PPC64LE
