module

public import VerifiedGarbage.Impl.Idea.Key
public import VerifiedGarbage.Impl.Words.RISCV64.Word64

/-!
# IDEA on RISC-V

The algorithm of the PPC64LE implementation (`Impl/Idea/PPC64LE.lean`) but
for the key schedule, with `t2` holding the mask `0xffff` and `t0`, `t1`
⊙'s working registers. The model faults on misaligned accesses and the
contracts state no alignment for the key, the schedules or the data, so all
of them are read and written a byte at a time.

## ⊙ without branches

`mulCode d x` computes `d := x ⊙ t1` on the low 16 bits of each, using only
`t0` and `t1` besides: each operand `x` becomes `((x - 1) & 0xffff) + 1`, its
residue in `1 … 2¹⁶` (0 stands for 2¹⁶); `mul` (whose timing does not
depend on its operands; see `TCB/RISCV64/Isa.lean`) gives the product
`p ≤ 2³²`; and since `2¹⁶ ≡ -1`, `p ≡ lo - hi` modulo 2¹⁶ + 1 for
`lo = p & 0xffff`, `hi = p >> 16`, which the code corrects to `0 … 2¹⁶` by
adding `2¹⁶ + 1` times the sign bit of the 64-bit difference: no branch,
no division.

## `vg_idea_expand_key` (`key = a0`, `schedule = a1`)

The key, as a 128-bit big-endian number (`Spec.Idea.keyValue`), is loaded
into `a2` (its high half) and `a3` (`loadBE64`). Subkey `8j + i` is the
16-bit window at bit `16 (7 - i)` of the key rotated left by `25 j` bits,
which lies in one of the two halves: it is shifted down into `t0` and
stored, low byte first. Between groups of eight subkeys the pair is rotated
left by 25 bits (`rotate`, through `t0` and `t1`).

## `vg_idea_invert_key` (`schedule = a0`, `inverse = a1`)

Each decryption subkey is a copy, the negation or the ⊙-inverse of an
encryption subkey (`invOp`), computed in `t1` and stored. The inverse of
`a` (`a3`) is `a ^ (2¹⁶ - 1)`: fifteen iterations of `t := (t ⊙ t) ⊙ a`
from `t = a` (`a4`), a loop with a public count (`a2`). It is an internal
function (`inverseFn`), called for each of the eighteen inverses, and the
return address of `vg_idea_invert_key` waits in `a5` meanwhile.

## A block (`schedule = a0`, `block = a1`)

`cryptFn`, the internal function `vg_idea_crypt_block` that ECB and the modes
(`Impl/Idea/RISCV64/Modes.lean`) call, replaces the block with its
encryption. The block is loaded into `a3`–`a6` (one 16-bit word each, a byte
at a time), run through the eight rounds and the output transformation, and
stored; `t5` holds a round's `t₀`. A subkey is read with two byte loads
(`loadKey`, through `t3`). The rounds are a loop, counted by `t4`, which
moves `a0` on by a round's six subkeys; the output transformation then finds
its four at `a0`, which is moved back at the end.

## `vg_idea_ecb` (`schedule = a0`, `data = a1`, `n = a2`)

A call for each block; `a2` counts the blocks left, and the return address
waits in `a7`, which the block's code does not write.

Only temporaries and argument registers are used, and no stack. The only
branches are on `n` and the loop counts.
-/

@[expose] public section

namespace VG.Impl.Idea.RISCV64

open VG.RISCV64 VG.Impl.Idea

/-- `d := s` (`addi d, s, 0`). -/
def mov (d s : Reg) : Instr := .addi d s 0

/-! ## ⊙ -/

/-- `d := x ⊙ t1` (low 16 bits of each; the result zero-extended),
clobbering `t0` and `t1`, with the mask `0xffff` in `t2`. -/
def mulCode (d x : Reg) : List Instr := [
  .addi .t0 x (-1), .logic .and .t0 .t0 .t2, .addi .t0 .t0 1,
  .addi .t1 .t1 (-1), .logic .and .t1 .t1 .t2, .addi .t1 .t1 1,
  .mul .t0 .t0 .t1,
  .logic .and .t1 .t0 .t2, .shift .srl .d .t0 .t0 16,
  .sub .t1 .t1 .t0,
  .shift .srl .d .t0 .t1 63,
  .add .t1 .t1 .t0, .shift .sll .d .t0 .t0 16, .add .t1 .t1 .t0,
  .logic .and d .t1 .t2]

/-- `t2 := 0xffff` (`lui` of `0x10000`, less one). -/
def setMask : List Instr := [.lui .t2 16, .addi .t2 .t2 (-1)]

/-- Subkey `k` of the schedule at `a0` into `r`, zero-extended: its two
bytes, little-endian (through `t3`). -/
def loadKey (r : Reg) (k : Nat) : List Instr :=
  [.load .b r .a0 (2 * k), .load .b .t3 .a0 (2 * k + 1), .shift .sll .d .t3 .t3 8,
   .logic .or r r .t3]

/-- The low 16 bits of `r` to subkey `k` of the schedule at `a1`, low byte
first, clobbering `r`. -/
def storeKey (r : Reg) (k : Nat) : List Instr :=
  [.store .b r .a1 (2 * k), .shift .srl .d r r 8, .store .b r .a1 (2 * k + 1)]

/-! ## Key expansion -/

/-- The half (`a2`, the high one, or `a3`) holding subkey `8j + i`'s window. -/
def half (i : Nat) : Reg := if i < 4 then .a2 else .a3

/-- Subkey `8j + i`, from its window at bit `16 (3 - i % 4)` of its half. -/
def expandSub (j i : Nat) : List Instr :=
  .shift .srl .d .t0 (half i) (16 * (3 - i % 4)) :: storeKey .t0 (8 * j + i)

/-- `a2 a3 := (a2 a3) rotated left by 25 bits` (through `t0`, `t1`). -/
def rotate : List Instr :=
  [.shift .srl .d .t0 .a2 39, .shift .srl .d .t1 .a3 39,
   .shift .sll .d .a2 .a2 25, .shift .sll .d .a3 .a3 25,
   .logic .or .a2 .a2 .t1, .logic .or .a3 .a3 .t0]

/-- The subkeys `8j … min (8j + 7) 51`. -/
def expandGroup (j : Nat) : List Instr :=
  (List.range (if j < 6 then 8 else 4)).flatMap (expandSub j)

def expandKey : Prog isa :=
  .block (Impl.Words.RISCV64.loadBE64 .a2 .t0 .a0 0 ++ Impl.Words.RISCV64.loadBE64 .a3 .t0 .a0 8 ++
    expandGroup 0 ++ (List.range 6).flatMap fun j => rotate ++ expandGroup (j + 1))

/-! ## Inversion -/

/-- `t := (t ⊙ t) ⊙ a` with `t = a4`, `a = a3`, and the count in `a2`. -/
def invStep : List Instr :=
  ([mov .t1 .a4] : List Instr) ++ mulCode .a4 .a4 ++
  ([mov .t1 .a3] : List Instr) ++ mulCode .a4 .a4 ++
  ([.addi .a2 .a2 (-1)] : List Instr)

/-- The code of `vg_idea_inverse`: the ⊙-inverse of `a3` into `t1`,
zero-extended, and the mask into `t2`. -/
def inverseFn : Prog isa :=
  .seq (.block (setMask ++ ([mov .a4 .a3, .li .a2 15] : List Instr)))
    (.seq (.loop (.block invStep) (.nonzero .a2)) (.block [mov .t1 .a4]))

/-- The internal function's name. -/
def inverseName : String := "vg_idea_inverse"

/-- Decryption subkey `n` into `t1`, zero-extended. -/
def invWord (n : Nat) : Prog isa :=
  match invOp n with
  | (.copy, k) => .block (loadKey .t1 k)
  | (.neg, k) => .block (loadKey .a3 k ++
      ([.li .t1 0, .sub .t1 .t1 .a3, .logic .and .t1 .t1 .t2] : List Instr))
  | (.inv, k) => .seq (.block (loadKey .a3 k)) (.call inverseName inverseFn)

def invertKey : Prog isa :=
  .seq (.block (mov .a5 .ra :: setMask))
    (.seq ((List.range 52).foldr (fun n rest => .seq (invWord n) (.seq (.block (storeKey .t1 n)) rest))
      (.block [])) (.block [mov .ra .a5]))

/-! ## A block -/

/-- `r := r ⊙ subkey k`. -/
def mulKey (r : Reg) (k : Nat) : List Instr := loadKey .t1 k ++ mulCode r r

/-- `r := r ⊞ subkey k`, zero-extended. -/
def addKey (r : Reg) (k : Nat) : List Instr :=
  loadKey .t1 k ++ ([.add r r .t1, .logic .and r r .t2] : List Instr)

/-- A round, with the six subkeys at `a0`, on `a3`–`a6`. -/
def round : List Instr :=
  mulKey .a3 0 ++ mulKey .a6 3 ++ addKey .a4 1 ++ addKey .a5 2 ++
  ([.logic .xor .t0 .a3 .a5] : List Instr) ++ loadKey .t1 4 ++ mulCode .t5 .t0 ++
  ([.logic .xor .t0 .a4 .a6, .add .t0 .t0 .t5] : List Instr) ++ loadKey .t1 5 ++ mulCode .t1 .t0 ++
  ([.add .t5 .t5 .t1, .logic .and .t5 .t5 .t2,
   .logic .xor .a3 .a3 .t1, .logic .xor .t0 .a4 .t5, .logic .xor .a4 .a5 .t1, mov .a5 .t0,
   .logic .xor .a6 .a6 .t5] : List Instr)

/-- Word `k` of the block at `a1` into `r`, big-endian (through `t3`). -/
def loadWord (r : Reg) (k : Nat) : List Instr :=
  [.load .b r .a1 (2 * k), .shift .sll .d r r 8, .load .b .t3 .a1 (2 * k + 1), .logic .or r r .t3]

/-- The block at `a1` into `a3`–`a6`, one big-endian word each. -/
def load : List Instr :=
  loadWord .a3 0 ++ loadWord .a4 1 ++ loadWord .a5 2 ++ loadWord .a6 3

/-- The output transformation (the four subkeys at `a0`), with the middle words
exchanged back: `a5` gets `X₃ ⊞ Z₄₉`, `a4` `X₂ ⊞ Z₅₀`. -/
def output : List Instr :=
  mulKey .a3 0 ++ mulKey .a6 3 ++ addKey .a5 1 ++ addKey .a4 2

/-- The word in `r` to word `k` of the block at `a1`, big-endian (through `t3`). -/
def storeWord (r : Reg) (k : Nat) : List Instr :=
  [.store .b r .a1 (2 * k + 1), .shift .srl .d .t3 r 8, .store .b .t3 .a1 (2 * k)]

/-- `a3, a5, a4, a6` (Y₁ … Y₄) to the block at `a1`. -/
def store : List Instr :=
  storeWord .a3 0 ++ storeWord .a5 1 ++ storeWord .a4 2 ++ storeWord .a6 3

/-- The eight rounds, counted by `t4`, each moving `a0` on to the next one's
subkeys. -/
def rounds : Prog isa :=
  .loop (.block (round ++ ([.addi .a0 .a0 12, .addi .t4 .t4 (-1)] : List Instr))) (.nonzero .t4)

/-- The block at `a1` encrypted in place, with the mask in `t2`. -/
def cryptBlock : Prog isa :=
  .seq (.block (load ++ ([.li .t4 8] : List Instr)))
    (.seq rounds (.block (output ++ store ++ ([.addi .a0 .a0 (-96)] : List Instr))))

/-- The code of `vg_idea_crypt_block`. -/
def cryptFn : Prog isa := .seq (.block setMask) cryptBlock

/-- The internal function's name. -/
def cryptName : String := "vg_idea_crypt_block"

/-! ## ECB -/

def ecb : Prog isa :=
  .seq (.block [mov .a7 .ra])
    (.seq (.ite (.zero .a2) (.block [])
      (.loop (.seq (.call cryptName cryptFn) (.block [.addi .a1 .a1 8, .addi .a2 .a2 (-1)]))
        (.nonzero .a2)))
      (.block [mov .ra .a7]))

end VG.Impl.Idea.RISCV64
