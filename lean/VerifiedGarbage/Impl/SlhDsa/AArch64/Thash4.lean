module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4Block
public import VerifiedGarbage.Impl.Sha3.AArch64.Scalar.Core
public import VerifiedGarbage.Impl.Sha3.AArch64.Neon.X2

/-!
# SLH-DSA on AArch64: four SHAKE256 hashes

`thash4(in = x0, stride = x1, len = x2, out = x3, work = x4)` computes
`SHAKE256(Mₖ, 8n)` of four messages of the same length, `Mₖ` the `len` bytes
at `in + k·stride`, to the `n` bytes at `out + k·stride`, for `k` from 0 to
3: every `F`, `H`, `PRF` and `T_ℓ` of the SHAKE parameter sets is one lane of
it. `len` is a positive multiple of 8, and so is `n` (16, 24 or 32), which
the code is built for. Each lane is `PK.seed ‖ ADRS ‖ M` and its output goes
over the start of `M`: `out` is `in + n + 32`, and the code writes the
outputs there, from the lanes' addresses (it does not read `x3`). Every
message is read before any output is written. This is the interface of the
x86-64 `thash4` (`Impl/SlhDsa/X86_64/Thash4.lean`), in AAPCS64's registers.

With FEAT_SHA3 on non-Apple CPUs and outputs of 16 or 32 bytes, messages of one
or two hashes (`M` of `n` or `2n` bytes) take a way of their own, which keeps the
states in registers (`Thash4Block.lean`).

For the others, the Keccak states are interleaved in pairs, in `work[0..400)`
and `work[400..800)`, each of which the two-state permutation permutes.
Verification can request just the first pair (`two`), leaving the remaining
outputs unspecified. `work[800..928)` is scratch and `work[928..936)` holds the
saved return address.

The code around the permutations is the same for each of them, so it is in
functions they share: `start`, `absorb`, `finish n`. Between them
the variables are in callee-saved registers, which the permutation keeps:
`x19` = `work`, `x20`–`x23` = the lanes' addresses (`in + k·stride`), `x24` =
the position in the messages, `x25` = the bytes left, and after `absorb`
`x27` = the rows left in the block. `start` saves its caller's values of them
in `work[936..1008)` (`saved`), and `finish` restores them, `x19` last; the
return address is in `work[928..936)` meanwhile. `start` also zeroes the
states (with `v16`, the only vector register the code writes). `absorb` XORs
the messages into them a word of each at a time, up to the 17th row of a
block (136 bytes, SHAKE256's rate; `x26` is the row's address, `work + 16 j`);
if the messages end before it, it XORs SHAKE's suffix `0x1f` into the next row
and `0x80` into the last byte of row 16, and that block is the last (`x27` is
not 0). A permutation follows each block. `finish` copies the first `n` bytes
of each state to its output.

The only branches are on `x27`, `x25`, `x9` (one of the two) and what `len` is (`cbz`/`cbnz`), and every address
is a register that depends only on the pointers, `stride`, `len` and the
position, plus an immediate, so only the pointers, `stride` and `len` can
affect timing.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Thash4

open VG.AArch64

/-- The offsets in `work`: the second pair of states, the permutation's
working space, the return address, and the saved registers. -/
def oPair1 : Nat := 400
def oX2 : Nat := 800
def oRet : Nat := 928
def oSave : Nat := 936

/-- The size of `work`. -/
def workLen : Nat := 1024

/-- `mov d, n` (as `add d, n, #0`). -/
def mov (d n : Reg) : Instr := .addImm .x d n 0

/-- The lanes' registers: lane `k`'s address. -/
def lanePtr (k : Nat) : Reg := [Reg.x20, .x21, .x22, .x23].getD k .x20

/-- The callee-saved registers the code uses, and their slots in `work`. -/
def saved : List (Reg × Nat) :=
  [(.x19, oSave), (.x20, oSave + 8), (.x21, oSave + 16), (.x22, oSave + 24), (.x23, oSave + 32),
    (.x24, oSave + 40), (.x25, oSave + 48), (.x26, oSave + 56), (.x27, oSave + 64)]

/-- Save them, with `work` in `x4`. -/
def save : List Instr := saved.map fun (r, d) => .str .x r .x4 d

/-- Restore them from `work` in `x19` (`x19`, the base, last). -/
def restore : List Instr :=
  (saved.filter (·.1 != .x19)).map (fun (r, d) => .ldr .x r .x19 d) ++ [.ldr .x .x19 .x19 oSave]

/-- The states zeroed: 25 paired stores of the zeroed `v16`. -/
def zero : List Instr := .vop (.movi0 .v16) :: (List.range 25).map fun i => .stpq .v16 .v16 .x19 (32 * i)

/-- Save the registers, keep the arguments, zero the states, and start at
position 0. -/
def pro : List Instr :=
  save ++ [mov .x19 .x4, mov .x20 .x0, .add .x .x21 .x20 .x1, .add .x .x22 .x21 .x1, .add .x .x23 .x22 .x1,
    .movz .x .x24 0 0, mov .x25 .x2] ++ zero

/-- The two lanes of pair `p`: their next words XORed into the row. -/
def xorPair (p : Nat) : List Instr :=
  [.add .x .x9 (lanePtr (2 * p)) .x24, .ldr .x .x9 .x9 0, .add .x .x10 (lanePtr (2 * p + 1)) .x24,
    .ldr .x .x10 .x10 0, .ldp .x11 .x12 .x26 (oPair1 * p), .logic .eor .x .x11 .x11 .x9, .logic .eor .x .x12 .x12 .x10,
    .stp .x11 .x12 .x26 (oPair1 * p)]

def row : List Instr :=
  xorPair 0 ++ xorPair 1 ++
    [.addImm .x .x24 .x24 8, .addImm .x .x26 .x26 16, .subImm .x .x25 .x25 8, .subImm .x .x27 .x27 1]

/-- Another row, unless it completed the block or the messages. -/
def step : Prog isa :=
  .seq (.block row) (.ite (.zero .x .x27) (.block [.movz .x .x9 0 0]) (.block [mov .x9 .x25]))

/-- The arguments of the permutation of pair `p`. -/
def permArgs (p : Nat) : List Instr :=
  [.addImm .x .x1 .x19 (oX2 / 2), .addImm .x .x1 .x1 (oX2 / 2), .addImm .x .x0 .x19 (oPair1 * p)]

/-- The permutation of the pair in `x0`, with its working space in `x1`. -/
def permute (sha3 apple : Bool) : Prog isa :=
  .call (Impl.Sha3.AArch64.Neon.X2.name sha3 apple) (Impl.Sha3.AArch64.Neon.X2.code sha3 apple)

/-- Permute the states, the first pair's arguments in place. -/
def perm (sha3 apple : Bool) (two : Bool := false) : Prog isa :=
  if two then permute sha3 apple
  else .seq (permute sha3 apple) (.seq (.block (permArgs 1)) (permute sha3 apple))

/-- Byte offset of word `i` in state `k`. -/
def laneOff (i k : Nat) : Nat := oPair1 * (k / 2) + 16 * i + 8 * (k % 2)

/-- XOR the suffix into the current row and the final padding bit into row 16. -/
def pad : List Instr :=
  .movz .x .x10 0x1f 0 :: ((List.range 4).flatMap fun k =>
    [.ldr .x .x9 .x26 (laneOff 0 k), .logic .eor .x .x9 .x9 .x10, .str .x .x9 .x26 (laneOff 0 k)]) ++
  .movz .x .x10 0x8000 3 :: ((List.range 4).flatMap fun k =>
    [.ldr .x .x9 .x19 (laneOff 16 k), .logic .eor .x .x9 .x9 .x10, .str .x .x9 .x19 (laneOff 16 k)])

/-- The next block of the messages, padded if they end in it, and the
arguments of the first pair's permutation. -/
def absorb : Prog isa :=
  .seq (.block [mov .x26 .x19, .movz .x .x27 17 0])
    (.seq (.ite (.zero .x .x25) (.block []) (.loop step (.nonzero .x .x9)))
      (.seq (.ite (.zero .x .x27) (.block []) (.block pad)) (.block (permArgs 0))))

/-- A block and its permutation. -/
def body (sha3 apple : Bool) (two : Bool := false) : Prog isa :=
  .seq (.call "vg_slhdsa_shake_thash_absorb" absorb) (perm sha3 apple two)

def extractPair (n p : Nat) : List Instr :=
  (List.range (n / 8)).flatMap fun i =>
    [.ldp .x9 .x10 .x19 (oPair1 * p + 16 * i),
      .str .x .x9 (lanePtr (2 * p)) (n + 32 + 8 * i), .str .x .x10 (lanePtr (2 * p + 1)) (n + 32 + 8 * i)]

def extract (n : Nat) : List Instr := extractPair n 0 ++ extractPair n 1

/-- The outputs, and the caller's registers, with `work` in `x9` for the return address. -/
def finish (n : Nat) : List Instr := extract n ++ mov .x9 .x19 :: restore

/-- `n` output bytes of each requested state, for messages of any length. -/
def general (n : Nat) (sha3 apple : Bool) (two : Bool := false) : Prog isa :=
  .seq (.block [.str .x .x30 .x4 oRet])
    (.seq (.call "vg_slhdsa_shake_thash_start" (.block pro))
      (.seq (.loop (body sha3 apple two) (.zero .x .x27))
        (.seq (.call s!"vg_slhdsa_shake_thash_finish_n{n}" (.block (finish n))) (.block [.ldr .x .x30 .x9 oRet]))))

/-- Whether messages of one block take the way that keeps the states in registers. -/
def oneBlock (n : Nat) (sha3 apple two : Bool) : Bool := sha3 && !apple && !two && n % 16 == 0

/-- `n` output bytes of each requested state. -/
def thash4 (n : Nat) (sha3 apple : Bool) (two : Bool := false) : Prog isa :=
  if oneBlock n sha3 apple two then .seq (.block (Thash4Block.pick n)) (.ite (.zero .x .x14) (Thash4Block.code n) (general n sha3 apple))
  else general n sha3 apple two

end VG.Impl.SlhDsa.AArch64.Thash4
