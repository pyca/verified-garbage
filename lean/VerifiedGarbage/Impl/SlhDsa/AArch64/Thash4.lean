module

public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3Call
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

The first two Keccak states are interleaved in `work[0..400)`. With
FEAT_SHA3 on non-Apple CPUs, the four-output path puts the remaining two
states in contiguous 200-byte slots starting at 400 and 600. It calls
`vg_keccak_f1600_x3_sha3` for states 0–2 and `vg_keccak_f1600` for state 3.
The three-state routine overlaps a scalar permutation with a SIMD pair.
The other paths interleave states 2 and 3 in `work[400..800)` and use the
two-state permutation for each requested pair. Verification can request
just the first pair (`two`), leaving the remaining outputs unspecified.
All paths reserve `work[800..928)` for scratch and `work[928..936)` for
the saved return address.

It keeps its variables in callee-saved registers, which the permutation
keeps: `x19` = `work`, `x20`–`x23` = the lanes' addresses (`in + k·stride`),
`x24` = the position in the messages, `x25` = the bytes left, `x26` = the
row's address (`work + 16 j`), `x27` = the rows left in the block. It saves
its caller's values of them in `work[936..1008)` (`saved`) and restores them
at the end, `x19` last. It zeroes the states (with `v16`, the only vector
register it writes), then XORs the messages into them a word of each at a
time, permuting them after the 17th row of each block (136 bytes,
SHAKE256's rate); then XORs SHAKE's suffix `0x1f` into the next row and
`0x80` into the last byte of row 16, permutes the states, and copies the
first `n` bytes of each to its output.

The only branches are on `x27` and `x25` (`cbz`/`cbnz`), and every address
is a register that depends only on the pointers, `stride`, `len` and the
position, plus an immediate, so only the pointers, `stride` and `len` can
affect timing.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Thash4

open VG.AArch64

/-- The offsets in `work`: the second pair of states, the permutation's
working space (and the return address after it), and the saved registers. -/
def oPair1 : Nat := 400
def oX2 : Nat := 800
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
position 0 and row 0, with 17 rows left in the block. -/
def pro : List Instr :=
  save ++ [mov .x19 .x4, mov .x20 .x0, .add .x .x21 .x20 .x1, .add .x .x22 .x21 .x1, .add .x .x23 .x22 .x1,
    .movz .x .x24 0 0, mov .x25 .x2, mov .x26 .x19, .movz .x .x27 17 0] ++ zero

/-- Only the non-Apple SHA3 four-state path uses three states in parallel. -/
def hybrid (sha3 apple two : Bool) : Bool := sha3 && !apple && !two

/-- For the three-way permutation the last two states occupy consecutive
200-byte regions. The first two remain interleaved. -/
def separate (hy : Bool) (p : Nat) : Bool := hy && p == 1

def pitch (hy : Bool) (p : Nat) : Nat := if separate hy p then 8 else 16
def gap (hy : Bool) (p : Nat) : Nat := if separate hy p then 200 else 8
def rowBase (hy : Bool) (p : Nat) : Reg := if separate hy p then .x13 else .x26

/-- For contiguous states the row offset is half the interleaved offset in `x26`. -/
def rowPtr (hy : Bool) : List Instr :=
  if hy then [.sub .x .x13 .x26 .x19, .lsr .x .x13 .x13 1, .add .x .x13 .x19 .x13] else []

def load2 (d e b : Reg) (off dist : Nat) : List Instr :=
  if dist = 8 then [.ldp d e b off] else [.ldr .x d b off, .ldr .x e b (off + dist)]

def store2 (b : Reg) (off dist : Nat) : List Instr :=
  if dist = 8 then [.stp .x11 .x12 b off] else [.str .x .x11 b off, .str .x .x12 b (off + dist)]

def xorPair (hy : Bool) (p : Nat) : List Instr :=
  [.add .x .x9 (lanePtr (2 * p)) .x24, .ldr .x .x9 .x9 0, .add .x .x10 (lanePtr (2 * p + 1)) .x24,
    .ldr .x .x10 .x10 0] ++ load2 .x11 .x12 (rowBase hy p) (oPair1 * p) (gap hy p) ++
    [.logic .eor .x .x11 .x11 .x9, .logic .eor .x .x12 .x12 .x10] ++ store2 (rowBase hy p) (oPair1 * p) (gap hy p)

def row (hy : Bool) : List Instr :=
  rowPtr hy ++ xorPair hy 0 ++ xorPair hy 1 ++
    [.addImm .x .x24 .x24 8, .addImm .x .x26 .x26 16, .subImm .x .x25 .x25 8, .subImm .x .x27 .x27 1]

def lastState : Prog isa :=
  .seq (.block [.str .x .x30 .x19 928, .addImm .x .x0 .x19 600])
    (.seq (.call "vg_keccak_f1600" Impl.Sha3.AArch64.Scalar.permute) (.block [.ldr .x .x30 .x19 928]))

def permThree : Prog isa := .seq (Impl.Sha3.AArch64.Hybrid.X3.call true .x19 400 800) lastState

def permPairs (sha3 apple two : Bool) : Prog isa :=
  .seq (Impl.Sha3.AArch64.Neon.X2.call sha3 .x19 .x19 oX2 false apple)
    (if two then .block [] else .seq (.block [.addImm .x .x9 .x19 oPair1])
      (Impl.Sha3.AArch64.Neon.X2.call sha3 .x9 .x19 oX2 false apple))

def perm (sha3 apple : Bool) (two : Bool := false) : Prog isa :=
  if hybrid sha3 apple two then permThree else permPairs sha3 apple two

/-- Permute the states, and start the next block at row 0. -/
def permuteKeep (sha3 apple : Bool) (two : Bool := false) : Prog isa :=
  .seq (perm sha3 apple two) (.block [mov .x26 .x19, .movz .x .x27 17 0])

/-- The loop's body: a row, and the permutation if it completed the block. -/
def body (sha3 apple : Bool) (two : Bool := false) : Prog isa :=
  .seq (.block (row (hybrid sha3 apple two))) (.ite (.zero .x .x27) (permuteKeep sha3 apple two) (.block []))

/-- Byte offset of word `i` in state `k`. -/
def laneOff (hy : Bool) (i k : Nat) : Nat :=
  oPair1 * (k / 2) + pitch hy (k / 2) * i + gap hy (k / 2) * (k % 2)

/-- XOR the suffix into the current row and the final padding bit into row 16. -/
def pad (hy : Bool) : List Instr :=
  rowPtr hy ++ (.movz .x .x10 0x1f 0 :: ((List.range 4).flatMap fun k =>
    let b := rowBase hy (k / 2)
    let o := laneOff hy 0 k
    [.ldr .x .x9 b o, .logic .eor .x .x9 .x9 .x10, .str .x .x9 b o]) ++
  .movz .x .x10 0x8000 3 :: ((List.range 4).flatMap fun k =>
    let o := laneOff hy 16 k
    [.ldr .x .x9 .x19 o, .logic .eor .x .x9 .x9 .x10, .str .x .x9 .x19 o]))

def extractPair (hy : Bool) (n p : Nat) : List Instr :=
  (List.range (n / 8)).flatMap fun i =>
    load2 .x9 .x10 .x19 (oPair1 * p + pitch hy p * i) (gap hy p) ++
    [.str .x .x9 (lanePtr (2 * p)) (n + 32 + 8 * i), .str .x .x10 (lanePtr (2 * p + 1)) (n + 32 + 8 * i)]

def extract (hy : Bool) (n : Nat) : List Instr := extractPair hy n 0 ++ extractPair hy n 1

/-- Compute `n` output bytes for each requested state. -/
def thash4 (n : Nat) (sha3 apple : Bool) (two : Bool := false) : Prog isa :=
  .seq (.block pro)
    (.seq (.loop (body sha3 apple two) (.nonzero .x .x25))
      (.seq (.block (pad (hybrid sha3 apple two))) (.seq (perm sha3 apple two) (.block (extract (hybrid sha3 apple two) n ++ restore)))))

end VG.Impl.SlhDsa.AArch64.Thash4
