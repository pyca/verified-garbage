module

public import VerifiedGarbage.Impl.Sha3.PPC64LE.X2

/-!
# SLH-DSA on PPC64LE: four SHAKE256 hashes, as two pairs

`thash4(in = r3, stride = r4, len = r5, out = r6, work = r7)` computes
`SHAKE256(Mₖ, 8n)` of four messages of the same length, `Mₖ` the `len` bytes
at `in + k·stride`, to the `n` bytes at `out + k·stride`, for `k` from 0 to
3: every `F`, `H`, `PRF` and `T_ℓ` of the SHAKE parameter sets is one lane of
it. This is the interface of the AArch64 `thash4`
(`Impl/SlhDsa/AArch64/Thash4.lean`) in the ELFv2 ABI's registers: `len` is a
positive multiple of 8, and so is `n` (16, 24 or 32), which the code is
built for; each lane is `PK.seed ‖ ADRS ‖ M` and its output goes over the
start of `M` (`out = in + n + 32`), from the lanes' addresses (the code does
not read `r6`); every message is read before any output is written.

The four Keccak states are two pairs of the two-way permutation
`vg_keccak_f1600_x2` (`Impl/Sha3/PPC64LE/X2.lean`): states 0 and 1
interleaved in `work[0..400)` and states 2 and 3 in `work[400..800)`, lane
`j` of state `k` at byte `400·⌊k/2⌋ + 16 j + 8 (k mod 2)`
(`Proof/Sha3/X2Contract.lean`, `stateX2At`). `work[800..928)` is the
permutation's working space, and `work[928..1008)` the callee-saved
registers the code uses and its return address (`saved`), which it restores
at the end, `r21` last.

It keeps its variables in callee-saved registers that the permutation
never writes (it saves and restores `r14`–`r20` in its working space, which
a constant-time analysis would see as secret on return): `r21` = `work`,
`r22`–`r25` = the lanes' addresses (`in + k·stride`), `r26` = the position
in the messages, `r27` = the bytes left, `r28` = the row's address
(`work + 16 j`), `r29` = the rows left in the block. It zeroes the states, then XORs the messages into them a doubleword of each at a time,
permuting them after the 17th row of each block (136 bytes, SHAKE256's
rate); then XORs SHAKE's suffix `0x1f` into the next row and `0x80` into the
last byte of row 16, permutes the states, and copies the first `n` bytes of
each to its output. Its temporaries are `r9`–`r12` and `r0`.

The only branches are on `r29` and `r27`, and every address is a register
that depends only on the pointers, `stride`, `len` and the position, plus
an immediate, so only the pointers, `stride` and `len` can affect timing.

`thash2` is the same code with the first pair of states alone: it hashes
lanes 0 and 1, with one call of the two-way permutation per block, for the
hashes of verification whose other lanes no one reads (`thash1`). It zeroes
the pair's 400 bytes, XORs only messages 0 and 1, and writes only their
outputs.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Thash4

open VG.PPC64LE

/-- The offsets in `work`: the second pair of states, the permutation's
working space, and the saved registers. -/
def oPair1 : Nat := 400
def oX2 : Nat := 800
def oSave : Nat := 928

/-- The size of `work`. -/
def workLen : Nat := 1024

/-- `mr d, n` (as `addi d, n, 0`). -/
def mov (d n : Reg) : Instr := .addi d n 0

/-- The lanes' registers: lane `k`'s address. -/
def lanePtr (k : Nat) : Reg := [Reg.r22, .r23, .r24, .r25].getD k .r22

/-- The callee-saved registers the code uses, and their slots in `work`. -/
def saved : List (Reg × Nat) :=
  [(.r21, oSave), (.r22, oSave + 8), (.r23, oSave + 16), (.r24, oSave + 24), (.r25, oSave + 32),
    (.r26, oSave + 40), (.r27, oSave + 48), (.r28, oSave + 56), (.r29, oSave + 64)]

/-- Where the return address waits. -/
def oLr : Nat := oSave + 72

/-- Save the return address (first, as the function was entered) and them,
with `work` in `r7`. -/
def save : List Instr := [.mflr .r0, .store .d .r0 .r7 oLr] ++ saved.map (fun (r, d) => .store .d r .r7 d)

/-- Restore them from `work` in `r21` (`r21`, the base, last), and the
return address. -/
def restore : List Instr :=
  [.load .d .r0 .r21 oLr, .mtlr .r0] ++
    (saved.filter (·.1 != .r21)).map (fun (r, d) => .load .d r .r21 d) ++ [.load .d .r21 .r21 oSave]

/-- The states zeroed: 100 stores of the zeroed `r9`. -/
def zero : List Instr := .li .r9 0 :: (List.range 100).map fun i => .store .d .r9 .r21 (8 * i)

/-- Save the registers, keep the arguments, zero the states, and start at
position 0 and row 0, with 17 rows left in the block. -/
def pro : List Instr :=
  save ++ [mov .r21 .r7, mov .r22 .r3, .add .r23 .r22 .r4, .add .r24 .r23 .r4, .add .r25 .r24 .r4,
    .li .r26 0, mov .r27 .r5, mov .r28 .r21, .li .r29 17] ++ zero

/-- The next doublewords of messages `2p` and `2p + 1` XORed into pair `p`
of the row. -/
def xorPair (p : Nat) : List Instr :=
  [.add .r9 (lanePtr (2 * p)) .r26, .load .d .r9 .r9 0, .add .r10 (lanePtr (2 * p + 1)) .r26,
    .load .d .r10 .r10 0, .load .d .r11 .r28 (oPair1 * p), .load .d .r12 .r28 (oPair1 * p + 8),
    .logic .xor .r11 .r11 .r9, .logic .xor .r12 .r12 .r10, .store .d .r11 .r28 (oPair1 * p),
    .store .d .r12 .r28 (oPair1 * p + 8)]

/-- A row: a doubleword of each message XORed into it; advance the position
and the row, and count the bytes and the rows left. -/
def row : List Instr :=
  xorPair 0 ++ xorPair 1 ++ [.addi .r26 .r26 8, .addi .r28 .r28 16, .subi .r27 .r27 8, .subi .r29 .r29 1]

/-- A call of the two-way permutation on the pair at `work + o`. -/
def permAt (o : Nat) : Prog isa :=
  .seq (.block [.addi .r3 .r21 o, .addi .r4 .r21 oX2])
    (.call Impl.Sha3.PPC64LE.X2.name Impl.Sha3.PPC64LE.X2.code)

/-- The four states permuted: the two-way permutation on each pair. -/
def perm : Prog isa := .seq (permAt 0) (permAt oPair1)

/-- Permute the states, and start the next block at row 0. -/
def permuteKeep : Prog isa := .seq perm (.block [mov .r28 .r21, .li .r29 17])

/-- The loop's body: a row, and the permutation if it completed the block. -/
def body : Prog isa := .seq (.block row) (.ite (.zero .d .r29) permuteKeep (.block []))

/-- The padding: `0x1f` XORed into each lane of the row, and `0x80` into the
last byte of each lane of row 16. -/
def pad : List Instr :=
  .li .r10 0x1f :: ([0, 8, oPair1, oPair1 + 8].flatMap fun o =>
    [.load .d .r9 .r28 o, .logic .xor .r9 .r9 .r10, .store .d .r9 .r28 o]) ++
  .li .r10 0x80 :: .lsl .r10 .r10 56 :: ([256, 264, oPair1 + 256, oPair1 + 264].flatMap fun o =>
    [.load .d .r9 .r21 o, .logic .xor .r9 .r9 .r10, .store .d .r9 .r21 o])

/-- The first `n` bytes (`n / 8` lanes) of the states of pair `p` to their
outputs, at `n + 32` in their lanes. -/
def extractPair (n p : Nat) : List Instr :=
  (List.range (n / 8)).flatMap fun i =>
    [.load .d .r9 .r21 (oPair1 * p + 16 * i), .load .d .r10 .r21 (oPair1 * p + 16 * i + 8),
      .store .d .r9 (lanePtr (2 * p)) (n + 32 + 8 * i), .store .d .r10 (lanePtr (2 * p + 1)) (n + 32 + 8 * i)]

/-- The outputs. -/
def extract (n : Nat) : List Instr := extractPair n 0 ++ extractPair n 1

/-- `thash4` for outputs of `n` bytes. -/
def thash4 (n : Nat) : Prog isa :=
  .seq (.block pro)
    (.seq (.loop body (.nonzero .d .r27))
      (.seq (.block pad) (.seq perm (.block (extract n ++ restore)))))

/-! ## `thash2`: the first pair alone -/

/-- The first pair's state zeroed: 50 stores of the zeroed `r9`. -/
def zero2 : List Instr := .li .r9 0 :: (List.range 50).map fun i => .store .d .r9 .r21 (8 * i)

/-- `pro`, zeroing the first pair alone. -/
def pro2 : List Instr :=
  save ++ [mov .r21 .r7, mov .r22 .r3, .add .r23 .r22 .r4, .add .r24 .r23 .r4, .add .r25 .r24 .r4,
    .li .r26 0, mov .r27 .r5, mov .r28 .r21, .li .r29 17] ++ zero2

/-- A row of messages 0 and 1. -/
def row2 : List Instr :=
  xorPair 0 ++ [.addi .r26 .r26 8, .addi .r28 .r28 16, .subi .r27 .r27 8, .subi .r29 .r29 1]

/-- Permute the first pair, and start the next block at row 0. -/
def permuteKeep2 : Prog isa := .seq (permAt 0) (.block [mov .r28 .r21, .li .r29 17])

/-- The loop's body for the first pair. -/
def body2 : Prog isa := .seq (.block row2) (.ite (.zero .d .r29) permuteKeep2 (.block []))

/-- The padding of the first pair. -/
def pad2 : List Instr :=
  .li .r10 0x1f :: ([0, 8].flatMap fun o =>
    [.load .d .r9 .r28 o, .logic .xor .r9 .r9 .r10, .store .d .r9 .r28 o]) ++
  .li .r10 0x80 :: .lsl .r10 .r10 56 :: ([256, 264].flatMap fun o =>
    [.load .d .r9 .r21 o, .logic .xor .r9 .r9 .r10, .store .d .r9 .r21 o])

/-- `thash2` for outputs of `n` bytes: lanes 0 and 1 of `thash4`. -/
def thash2 (n : Nat) : Prog isa :=
  .seq (.block pro2)
    (.seq (.loop body2 (.nonzero .d .r27))
      (.seq (.block pad2) (.seq (permAt 0) (.block (extractPair n 0 ++ restore)))))

end VG.Impl.SlhDsa.PPC64LE.Thash4
