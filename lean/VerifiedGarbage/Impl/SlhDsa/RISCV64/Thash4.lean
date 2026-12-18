module

public import VerifiedGarbage.Impl.Sha3.RISCV64

/-!
# SLH-DSA on RISC-V: one or four SHAKE256 hashes

`thash(in = a0, stride = a1, len = a2, out = a3, work = a4)` of `L` lanes
(`L` 1 or 4: `thash4`, `thash1`) computes `SHAKE256(Mₖ, 8n)` of `L`
messages of the same length, `Mₖ` the `len` bytes at `in + k·stride`, to the
`n` bytes at `out + k·stride`, for `k` from 0 to `L - 1`: every `F`, `H`,
`PRF` and `T_ℓ` of the SHAKE parameter sets is one lane of it. `len` is a positive multiple of 8, and so is `n` (16, 24 or 32), which
the code is built for; `in`, `stride` and `work` are multiples of 8. Each
lane is `PK.seed ‖ ADRS ‖ M` and its output goes over the start of `M`:
`out` is `in + n + 32`, and the code writes the outputs there, from the
lanes' addresses (it does not read `a3`). Every message is read before any
output is written. This is the interface of the AArch64 `thash4`
(`Impl/SlhDsa/AArch64/Thash4.lean`), in the psABI's registers.

The Keccak states are separate, state `k` at `work[200k, 200k + 200)`,
and each is permuted by the single-state permutation `vg_keccak_f1600`
(`Impl/Sha3/RISCV64.lean`), with `work[800, 1312)` as its scratch space
(which it does not use) and its frame on the stack (608 bytes). So a row
(lane `j` of every state) is the four doublewords at `8 j + 200 k`.

It keeps its variables in callee-saved registers, which the permutation
keeps: `s2` = `work`, `s3`–`s6` = the lanes' addresses (`in + k·stride`),
`s7` = the position in the messages, `s8` = the bytes left, `s9` = the
row's address (`work + 8 j`), `s10` = the rows left in the block (not `s0`
and `s1`, which the permutation saves and restores through memory). It saves
its caller's values of them, and the return address, which each call
replaces, in `work[1312, 1392)` (`saved`) and restores them at the end, `s2`
last. It zeroes the states, then XORs the messages into them a doubleword
of each at a time, permuting them after the 17th row of each block (136
bytes, SHAKE256's rate); then XORs SHAKE's suffix `0x1f` into the next row
and `0x80` into the last byte of row 16, permutes the states, and copies the
first `n` bytes of each to its output.

The only branches are on `s10` and `s8`, and every address is a register
that depends only on the pointers, `stride`, `len` and the position, plus an
immediate, so only the pointers, `stride` and `len` can affect timing.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Thash4

open VG.RISCV64

/-- The offsets in `work`: the permutation's scratch space and the saved
registers. -/
def oScr : Nat := 800
def oSave : Nat := 1312

/-- The size of `work`. -/
def workLen : Nat := 1408

/-- `mv d, n` (`addi d, n, 0`). -/
def mov (d n : Reg) : Instr := .addi d n 0

/-- The lanes' registers: lane `k`'s address. -/
def lanePtr (k : Nat) : Reg := [Reg.s3, .s4, .s5, .s6].getD k .s3

/-- The registers the code uses that the caller keeps, and their slots in
`work`. -/
def saved : List (Reg × Nat) :=
  [(.s2, oSave), (.s3, oSave + 8), (.s4, oSave + 16), (.s5, oSave + 24), (.s6, oSave + 32),
    (.s7, oSave + 40), (.s8, oSave + 48), (.s9, oSave + 56), (.s10, oSave + 64), (.ra, oSave + 72)]

/-- Save them, with `work` in `a4`. -/
def save : List Instr := saved.map fun (r, d) => .store .d r .a4 d

/-- Restore them from `work` in `s2` (`s2`, the base, last). -/
def restore : List Instr :=
  (saved.filter (·.1 != .s2)).map (fun (r, d) => .load .d r .s2 d) ++ [.load .d .s2 .s2 oSave]

variable (L : Nat)

/-- The `L` states zeroed: `25 L` stores of the zeroed `t0`. -/
def zero : List Instr := .li .t0 0 :: (List.range (25 * L)).map fun i => .store .d .t0 .s2 (8 * i)

/-- The lanes' addresses: lane 0's is `in`, each next one `stride` further. -/
def lanes : List Instr :=
  mov .s3 .a0 :: (List.range (L - 1)).map fun k => .add (lanePtr (k + 1)) (lanePtr k) .a1

/-- Save the registers, keep the arguments, zero the states, and start at
position 0 and row 0, with 17 rows left in the block. -/
def pro : List Instr :=
  save ++ [mov .s2 .a4] ++ lanes L ++ [.li .s7 0, mov .s8 .a2, mov .s9 .s2, .li .s10 17] ++ zero L

/-- The next doubleword of message `k` XORed into lane `j` of state `k`. -/
def xorLane (k : Nat) : List Instr :=
  [.add .t0 (lanePtr k) .s7, .load .d .t0 .t0 0, .load .d .t1 .s9 (200 * k), .logic .xor .t1 .t1 .t0,
    .store .d .t1 .s9 (200 * k)]

/-- A row: a doubleword of each message XORed into it; advance the position
and the row, and count the bytes and the rows left. -/
def row : List Instr :=
  (List.range L).flatMap xorLane ++
    [.addi .s7 .s7 8, .addi .s9 .s9 8, .addi .s8 .s8 (-8), .addi .s10 .s10 (-1)]

/-- State `k` permuted. -/
def permK (k : Nat) : Prog isa :=
  .seq (.block [.addi .a0 .s2 (200 * k), .addi .a1 .s2 oScr])
    (.call "vg_keccak_f1600" Impl.Sha3.RISCV64.permute)

/-- The states `k` to `L - 1` permuted. -/
def permFrom : Nat → Nat → Prog isa
  | 0, _ => .block []
  | 1, k => permK k
  | r + 2, k => .seq (permK k) (permFrom (r + 1) (k + 1))

/-- The `L` states permuted. -/
def perm : Prog isa := permFrom L 0

/-- Permute the states, and start the next block at row 0. -/
def permuteKeep : Prog isa := .seq (perm L) (.block [mov .s9 .s2, .li .s10 17])

/-- The loop's body: a row, and the permutation if it completed the block. -/
def body : Prog isa := .seq (.block (row L)) (.ite (.zero .s10) (permuteKeep L) (.block []))

/-- The padding: `0x1f` XORed into each lane of the row, and `0x80` into the
last byte of lane 16 of each state. -/
def pad : List Instr :=
  .li .t1 0x1f :: ((List.range L).flatMap fun k =>
    [.load .d .t0 .s9 (200 * k), .logic .xor .t0 .t0 .t1, .store .d .t0 .s9 (200 * k)]) ++
  [.li .t1 1, .shift .sll .d .t1 .t1 63] ++ ((List.range L).flatMap fun k =>
    [.load .d .t0 .s2 (200 * k + 128), .logic .xor .t0 .t0 .t1, .store .d .t0 .s2 (200 * k + 128)])

/-- The first `n` bytes (`n / 8` lanes) of state `k` to its output, at
`n + 32` in its lane. -/
def extractK (n k : Nat) : List Instr :=
  (List.range (n / 8)).flatMap fun i =>
    [.load .d .t0 .s2 (200 * k + 8 * i), .store .d .t0 (lanePtr k) (n + 32 + 8 * i)]

/-- The outputs. -/
def extract (n : Nat) : List Instr := (List.range L).flatMap (extractK n)

/-- `thash` of `L` lanes (1 or 4) for outputs of `n` bytes. -/
def thash (n : Nat) : Prog isa :=
  .seq (.block (pro L))
    (.seq (.loop (body L) (.nonzero .s8))
      (.seq (.block (pad L)) (.seq (perm L) (.block (extract L n ++ restore)))))

end VG.Impl.SlhDsa.RISCV64.Thash4
