module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Layout
public import VerifiedGarbage.Impl.Sha3.Arm.Stream
public import VerifiedGarbage.Impl.Sha3.Arm.Out

/-!
# SLH-DSA on ARMv7: four SHAKE256 hashes, one after the other

`thash4(in = r0, stride = r1, len = r2, count = r3)`, with `work` in `r4`,
computes `SHAKE256(Mₖ, 8n)` of `count` (1 to 4) messages of the same length,
`Mₖ` the `len` bytes at `in + k·stride`, to the `n` bytes at
`in + k·stride + n + 32`, for `k` below `count`: every `F`, `H`, `PRF` and
`T_ℓ` of the SHAKE parameter sets is one lane of it. `len` is a positive multiple of 8, and so is `n` (16, 24
or 32), which the code is built for. Each lane is `PK.seed ‖ ADRS ‖ M` and
its output goes over the start of `M`, at `n + 32`. Each lane's message is
read before its output is written, and the lanes do not overlap. This is the
interface of AArch64's `thash4` (`Impl/SlhDsa/AArch64/Thash4.lean`), with
`work` in `r4`, where every caller keeps its `scratch` (whose first
`Layout.workLen` bytes are `work`), and the number of lanes in place of the
address of the first output: AArch64 computes four lanes at once, but here
they are hashed one after the other, so a caller that needs fewer asks for
fewer.

A message shorter than a block, of at least `lo n` lanes (`F`'s and
`PRF`'s length, `2 n + 32` bytes, the shortest that the callers hash), which
the code tests for (`shortTest`), is absorbed straight into the interleaved
state at `work[200..400)` (`short`, `absorbS`): a loop interleaves its lanes
(`step`), and the padding's lanes are zero but for two words; each lane's
words are then rotated as the rounds take them, by code of its own, up to
the last lane that is not zero (`rotLane`, `tailRot`). The state is
permuted by `vg_keccak_f1600_rounds_out{n/8}` (`Impl.Sha3.Arm.permOut`),
which runs the rounds and brings back the first `n / 8` lanes to `work`,
whose first `n` bytes are copied to the output.

Any other message (`general`) is hashed in one Keccak state at
`work[0..200)`: zeroed, the message XORed into it eight bytes at a time,
the state permuted after the 17th row of each block (136 bytes, SHAKE256's
rate); then SHAKE's suffix `0x1f` XORed into the next byte and `0x80` into
byte 135, the state permuted, and its first `n` bytes copied to the output.
The permutation is `vg_keccak_f1600` (`Impl.Sha3.Arm.permute`), with
`work[200..712)` as its scratch space. `rounds_out` takes the round
constants from `work[400..592)`, where the prologue stores them once for
every lane (`rcStores`) and where no other code but `vg_keccak_f1600`,
which stores the same constants there, writes. Both keep `r4`–`r11`, which
hold the code's variables: `r4` = `work`, `r5` = the lane's address, `r6` =
`stride`, `r7` = `len`, `r8` = the lanes left, `r9` = the position in the
message, `r10` = the bytes left; `lr` = the row's address (`work + 8j`).
The caller's values of `r5`–`r11`, and the return address, which each call
replaces, are saved in `work[712..744)` and restored at the end.

The absorption of a short message uses `r0`, `r1`, `r9` and `r10` for the
masks of the exchanges, and `lr` for the state's lane, as `r4`–`r8` hold
the variables; `r5` and `r7` (counting down) step through the message, and
are set back after it.

The only branches are on the row's address, on `r10`, `r7` and `r8`, and
on `len`, and every address is a register that depends only on the
pointers, `stride` and `len`, plus an immediate, so only they can affect
timing.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Thash4

open VG.Arm

/-- The offsets in `work`: the permutation's scratch space, and the saved
registers. -/
def oPs : Nat := 200
def oSave : Nat := 712

/-- The registers saved in `work[SAVE]`. -/
def saved : List Reg := [.r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr]

/-- Save them, keep the arguments, and store the round constants in the
permutation's scratch space. -/
def pro : List Instr :=
  saveRegsAt oSave .r4 saved ++ ([mov .r5 .r0, mov .r6 .r1, mov .r7 .r2, mov .r8 .r3,
    .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))] ++ Impl.Sha3.Arm.rcStores)

/-- Restore them. -/
def restore : List Instr := saved.zipIdx.map fun (r, i) => .ldr r .r4 (oSave + 4 * i)

/-- The state zeroed, and the absorption started at the lane's message. -/
def start : List Instr :=
  zeroWords .r4 0 50 ++ [mov .r9 .r5, mov .r10 .r7, mov .lr .r4]

/-- The permutation of the state at `work`. -/
def perm : Prog isa :=
  .seq (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))]) Impl.Sha3.Arm.Stream.permuteCall

/-- A row: the next eight bytes of the message XORed into it; advance. -/
def row : List Instr :=
  [.ldr .r0 .r9 0, .ldr .r1 .lr 0, .dp .eor .r1 .r1 (.reg .r0), .str .r1 .lr 0,
    .ldr .r0 .r9 4, .ldr .r1 .lr 4, .dp .eor .r1 .r1 (.reg .r0), .str .r1 .lr 4,
    .dp .add .r9 .r9 (.imm 8), .dp .add .lr .lr (.imm 8), .dp .sub .r10 .r10 (.imm 8),
    .dp .sub .r0 .lr (.reg .r4), .cmp .r0 (.imm 136)]

/-- The loop's body: a row, the permutation if it completed the block, and
Z set once no bytes are left. -/
def body : Prog isa :=
  .seq (.block row)
    (.seq (.ite .eq (.seq perm (.block [mov .lr .r4])) (.block [])) (.block [.cmp .r10 (.imm 0)]))

/-- The padding: `0x1f` XORed into the byte at the row, `0x80` into byte 135. -/
def pad : List Instr :=
  [.ldrb .r0 .lr 0, .dp .eor .r0 .r0 (.imm 0x1f), .strb .r0 .lr 0,
    .ldrb .r0 .r4 135, .dp .eor .r0 .r0 (.imm 0x80), .strb .r0 .r4 135]

/-! ### A message shorter than a block

A message of `8 m` bytes, `lo n ≤ m ≤ 16` (`shortTest`), is absorbed
straight into the interleaved state at `work + 200` (`oPs`), with no plain
state (`absorbS`). Every lane of the state is stored rotated (`Impl.Sha3.Arm.rot`),
by a count that the code of each lane must know, so the loop over the
message's lanes (`step`) stores each lane interleaved but not rotated, and
the words are rotated afterwards (`rotLane`), each lane by its own code, up
to lane `m`, the last that is not zero (`tailRot`):

* `absorbPre n`: the masks of the exchanges in `r0`, `r1`, `r9` and `r10`
  (`r4`–`r8` hold the variables), lanes `lo n` to 24 zeroed, `lr` at the
  state's first lane;
* `step`, `m` times: a lane of the message at `r5`, interleaved
  (`laneRaw`), to the state's lane at `lr`; `r5` and `lr` to the next lane,
  `r7` counting down;
* `absorbPost n`: `r7` and `r5` back to `len` and the message, SHAKE's
  suffix `0x1f` to lane `m` (at `lr`), interleaved, and lanes 1 to `lo n`
  rotated;
* `tailRot (lo n)`: lanes `lo n + 1` to 16 rotated, up to lane `m`: those
  after it are zero;
* `topBit`: the last bit of the padding, `0x80` in byte 135, the top bit of
  lane 16, XORed into it, as stored. -/

/-- The fewest lanes of a message that takes the short path: `F`'s and
`PRF`'s, `2 n + 32` bytes, are the shortest that `thash4`'s callers hash. -/
def lo (n : Nat) : Nat := n / 4 + 4

/-- Z clear if the message takes the short path, `8 lo n ≤ len < 136`:
`r3` is zero if `len - 8 lo n` (modulo `2³²`) is at least `136 - 8 lo n`. -/
def shortTest (n : Nat) : List Instr :=
  [.dp .sub .r2 .r7 (.imm (BitVec.ofNat 32 (8 * lo n))), .mvn .r3 (.imm 0),
    .subs .r2 .r2 (.imm (BitVec.ofNat 32 (136 - 8 * lo n))), .adc .r3 .r3 (.imm 0), .cmp .r3 (.imm 0)]

open Impl.Sha3.Arm (L H X) in
/-- The first exchange of `Impl.Sha3.Arm.swaps`, of the high half of `L` with
the low half of `H`. It needs no mask: the shift that brings their XOR to
the low half of `X` drops the rest. -/
def swap16 : List Instr :=
  [.dp .eor X L (.shifted H .ror 16), .mov X (.shifted X .lsr 16), .dp .eor H H (.reg X),
    .dp .eor L L (.shifted X .ror 16)]

/-- The other exchanges of `Impl.Sha3.Arm.swaps`, with their masks in `r0`,
`r1`, `r9` and `r10`. -/
def swapsT : List (Nat × Reg × BitVec 32) :=
  [(8, .r0, 0x00ff00ff), (4, .r1, 0x0f0f0f0f), (2, .r9, 0x33333333), (1, .r10, 0x55555555)]

/-- The masks, in their registers. -/
def masksT : List Instr := swapsT.flatMap fun (_, m, v) => Impl.Sha3.Arm.const32 m v

/-- The masks, and lanes `lo n` to 24 of the state at `work + 200` zeroed. -/
def zeroPre (n : Nat) : List Instr :=
  masksT ++ .mov .r12 (.imm 0) :: (List.range (50 - 2 * lo n)).map fun i => .str .r12 .r4 (oPs + 8 * lo n + 4 * i)

/-- Those, and `lr` at the state's first lane, `work + 200`. -/
def absorbPre (n : Nat) : List Instr := zeroPre n ++ [.dp .add .lr .r4 (.imm (BitVec.ofNat 32 oPs))]

open Impl.Sha3.Arm (L H X xswap) in
/-- The lane at `r5`, interleaved but not rotated, to `lr`. -/
def laneRaw : List Instr :=
  ([.ldr L .r5 0, .ldr H .r5 4] : List Instr) ++ swap16 ++ swapsT.flatMap (fun (k, m, _) => xswap k m) ++
    [.str L .lr 0, .str H .lr 4]

/-- A lane, and the next; Z set after the last. -/
def step : List Instr :=
  laneRaw ++ [.dp .add .r5 .r5 (.imm 8), .dp .add .lr .lr (.imm 8), .subs .r7 .r7 (.imm 8)]

open Impl.Sha3.Arm (X rot wOff) in
/-- Word `h` of lane `j` of the state at `work + 200`, rotated as stored. -/
def rotWord (j h : Nat) : List Instr :=
  if rot j h = 0 then [] else
    [.ldr X .r4 (oPs + wOff j h), .mov X (Impl.Sha3.Arm.ror X (32 - rot j h)), .str X .r4 (oPs + wOff j h)]

/-- Lane `j`, rotated as stored. -/
def rotLane (j : Nat) : List Instr := rotWord j 0 ++ rotWord j 1

open Impl.Sha3.Arm (X) in
/-- `len` and the message back; SHAKE's suffix to lane `m` at `lr`
(`0x1f`: its bits at even positions `0b111`, at odd positions `0b11`);
lanes 1 to `lo n` rotated. -/
def absorbPost (n : Nat) : List Instr :=
  [.dp .sub .r7 .lr (.reg .r4), .dp .sub .r7 .r7 (.imm (BitVec.ofNat 32 oPs)), .dp .sub .r5 .r5 (.reg .r7),
    .mov X (.imm 7), .str X .lr 0, .mov X (.imm 3), .str X .lr 4] ++
    (List.range (lo n)).flatMap fun i => rotLane (i + 1)

/-- Lanes `j + 1` to `j + c` rotated, unless `len = 8 j'` for some `j'`
from `j`, after which they are zero. -/
def tailRotN : Nat → Nat → Prog isa
  | 0, _ => .block []
  | c + 1, j =>
    .seq (.block [.cmp .r7 (.imm (BitVec.ofNat 32 (8 * j)))])
      (.ite .ne (.seq (.block (rotLane (j + 1))) (tailRotN c (j + 1))) (.block []))

/-- Lanes `j + 1` to 16 rotated, up to lane `len / 8`. -/
def tailRot (j : Nat) : Prog isa := tailRotN (16 - j) j

open Impl.Sha3.Arm (X rot wOff) in
/-- `0x80` in byte 135: the top bit of lane 16, in its word 1, stored
rotated left by `rot 16 1`. -/
def topBit : List Instr :=
  [.ldr X .r4 (oPs + wOff 16 1), .dp .eor X X (.imm ((0x80000000 : BitVec 32).rotateLeft (rot 16 1))),
    .str X .r4 (oPs + wOff 16 1)]

/-- The padded state of the message, interleaved, at `work + 200`. -/
def absorbS (n : Nat) : Prog isa :=
  .seq (.block (absorbPre n)) (.seq (.loop (.block step) .ne)
    (.seq (.block (absorbPost n)) (.seq (tailRot (lo n)) (.block topBit))))

/-- The permutation of the state interleaved at `work + 200`, which brings
back its first `n / 8` lanes to `work`. -/
def permOut (n : Nat) : Prog isa :=
  .seq (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))]) (Impl.Sha3.Arm.outCall (n / 8))

/-- The first `n` bytes of the state to the lane's output, at `n + 32` in
it; then the next lane, with Z set after the last. -/
def next (n : Nat) : List Instr :=
  copyWords .r5 (n + 32) .r4 0 (n / 4) ++ [.dp .add .r5 .r5 (.reg .r6), .subs .r8 .r8 (.imm 1)]

/-- A lane whose message is shorter than a block. -/
def short (n : Nat) : Prog isa := .seq (absorbS n) (.seq (permOut n) (.block (next n)))

/-- A lane of any length. -/
def general (n : Nat) : Prog isa :=
  .seq (.block start) (.seq (.loop body .ne) (.seq (.block pad) (.seq perm (.block (next n)))))

/-- A lane: a message shorter than a block (and at least `lo n` lanes) by
the short path, any other by the general path. -/
def lane (n : Nat) : Prog isa := .seq (.block (shortTest n)) (.ite .ne (short n) (general n))

/-- `thash4` for outputs of `n` bytes. -/
def thash4 (n : Nat) : Prog isa :=
  .seq (.block pro) (.seq (.loop (lane n) .ne) (.block restore))

end VG.Impl.SlhDsa.Arm.Thash4
