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

A message of `F`'s or `H`'s length (`lenF n`, `lenH n`: `2 n + 32` and
`3 n + 32` bytes, shorter than a block), which the code tests for (`lane`),
is absorbed straight into the interleaved state at `work[200..400)`
(`short`): its lanes interleaved (`laneIn`), the padding's lanes stored as
constants (`padStores`), and the state permuted by
`vg_keccak_f1600_rounds_out{n/8}` (`Impl.Sha3.Arm.permOut`), which runs
the rounds and brings back the first `n / 8` lanes to `work`, whose first
`n` bytes are copied to the output.

Any other message (`general`) is hashed in one Keccak state at
`work[0..200)`: zeroed, the message XORed into it eight bytes at a time,
the state permuted after the 17th row of each block (136 bytes, SHAKE256's
rate); then SHAKE's suffix `0x1f` XORed into the next byte and `0x80` into
byte 135, the state permuted, and its first `n` bytes copied to the output.
The permutation is `vg_keccak_f1600` (`Impl.Sha3.Arm.permute`), with
`work[200..712)` as its scratch space, but the last of a message shorter
than a block (`len < 136`, which `lenTest` tests), which is
`vg_keccak_f1600_rate_out{n/8}` (`Impl.Sha3.Arm.permRateOut`): it
interleaves only the rate's lanes, as the others are zero, and brings back
only the `n / 8` lanes of the output. It and `rounds_out` take the round
constants from `work[400..592)`, where the prologue stores them once for
every lane (`rcStores`) and where no other code but `vg_keccak_f1600`,
which stores the same constants there, writes. They keep `r4`–`r11`, which hold the
code's variables: `r4` = `work`, `r5` = the lane's address, `r6` =
`stride`, `r7` = `len`, `r8` = the lanes left, `r9` = the position in the
message, `r10` = the bytes left, `r11` = the row's address (`work + 8j`).
The caller's values of `r5`–`r11`, and the return address, which each call
replaces, are saved in `work[712..744)` and restored at the end.

The absorption of a short message uses `r0`, `r1` and `r9`–`r11` for the
masks of the exchanges, as `r4`–`r8` hold the variables.

The only branches are on the row's address, on `r10` and `r8`, and on
`len`, and every
address is a register that depends only on the pointers, `stride` and
`len`, plus an immediate, so only they can affect timing.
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
  zeroWords .r4 0 50 ++ [mov .r9 .r5, mov .r10 .r7, mov .r11 .r4]

/-- The permutation of the state at `work`. -/
def perm : Prog isa :=
  .seq (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))]) Impl.Sha3.Arm.Stream.permuteCall

/-- A row: the next eight bytes of the message XORed into it; advance. -/
def row : List Instr :=
  [.ldr .r0 .r9 0, .ldr .r1 .r11 0, .dp .eor .r1 .r1 (.reg .r0), .str .r1 .r11 0,
    .ldr .r0 .r9 4, .ldr .r1 .r11 4, .dp .eor .r1 .r1 (.reg .r0), .str .r1 .r11 4,
    .dp .add .r9 .r9 (.imm 8), .dp .add .r11 .r11 (.imm 8), .dp .sub .r10 .r10 (.imm 8),
    .dp .sub .r0 .r11 (.reg .r4), .cmp .r0 (.imm 136)]

/-- The loop's body: a row, the permutation if it completed the block, and
Z set once no bytes are left. -/
def body : Prog isa :=
  .seq (.block row)
    (.seq (.ite .eq (.seq perm (.block [mov .r11 .r4])) (.block [])) (.block [.cmp .r10 (.imm 0)]))

/-- The padding: `0x1f` XORed into the byte at the row, `0x80` into byte 135. -/
def pad : List Instr :=
  [.ldrb .r0 .r11 0, .dp .eor .r0 .r0 (.imm 0x1f), .strb .r0 .r11 0,
    .ldrb .r0 .r4 135, .dp .eor .r0 .r0 (.imm 0x80), .strb .r0 .r4 135]

/-- Z set if the message is at least a block long (`len ≥ 136`): `r3` is
zero if `len - 136` does not borrow. -/
def lenTest : List Instr :=
  [.mvn .r3 (.imm 0), .subs .r2 .r7 (.imm 136), .adc .r3 .r3 (.imm 0), .cmp .r3 (.imm 0)]

/-- The last permutation of a message shorter than a block, of the state at
`work`, which brings back its first `n / 8` lanes. -/
def permRate (n : Nat) : Prog isa :=
  .seq (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))]) (Impl.Sha3.Arm.rateOutCall (n / 8))

/-- The last permutation of a lane's message. -/
def final (n : Nat) : Prog isa := .seq (.block lenTest) (.ite .eq perm (permRate n))

/-! ### A message of `F`'s or `H`'s length

A message of `8 m` bytes, shorter than a block, is absorbed straight into
the interleaved state at `work + 200` (`oPs`), with no plain state: its `m`
lanes interleaved (`laneIn`), and the other lanes the padding's, which
are constants for each `m` (`padLane`). The masks of the exchanges are in
`r0`, `r1` and `r9`–`r11`, since `r4`–`r8` hold the variables. -/

/-- The exchanges of `Impl.Sha3.Arm.swaps`, with their masks in `r0`, `r1`,
`r9`, `r10` and `r11`. -/
def swapsT : List (Nat × Reg × BitVec 32) :=
  [(16, .r0, 0x0000ffff), (8, .r1, 0x00ff00ff), (4, .r9, 0x0f0f0f0f), (2, .r10, 0x33333333),
    (1, .r11, 0x55555555)]

/-- The masks, in their registers. -/
def masksT : List Instr := swapsT.flatMap fun (_, m, v) => Impl.Sha3.Arm.const32 m v

open Impl.Sha3.Arm (L H X xswap rot wOff const32 half sub32) in
/-- Lane `j` of the message at `r5`, interleaved, to the state at `work + 200`
(as `Impl.Sha3.Arm.toStored`). -/
def laneIn (j : Nat) : List Instr :=
  ([.ldr L .r5 (8 * j), .ldr H .r5 (8 * j + 4)] : List Instr) ++
    swapsT.flatMap (fun (k, m, _) => xswap k m) ++
    (if rot j 0 = 0 then [] else [.mov L (Impl.Sha3.Arm.ror L (32 - rot j 0))]) ++
    (if rot j 1 = 0 then [] else [.mov H (Impl.Sha3.Arm.ror H (32 - rot j 1))]) ++
    [.str L .r4 (oPs + wOff j 0), .str H .r4 (oPs + wOff j 1)]

/-- Lane `j ≥ m` of the padded state of a message of `8 m < 136` bytes:
SHAKE's suffix `0x1f` in byte `8 m`, and `0x80` in byte 135. -/
def padLane (m j : Nat) : BitVec 64 :=
  (if j = m then 0x1f else 0) ||| (if j = 16 then 0x8000000000000000 else 0)

open Impl.Sha3.Arm (rot half sub32) in
/-- Half `h` of it, as stored. -/
def padWord (m j h : Nat) : BitVec 32 := (half h (padLane m j)).rotateRight (sub32 0 (rot j h))

open Impl.Sha3.Arm (X wOff const32) in
/-- The lanes `m ≤ j < 25` of the padded state, as stored: the words that
are not zero, then the zero words. -/
def padStores (m : Nat) : List Instr :=
  ((List.range (25 - m)).flatMap fun i => (List.range 2).flatMap fun h =>
    if padWord m (m + i) h = 0 then [] else const32 X (padWord m (m + i) h) ++ [.str X .r4 (oPs + wOff (m + i) h)]) ++
    .mov X (.imm 0) :: (List.range (25 - m)).flatMap fun i => (List.range 2).flatMap fun h =>
      if padWord m (m + i) h = 0 then [.str X .r4 (oPs + wOff (m + i) h)] else []

/-- The padded state of a message of `8 m` bytes, interleaved, at
`work + 200`. -/
def absorbIn (m : Nat) : List Instr := masksT ++ ((List.range m).flatMap laneIn ++ padStores m)

/-- The permutation of the state interleaved at `work + 200`, which brings
back its first `n / 8` lanes to `work`. -/
def permOut (n : Nat) : Prog isa :=
  .seq (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))]) (Impl.Sha3.Arm.outCall (n / 8))

/-- The first `n` bytes of the state to the lane's output, at `n + 32` in
it; then the next lane, with Z set after the last. -/
def next (n : Nat) : List Instr :=
  copyWords .r5 (n + 32) .r4 0 (n / 4) ++ [.dp .add .r5 .r5 (.reg .r6), .subs .r8 .r8 (.imm 1)]

/-- A lane whose message is `8 m` bytes long, shorter than a block. -/
def short (n m : Nat) : Prog isa := .seq (.block (absorbIn m)) (.seq (permOut n) (.block (next n)))

/-- A lane of any length. -/
def general (n : Nat) : Prog isa :=
  .seq (.block start) (.seq (.loop body .ne) (.seq (.block pad) (.seq (final n) (.block (next n)))))

/-- The lengths of the messages of `F` (and `PRF`) and `H`, `PK.seed ‖ ADRS ‖ M`
with `M` of `n` and `2 n` bytes. -/
def lenF (n : Nat) : Nat := 2 * n + 32
def lenH (n : Nat) : Nat := 3 * n + 32

/-- A lane: `F`'s and `H`'s lengths absorbed straight into the interleaved
state, any other length by the general path. -/
def lane (n : Nat) : Prog isa :=
  .seq (.block [.cmp .r7 (.imm (BitVec.ofNat 32 (lenF n)))])
    (.ite .eq (short n (lenF n / 8))
      (.seq (.block [.cmp .r7 (.imm (BitVec.ofNat 32 (lenH n)))]) (.ite .eq (short n (lenH n / 8)) (general n))))

/-- `thash4` for outputs of `n` bytes. -/
def thash4 (n : Nat) : Prog isa :=
  .seq (.block pro) (.seq (.loop (lane n) .ne) (.block restore))

end VG.Impl.SlhDsa.Arm.Thash4
