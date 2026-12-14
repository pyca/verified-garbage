module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Layout
public import VerifiedGarbage.Impl.Sha3.Arm.Stream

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

Each lane is hashed in one Keccak state at
`work[0..200)`: zeroed, the message XORed into it eight bytes at a time,
the state permuted after the 17th row of each block (136 bytes, SHAKE256's
rate); then SHAKE's suffix `0x1f` XORed into the next byte and `0x80` into
byte 135, the state permuted, and its first `n` bytes copied to the output.
The permutation is `vg_keccak_f1600` (`Impl.Sha3.Arm.permute`), with
`work[200..712)` as its scratch space; it keeps `r4`–`r11`, which hold the
code's variables: `r4` = `work`, `r5` = the lane's address, `r6` =
`stride`, `r7` = `len`, `r8` = the lanes left, `r9` = the position in the
message, `r10` = the bytes left, `r11` = the row's address (`work + 8j`).
The caller's values of `r5`–`r11`, and the return address, which each call
replaces, are saved in `work[712..744)` and restored at the end.

The only branches are on the row's address and on `r10` and `r8`, and every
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

/-- Save them, and keep the arguments. -/
def pro : List Instr :=
  saveRegsAt oSave .r4 saved ++ [mov .r5 .r0, mov .r6 .r1, mov .r7 .r2, mov .r8 .r3]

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

/-- The first `n` bytes of the state to the lane's output, at `n + 32` in
it; then the next lane, with Z set after the last. -/
def next (n : Nat) : List Instr :=
  copyWords .r5 (n + 32) .r4 0 (n / 4) ++ [.dp .add .r5 .r5 (.reg .r6), .subs .r8 .r8 (.imm 1)]

/-- A lane. -/
def lane (n : Nat) : Prog isa :=
  .seq (.block start) (.seq (.loop body .ne) (.seq (.block pad) (.seq perm (.block (next n)))))

/-- `thash4` for outputs of `n` bytes. -/
def thash4 (n : Nat) : Prog isa :=
  .seq (.block pro) (.seq (.loop (lane n) .ne) (.block restore))

end VG.Impl.SlhDsa.Arm.Thash4
