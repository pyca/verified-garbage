module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Layout
public import VerifiedGarbage.Impl.Sha256.Arm
public import VerifiedGarbage.Spec.Sha256

/-!
# SLH-DSA on ARMv7: four SHA-256 tweakable hashes, for the SHA2 parameter sets

`thash4(in = r0, stride = r1, len = r2, count = r3)`, with `work` in `r4`,
of the SHA2 parameter sets of security category 1 (`n = 16`): for each of
the `count` (1 to 4) lanes `k`, whose message is `PK.seed′ ‖ ADRS ‖ M` (`len` bytes at
`in + k·stride`), it writes
`Trunc_n(SHA-256(PK.seed ‖ toByte(0, 48) ‖ ADRSᶜ ‖ M))` to the `n` bytes at
`in + k·stride + n + 32`, over the start of `M` (FIPS 205 §11.2.1), where
`PK.seed` is the first `n` bytes of lane 0. This is the interface of the
SHAKE `thash4` (`Impl/SlhDsa/Arm/Thash4.lean`), and AArch64's code
(`Impl/SlhDsa/AArch64/Thash4Sha2.lean`).

It reads the hash value of SHA-256 after the key's block,
`PK.seed ‖ toByte(0, 48)`, at `work[MID]` (`Layout.oMid`, past what it
writes), where the functions above it have put it once (`midInit`, from
`PK.seed` at `oPkSeed`) rather than compress that block at every call.
Then it builds the padding of the lanes' messages, which all have `len`
bytes: the rest of each, `ADRSᶜ ‖ M`, is hashed after the key's block as the
end of a message of `64 + 22 + |M|` bytes, in `nb = (len + 46) / 64` blocks
at `work[BUF]`, of which it zeroes all `16·nb` words, then stores `0x80`
after the message's place (at `22 + |M| = len − 26`) and the low word of the
bit length `8·(len + 38)`, big-endian, in the last four bytes. For each lane,
it copies the hash value at `work[MID]` to `work[ST]`, copies `ADRSᶜ` a byte
at a time (`ADRS[3] ‖ ADRS[8 : 16] ‖ ADRS[19] ‖ ADRS[20 : 32]`, at `n` in
the lane) and `M` a word at a time (`|M| = len − 48`, a positive multiple
of 8) over the start of the blocks, which keeps the padding, compresses the
blocks into `work[ST]`, and writes the first four words of the hash value,
big-endian, to its output.

The compression function is `vg_sha256_compress(state = r0, blocks = r1,
n = r2, scratch = r3)` (`Impl.Sha256.Arm.compress`), with its scratch space
at `work[SCR]`; it keeps `r4`–`r11`, which hold the code's variables:
`r4` = `work`, `r5` = the lane's address, `r6` = `stride`, `r7` = `len`,
`r8` = `nb`, `r9` = the lanes left. Their caller's values but `r4`'s, and the return address, which
each call replaces, are saved in `work[SAVE]` and restored at the end.

The only branches are the loops' (on counters that depend only on `len`),
and every address is a register that depends only on the pointers, `stride`
and `len`, plus an immediate.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Thash4Sha2

open VG.Arm

/-- Where things are in `work`: the blocks (10, the most a message the
family takes needs), the key's block (`midInit`'s), the lane's hash value,
the compression function's scratch space, the saved registers, and the hash
value after the key's block (`Layout.oMid`, which `thash4` only reads). -/
def oBuf : Nat := 0
def oKey : Nat := 640
def oSt : Nat := 704
def oScr : Nat := 768
def oSave : Nat := 880
def oMid : Nat := Layout.oMid

/-- The registers saved in `work[SAVE]`. -/
def saved : List Reg := [.r5, .r6, .r7, .r8, .r9, .lr]

def save : List Instr := saveRegsAt oSave .r4 saved

def restore : List Instr := saved.zipIdx.map fun (r, i) => .ldr r .r4 (oSave + 4 * i)

/-- Keep the arguments, with `nb = (len + 46) / 64` in `r8`. -/
def args : List Instr :=
  [mov .r5 .r0, mov .r6 .r1, mov .r7 .r2, .dp .add .r8 .r2 (.imm 46), .mov .r8 (.shifted .r8 .lsr 6),
    mov .r9 .r3]

/-- A call of the compression function on the hash value at `work[st]`, the
blocks at `work[buf]`, `r2` of them (set by `nblk`). -/
def compressAt (st buf : Nat) (nblk : Instr) : Prog isa :=
  .seq (.block ([.dp .add .r0 .r4 (.imm (BitVec.ofNat 32 st))] ++ lea .r1 .r4 buf ++
      [nblk, .dp .add .r3 .r4 (.imm (BitVec.ofNat 32 oScr))]))
    (.call "vg_sha256_compress" Impl.Sha256.Arm.compress)

/-- The key's block (`PK.seed`, the 16 bytes at `oPkSeed`, then 48 zeros)
at `work[KEY]`, and SHA-256's initial hash value at `work[MID]`. -/
def midBlock : List Instr :=
  copyWords .r4 oKey .r4 Layout.oPkSeed 4 ++ zeroWords .r4 (oKey + 16) 12 ++
  (List.range 8).flatMap fun i => movI .r12 Spec.Sha256.H0[i]!.toNat ++ [.str .r12 .r4 (oMid + 4 * i)]

/-- The hash value after the key's block, to `work[MID]`, with `scratch` in
`r4`: what `thash4` reads, which the SHA2 parameter sets' functions the Rust
code calls compute once, after `PK.seed` is at `oPkSeed`. It keeps `r4`–`r11`
and changes only `work`. -/
def midInit : Prog isa := .seq (.block midBlock) (compressAt oMid oKey (.mov .r2 (.imm 1)))

/-- The padding: zero the `16·nb` words of the blocks, store `0x80` at
`len − 26` and the low word of the bit length `8·(len + 38)`, big-endian, at
`64·nb − 4`. -/
def padding : Prog isa :=
  .seq (.block [.mov .r12 (.imm 0), mov .r0 .r4, .mov .r1 (.shifted .r8 .lsl 4)])
    (.seq (.loop (.block [.str .r12 .r0 0, .dp .add .r0 .r0 (.imm 4), .subs .r1 .r1 (.imm 1)]) .ne)
      (.block [.dp .add .r0 .r4 (.reg .r7), .dp .sub .r0 .r0 (.imm 26), .mov .r12 (.imm 0x80), .strb .r12 .r0 0,
        .dp .add .r0 .r4 (.shifted .r8 .lsl 6), .dp .sub .r0 .r0 (.imm 4),
        .dp .add .r12 .r7 (.imm 38), .mov .r12 (.shifted .r12 .lsl 3), .rev .r12 .r12, .str .r12 .r0 0]))

/-- The index in the lane of byte `j < 22` of `ADRSᶜ`: `ADRS` is at 16. -/
def adrsIdx (j : Nat) : Nat := if j = 0 then 19 else if j < 9 then 23 + j else if j = 9 then 35 else 26 + j

/-- The hash value after the key's block to `work[ST]`, and `ADRSᶜ` of the
lane at `r5` to `work[BUF]`, a byte at a time. -/
def laneHead : List Instr :=
  copyWords .r4 oSt .r4 oMid 8 ++
  (List.range 22).flatMap fun j => [.ldrb .r12 .r5 (adrsIdx j), .strb .r12 .r4 (oBuf + j)]

/-- `M`, `(len − 48) / 4` words from `r5 + 48`, to `work[BUF + 22]`. -/
def msgCopy : Prog isa :=
  .seq (.block [.dp .sub .r0 .r7 (.imm 48), .mov .r0 (.shifted .r0 .lsr 2), .dp .add .r1 .r5 (.imm 48),
      .dp .add .r2 .r4 (.imm (BitVec.ofNat 32 (oBuf + 22)))])
    (.loop (.block [.ldr .r12 .r1 0, .str .r12 .r2 0, .dp .add .r1 .r1 (.imm 4), .dp .add .r2 .r2 (.imm 4),
      .subs .r0 .r0 (.imm 1)]) .ne)

/-- The first four words of the hash value at `work[ST]`, big-endian, to the
lane's output, at 48; then the next lane's address, with Z set after the
last lane. -/
def out : List Instr :=
  (List.range 4).flatMap (fun i => [.ldr .r12 .r4 (oSt + 4 * i), .rev .r12 .r12, .str .r12 .r5 (48 + 4 * i)]) ++
    [.dp .add .r5 .r5 (.reg .r6), .subs .r9 .r9 (.imm 1)]

/-- A lane. -/
def lane : Prog isa :=
  .seq (.block laneHead) (.seq msgCopy (.seq (compressAt oSt oBuf (mov .r2 .r8)) (.block out)))

/-- `thash4`. -/
def thash4 : Prog isa :=
  .seq (.block (save ++ args)) (.seq padding (.seq (.loop lane .ne) (.block restore)))

end VG.Impl.SlhDsa.Arm.Thash4Sha2
