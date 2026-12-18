module

public import VerifiedGarbage.Impl.Sha256.RISCV64
public import VerifiedGarbage.Impl.Words.RISCV64

/-!
# SLH-DSA on RISC-V: four SHA-256 tweakable hashes, for the SHA2 parameter sets

`thash(in = a0, stride = a1, len = a2, out = a3, work = a4)` of `L` lanes
(1 or 4) of the SHA2 parameter sets of security category 1 (`n = 16`), as
on AArch64 (`Impl/SlhDsa/AArch64/Thash4Sha2.lean`): for each lane `k`, whose message is
`PK.seed′ ‖ ADRS ‖ M` (`len` bytes at `in + k·stride`), it writes
`Trunc_n(SHA-256(PK.seed ‖ toByte(0, 48) ‖ ADRSᶜ ‖ M))` to the `n` bytes at
`in + k·stride + n + 32`, over the start of `M` (FIPS 205 §11.2.1), where
`PK.seed` is the first `n` bytes of lane 0. This is the interface of the
SHAKE `thash4` (`Impl/SlhDsa/RISCV64/Thash4.lean`); `in`, `stride` and `work`
are multiples of 8.

Unlike AArch64's, it does not compute the hash value of SHA-256 after the
key's block, `PK.seed ‖ toByte(0, 48)`, at every call: the caller computes it
once, by `prep`, to `work[MID]` (the hash value is an array of `u32`, each
little-endian), which `thash` reads and never writes. It builds the
padding of the lanes' messages, which all have `len` bytes: the rest of
each, `ADRSᶜ ‖ M`, is hashed after the key's block as the end of a message
of `64 + 22 + |M|` bytes, in `nb = (len + 46) / 64` blocks at `work[BUF]`,
of which it zeroes all `8·nb` doublewords, then stores `0x80` after the
message's place (at `22 + |M| = len − 26`) and the bit length
`8·(len + 38)`, big-endian, in the last eight bytes. For each lane, it
copies the hash value at `work[MID]` to `work[ST]`, copies `ADRSᶜ` a byte at
a time (`ADRS[3] ‖ ADRS[8 : 16] ‖ ADRS[19] ‖ ADRS[20 : 32]`, at `n` in the
lane) and `M` a doubleword at a time, stored as four halfwords at the
halfword-aligned `BUF + 22` (`|M| = len − 48`, a positive multiple of 8),
over the start of the blocks, which keeps the padding, compresses the blocks
into `work[ST]`, and writes the first four words of the hash value,
big-endian, to its output.

The compression function (`vg_sha256_compress(state = a0, blocks = a1,
n = a2, scratch = a3)`, `Proof/Sha256/RISCV64/Contract.lean`) takes its
scratch space at `work[SCR]`; it keeps `s1`–`s11`, which hold the code's
variables: `s2` = `work`, `s3` = the lane's address, `s4` = `stride`, `s5`
= `len`, `s6` = `nb`. Their caller's values, and the return address, which
each call replaces, are saved in `work[SAVE]` and restored at the end. The
only branches are the loops' (on counters that depend only on `len`), and
every address is a register that depends only on the pointers, `stride` and
`len`, plus an immediate.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Thash4Sha2

open VG.RISCV64
open VG.Impl.Words.RISCV64 (li32 storeBE)

/-- Where things are in `work`: the blocks (10, the most a message the
family takes needs), the key's block, the lane's hash value, the hash value
after the key's block, the compression function's scratch space and the
saved registers. -/
def oBuf : Nat := 0
def oKey : Nat := 640
def oSt : Nat := 704
def oScr : Nat := 768
def oSave : Nat := 848
/-- The hash value after `PK.seed`'s block, which `prep` writes and `thash`
only reads: past every byte `thash` writes, of the SHAKE `thash` too
(`Thash4.oSave`). -/
def oMid : Nat := 1408

/-- `mv d, n` (`addi d, n, 0`). -/
def mov (d n : Reg) : Instr := .addi d n 0

/-- The registers the code keeps its variables in, and the return address,
in their order in `work[SAVE]`. -/
def saved : List Reg := [.s2, .s3, .s4, .s5, .s6, .ra]

/-- Save them, with `work` in `a4`. -/
def save : List Instr := (List.range 6).map fun i => .store .d (saved.getD i .s2) .a4 (oSave + 8 * i)

/-- Restore them from `work` in `s2` (`s2`, the base, last). -/
def restore : List Instr :=
  (List.range 5).map (fun i => .load .d (saved.getD (i + 1) .s2) .s2 (oSave + 8 * (i + 1))) ++
    [.load .d .s2 .s2 oSave]

/-- Keep the arguments, with `nb = (len + 46) / 64` in `s6`. -/
def args : List Instr :=
  [mov .s2 .a4, mov .s3 .a0, mov .s4 .a1, mov .s5 .a2, .addi .s6 .a2 46, .shift .srl .d .s6 .s6 6]

/-- The key's block (the 16 bytes at `key`, then 48 zeros) at `work[KEY]`
(`work` at `w`), and SHA-256's initial hash value at `work[MID]`. -/
def keyBlock (w key : Reg) : List Instr :=
  [.load .d .t0 key 0, .store .d .t0 w oKey, .load .d .t0 key 8, .store .d .t0 w (oKey + 8),
    .li .t0 0] ++ (List.range 6).map (fun i => .store .d .t0 w (oKey + 16 + 8 * i)) ++
  (List.range 8).flatMap fun i => li32 .t0 Spec.Sha256.H0[i]! ++ [.store .w .t0 w (oMid + 4 * i)]

/-- `prep`: the hash value after the key's block (`PK.seed`, at `key`,
8-byte aligned) to `work[MID]` (`work` at `w`, 8-byte aligned), for every
`thash` after it with that key: the block, then a call of the compression
function. `w` and `key` are callee-saved registers. -/
def prep (w key : Reg) : Prog isa :=
  .seq (.block (keyBlock w key ++ [.addi .a0 w oMid, .addi .a1 w oKey, .li .a2 1, .addi .a3 w oScr]))
    (.call "vg_sha256_compress" Impl.Sha256.RISCV64.compress)

/-- A call of `vg_sha256_compress` on the hash value at `work[st]`, the
blocks at `work[buf]`, `a2` of them. -/
def compressAt (st buf : Nat) (nblk : Instr) : Prog isa :=
  .seq (.block [.addi .a0 .s2 st, .addi .a1 .s2 buf, nblk, .addi .a3 .s2 oScr])
    (.call "vg_sha256_compress" Impl.Sha256.RISCV64.compress)

/-- The padding: zero the `8·nb` doublewords of the blocks, store `0x80` at
`len − 26` and the bit length `8·(len + 38)`, big-endian, at `64·nb − 8`. -/
def padding : Prog isa :=
  .seq (.block [.li .t0 0, .addi .t4 .s2 oBuf, .shift .sll .d .t2 .s6 3])
    (.seq (.loop (.block [.store .d .t0 .t4 0, .addi .t4 .t4 8, .addi .t2 .t2 (-1)]) (.nonzero .t2))
      (.block ([.add .t4 .s2 .s5, .addi .t4 .t4 (-26), .li .t0 0x80, .store .b .t0 .t4 0,
        .shift .sll .d .t4 .s6 6, .add .t4 .s2 .t4, .addi .t4 .t4 (-8),
        .addi .t0 .s5 38, .shift .sll .d .t0 .t0 3] ++ storeBE 8 .t0 .t2 .t4 0)))

/-- The index in the lane of byte `j < 22` of `ADRSᶜ`: `ADRS` is at 16. -/
def adrsIdx (j : Nat) : Nat := if j = 0 then 19 else if j < 9 then 23 + j else if j = 9 then 35 else 26 + j

/-- The hash value after the key's block to `work[ST]`, and `ADRSᶜ` of the
lane at `s3` to `work[BUF]`, a byte at a time. -/
def laneHead : List Instr :=
  (List.range 4).flatMap (fun i => [.load .d .t0 .s2 (oMid + 8 * i), .store .d .t0 .s2 (oSt + 8 * i)]) ++
  (List.range 22).flatMap fun j => [.load .b .t0 .s3 (adrsIdx j), .store .b .t0 .s2 (oBuf + j)]

/-- `M`, `(len − 48) / 8` doublewords from `s3 + 48`, to `work[BUF + 22]`,
each as four halfwords. -/
def msgCopy : Prog isa :=
  .seq (.block [.addi .t2 .s5 (-48), .shift .srl .d .t2 .t2 3, .addi .t3 .s3 48,
      .addi .t4 .s2 (oBuf + 22)])
    (.loop (.block [.load .d .t0 .t3 0, .store .h .t0 .t4 0, .shift .srl .d .t1 .t0 16, .store .h .t1 .t4 2,
      .shift .srl .d .t1 .t0 32, .store .h .t1 .t4 4, .shift .srl .d .t1 .t0 48, .store .h .t1 .t4 6,
      .addi .t3 .t3 8, .addi .t4 .t4 8, .addi .t2 .t2 (-1)]) (.nonzero .t2))

/-- The first four words of the hash value at `work[ST]`, big-endian, to the
lane's output, at 48; then the next lane's address. -/
def out : List Instr :=
  (List.range 4).flatMap (fun i => (.load .w .t0 .s2 (oSt + 4 * i) : Instr) :: storeBE 4 .t0 .t1 .s3 (48 + 4 * i)) ++
    [.add .s3 .s3 .s4]

/-- A lane. -/
def lane : Prog isa :=
  .seq (.block laneHead) (.seq msgCopy (.seq (compressAt oSt oBuf (mov .a2 .s6)) (.block out)))

/-- `L` lanes. -/
def lanes : Nat → Prog isa
  | 0 => .block []
  | 1 => lane
  | L + 2 => .seq lane (lanes (L + 1))

/-- `thash` of `L` lanes (1 or 4). -/
def thash (L : Nat) : Prog isa :=
  .seq (.block (save ++ args)) (.seq padding (.seq (lanes L) (.block restore)))

end VG.Impl.SlhDsa.RISCV64.Thash4Sha2
