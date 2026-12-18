module

public import VerifiedGarbage.Impl.Sha256.PPC64LE

/-!
# SLH-DSA on PPC64LE: four SHA-256 tweakable hashes, for the SHA2 parameter sets

`thash4(in = r3, stride = r4, len = r5, out = r6, work = r7)` of the SHA2
parameter sets of security category 1 (`n = 16`), as on AArch64
(`Impl/SlhDsa/AArch64/Thash4Sha2.lean`): for each lane `k`, whose message is
`PK.seed′ ‖ ADRS ‖ M` (`len` bytes at `in + k·stride`), it writes
`Trunc_n(SHA-256(PK.seed ‖ toByte(0, 48) ‖ ADRSᶜ ‖ M))` to the `n` bytes at
`in + k·stride + n + 32`, over the start of `M` (FIPS 205 §11.2.1), where
`PK.seed` is the first `n` bytes of lane 0. This is the interface of the
SHAKE `thash4` (`Impl/SlhDsa/PPC64LE/Thash4.lean`).

The hash value of SHA-256 after the key's block, `PK.seed ‖ toByte(0, 48)`,
is the 32 bytes at `work + 3152` (`oTab`), which the caller computed once
for the key (`prep`, `Proof/SlhDsa/PPC64LE/Thash4Contract.lean`): the code
copies it to `work[MID]` and does not read the lanes' own `PK.seed`. Then
it builds the padding of the lanes' messages, which all have `len`
bytes: the rest of each, `ADRSᶜ ‖ M`, is hashed after the key's block as the
end of a message of `64 + 22 + |M|` bytes, in `nb = (len + 46) / 64`
blocks at `work[BUF]`, of which it zeroes all `8·nb` doublewords, then
stores `0x80` after the message's place (at `22 + |M| = len − 26`) and the
bit length `8·(len + 38)`, big-endian (`stdbrx`), in the last eight bytes.
For each lane, it copies the hash value at `work[MID]` to `work[ST]`, copies
`ADRSᶜ` (`ADRS[3] ‖ ADRS[8 : 16] ‖ ADRS[19] ‖ ADRS[20 : 32]`, at `n` in the
lane) with two byte, two doubleword and a word move, and `M` a doubleword at
a time (`|M| = len − 48`, a positive multiple of 8) over the start of the
blocks, which keeps the padding, compresses the blocks into `work[ST]`, and
writes the first four words of the hash value, big-endian (`stwbrx`), to its
output. `thash1` is the same code with one lane, lane 0.

The compression function is `vg_sha256_compress(state = r3, blocks = r4,
n = r5, scratch = r6)` (`Impl/Sha256/PPC64LE.lean`), with its scratch space
at `work[SCR]`; it keeps `r14`–`r31`, which hold the code's variables: `r24`
= `work` (a register the compression function does not use, so that the
analysis of its constant time, which sees it save and restore `r14`–`r17`
and `r19`, still knows it as a pointer into `work` after a call), `r20` =
the lane's address, `r21` = `stride`, `r22` = `len`, `r23` = `nb`. Their
caller's values, and the return address, which each call replaces, are
saved in `work[SAVE]` and restored at the end. The only
branches are the loops' (on counters that depend only on `len`), and every
address is a register that depends only on the pointers, `stride` and
`len`, plus an immediate or an index register holding a constant.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Thash4Sha2

open VG.PPC64LE

/-- Where things are in `work`: the blocks (10, the most a message the
family takes needs), the lane's hash value, the hash value after the key's
block, the compression function's scratch space and the saved registers;
and the caller's table, the hash value after the key's block (at the end of
the room of the SHAKE code's sponge, `Layout.oStream`, before the lanes,
which the SHA2 code's hashes of the message do not reach and nothing writes
while the trees are computed). -/
def oBuf : Nat := 0
def oSt : Nat := 704
def oMid : Nat := 736
def oScr : Nat := 768
def oSave : Nat := 880
def oTab : Nat := 3152

/-- `mr d, n` (as `addi d, n, 0`). -/
def mov (d n : Reg) : Instr := .addi d n 0

/-- The registers the code keeps its variables in, in their order in
`work[SAVE]`, the return address after them. -/
def saved : List Reg := [.r24, .r20, .r21, .r22, .r23]

/-- Save the return address (first, as the function was entered) and them,
with `work` in `r7`. -/
def save : List Instr :=
  [.mflr .r0, .store .d .r0 .r7 (oSave + 40)] ++
    (List.range 5).map (fun i => .store .d (saved.getD i .r24) .r7 (oSave + 8 * i))

/-- Restore the return address and them from `work` in `r24` (`r24`, the
base, last). -/
def restore : List Instr :=
  [.load .d .r0 .r24 (oSave + 40), .mtlr .r0] ++
    (List.range 4).map (fun i => .load .d (saved.getD (i + 1) .r24) .r24 (oSave + 8 * (i + 1))) ++
    [.load .d .r24 .r24 oSave]

/-- Keep the arguments, with `nb = (len + 46) / 64` in `r23`. -/
def args : List Instr :=
  [mov .r24 .r7, mov .r20 .r3, mov .r21 .r4, mov .r22 .r5, .addi .r23 .r5 46, .lsr .d .r23 .r23 6]

/-- Where `midPrep` builds the key's block in `work`. -/
def oKey : Nat := 640

/-- The table `thash4` reads, for the 16-byte key at `r19 + key`, with
`work` at `r19`, which the functions the Rust code calls compute once: the
key's block (the key, then 48 zeros) at `work[KEY]`, SHA-256's initial hash
value at `work + oTab`, a word at a time, and a call of the compression
function on them, with its scratch space at `work[SCR]`. -/
def midBlock (key : Nat) : List Instr :=
  [.load .d .r9 .r19 key, .store .d .r9 .r19 oKey, .load .d .r9 .r19 (key + 8), .store .d .r9 .r19 (oKey + 8),
      .li .r9 0] ++ (List.range 6).map (fun i => .store .d .r9 .r19 (oKey + 16 + 8 * i)) ++
    (List.range 8).flatMap (fun k =>
      [.lis .r9 (Spec.Sha256.H0[k]!.extractLsb' 16 16), .ori .r9 .r9 (Spec.Sha256.H0[k]!.extractLsb' 0 16),
        .store .w .r9 .r19 (oTab + 4 * k)]) ++
    [.addi .r3 .r19 oTab, .addi .r4 .r19 oKey, .li .r5 1, .addi .r6 .r19 oScr]

def midPrep (key : Nat) : Prog isa :=
  .seq (.block (midBlock key)) (.call "vg_sha256_compress" Impl.Sha256.PPC64LE.compress)

/-- Where `prep` keeps `r3`–`r5`: after the table, before the lanes. -/
def oArgs : Nat := 3184

/-- `midPrep` for the key at `PK.seed`'s place in `scratch`, `oPkSeed`,
keeping `r3`–`r5` (at `work + oArgs`) besides the registers the calling
convention preserves: what the functions the Rust code calls run before the
trees (`Shake.Fns.prep`). -/
def prep (key : Nat) : Prog isa :=
  .seq (.block [.store .d .r3 .r19 oArgs, .store .d .r4 .r19 (oArgs + 8), .store .d .r5 .r19 (oArgs + 16)])
    (.seq (midPrep key)
      (.block [.load .d .r3 .r19 oArgs, .load .d .r4 .r19 (oArgs + 8), .load .d .r5 .r19 (oArgs + 16)]))

/-- The caller's hash value after the key's block, at `work + oTab`, to
`work[MID]`. -/
def tabCopy : List Instr :=
  (List.range 4).flatMap fun i => [.load .d .r9 .r24 (oTab + 8 * i), .store .d .r9 .r24 (oMid + 8 * i)]

/-- A call of the compression function on the hash value at `work[st]`, the
blocks at `work[buf]`, `r5` of them. -/
def compressAt (st buf : Nat) (nblk : Instr) : Prog isa :=
  .seq (.block [.addi .r3 .r24 st, .addi .r4 .r24 buf, nblk, .addi .r6 .r24 oScr])
    (.call "vg_sha256_compress" Impl.Sha256.PPC64LE.compress)

/-- The padding: zero the `8·nb` doublewords of the blocks, store `0x80` at
`len − 26` and the bit length `8·(len + 38)`, big-endian, at `64·nb − 8`. -/
def padding : Prog isa :=
  .seq (.block [.li .r9 0, .addi .r12 .r24 oBuf, .lsl .r10 .r23 3])
    (.seq (.loop (.block [.store .d .r9 .r12 0, .addi .r12 .r12 8, .subi .r10 .r10 1])
        (.nonzero .d .r10))
      (.block [.add .r12 .r24 .r22, .subi .r12 .r12 (26 - oBuf), .li .r9 0x80, .stb .r9 .r12 0,
        .lsl .r12 .r23 6, .add .r12 .r24 .r12, .subi .r12 .r12 (8 - oBuf),
        .addi .r9 .r22 38, .lsl .r9 .r9 3, .li .r10 0, .storeRev .d .r9 .r12 .r10]))

/-- The index in the lane of byte `j < 22` of `ADRSᶜ`: `ADRS` is at 16. -/
def adrsIdx (j : Nat) : Nat := if j = 0 then 19 else if j < 9 then 23 + j else if j = 9 then 35 else 26 + j

/-- `ADRSᶜ` of the lane at `r20` to `work[BUF]`: its bytes 0 and 9 a byte at
a time, its bytes 1–8 (`ADRS[8 : 16]`) as a doubleword, 10–13 as a word and
14–21 as a doubleword. A doubleword's displacement is a multiple of 4, so the
two stores of doublewords, at offsets 1 and 14, take their address in `r12`. -/
def adrsC : List Instr :=
  [.lbz .r9 .r20 19, .stb .r9 .r24 oBuf,
    .load .d .r9 .r20 24, .addi .r12 .r24 (oBuf + 1), .store .d .r9 .r12 0,
    .lbz .r9 .r20 35, .stb .r9 .r24 (oBuf + 9),
    .load .w .r9 .r20 36, .store .w .r9 .r24 (oBuf + 10),
    .load .d .r9 .r20 40, .addi .r12 .r24 (oBuf + 14), .store .d .r9 .r12 0]

/-- The hash value after the key's block to `work[ST]`, and `ADRSᶜ` of the
lane at `r20` to `work[BUF]`. -/
def laneHead : List Instr :=
  (List.range 4).flatMap (fun i => [.load .d .r9 .r24 (oMid + 8 * i), .store .d .r9 .r24 (oSt + 8 * i)]) ++ adrsC

/-- `M`, `(len − 48) / 8` doublewords from `r20 + 48`, to `work[BUF + 22]`. -/
def msgCopy : Prog isa :=
  .seq (.block [.subi .r10 .r22 48, .lsr .d .r10 .r10 3, .addi .r11 .r20 48,
      .addi .r12 .r24 (oBuf + 22)])
    (.loop (.block [.load .d .r9 .r11 0, .store .d .r9 .r12 0, .addi .r11 .r11 8, .addi .r12 .r12 8,
      .subi .r10 .r10 1]) (.nonzero .d .r10))

/-- The first four words of the hash value at `work[ST]`, big-endian, to the
lane's output, at 48; then the next lane's address. -/
def out : List Instr :=
  (List.range 4).flatMap (fun i =>
    [.load .w .r10 .r24 (oSt + 4 * i), .li .r9 (48 + 4 * i), .storeRev .w .r10 .r20 .r9]) ++
    [.add .r20 .r20 .r21]

/-- A lane. -/
def lane : Prog isa :=
  .seq (.block laneHead) (.seq msgCopy (.seq (compressAt oSt oBuf (mov .r5 .r23)) (.block out)))

/-- `thash4` over the compression function. -/
def thash4 : Prog isa :=
  .seq (.block (save ++ args ++ tabCopy))
    (.seq padding
      (.seq lane (.seq lane (.seq lane (.seq lane (.block restore))))))

/-- `thash1`: `thash4`'s first lane alone, for the hashes whose other lanes
no one reads (`T_len` and the authentication path in verification). -/
def thash1 : Prog isa :=
  .seq (.block (save ++ args ++ tabCopy)) (.seq padding (.seq lane (.block restore)))

end VG.Impl.SlhDsa.PPC64LE.Thash4Sha2
