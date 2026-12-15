module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Spec.Sha256

/-!
# SLH-DSA on AArch64: four SHA-256 tweakable hashes, for the SHA2 parameter sets

`thash4(in = x0, stride = x1, len = x2, out = x3, work = x4)` of the SHA2
parameter sets of security category 1 (`n = 16`): for each lane `k`, whose
message is `PK.seed′ ‖ ADRS ‖ M` (`len` bytes at `in + k·stride`), it writes
`Trunc_n(SHA-256(PK.seed ‖ toByte(0, 48) ‖ ADRSᶜ ‖ M))` to the `n` bytes at
`in + k·stride + n + 32`, over the start of `M` (FIPS 205 §11.2.1), where
`PK.seed` is the first `n` bytes of lane 0. This is the interface of the
SHAKE `thash4` (`Impl/SlhDsa/AArch64/Thash4.lean`).

The hash value of SHA-256 after the key's block, `PK.seed ‖ toByte(0, 48)`,
is the 32 bytes at `work + 3072`, which the caller computed once for the key
(`Proof/SlhDsa/AArch64/Thash4Contract.lean`): the code copies it to
`work[MID]` and does not read the lanes' own `PK.seed`. Then it builds the
padding of the lanes' messages, which all have `len`
bytes: the rest of each, `ADRSᶜ ‖ M`, is hashed after the key's block as the
end of a message of `64 + 22 + |M|` bytes, in `nb = (len + 46) / 64`
blocks at `work[BUF]`, of which it zeroes all `8·nb` quadwords, then
stores `0x80` after the message's place (at `22 + |M| = len − 26`) and the
bit length `8·(len + 38)`, big-endian, in the last eight bytes. For each lane,
it copies the hash value at `work[MID]` to `work[ST]` with two 16-byte moves,
matching the SHA-2 compression function’s state loads. It copies `ADRSᶜ`
(`ADRS[3] ‖ ADRS[8 : 16] ‖ ADRS[19] ‖ ADRS[20 : 32]`, at `n` in the lane)
with two byte, two quadword and a word move, and `M` a quadword at a time
(`|M| = len − 48`, a positive multiple of 8), over the start of the blocks, which keeps the padding, compresses the
blocks into `work[ST]`, and writes the first four words of the hash value,
big-endian, to its output.

The compression function (`compress(state = x0, blocks = x1, n = x2, scratch
= x3)`, `Proof/Sha256/AArch64/Contract.lean`) is the variant's, with its
scratch space at `work[SCR]`; it keeps `x19`–`x28`, which hold the code's
variables: `x19` = `work`, `x20` = the lane's address, `x21` = `stride`,
`x22` = `len`, `x23` = `nb`, `x24` = lanes remaining. Their caller's values, and the return address,
which each call replaces, are saved in `work[SAVE]` and restored at the end.
The only branches are the loops' (`cbnz` on counters that depend only on
`len`), and every address is a register that depends only on the pointers,
`stride` and `len`, plus an immediate.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Thash4Sha2

open VG.AArch64

/-- Where things are in `work`: the blocks (10, the most a message the
family takes needs), the lane's hash value, the hash value after the key's
block, the compression function's scratch space and the saved registers;
and the caller's table, the hash value after the key's block. -/
def oBuf : Nat := 0
def oSt : Nat := 704
def oMid : Nat := 736
def oScr : Nat := 768
def oSave : Nat := 880
def oTab : Nat := 3072

/-- `mov d, n` (as `add d, n, #0`). -/
def mov (d n : Reg) : Instr := .addImm .x d n 0

/-- The registers the code keeps its variables in, and the return address,
in their order in `work[SAVE]`. -/
def saved : List Reg := [.x19, .x20, .x21, .x22, .x23, .x30, .x24]

/-- Save them, with `work` in `x4`. -/
def save : List Instr := (List.range 7).map fun i => .str .x (saved.getD i .x19) .x4 (oSave + 8 * i)

/-- Restore them from `work` in `x19` (`x19`, the base, last). -/
def restore : List Instr :=
  (List.range 6).map (fun i => .ldr .x (saved.getD (i + 1) .x19) .x19 (oSave + 8 * (i + 1))) ++
    [.ldr .x .x19 .x19 oSave]

/-- Keep the arguments, with `nb = (len + 46) / 64` in `x23`. -/
def args : List Instr :=
  [mov .x19 .x4, mov .x20 .x0, mov .x21 .x1, mov .x22 .x2, .addImm .x .x23 .x2 46, .lsr .x .x23 .x23 6]

/-- SHA-256's initial hash value as two words in a quadword: words `2i` and
`2i + 1`, little-endian. -/
def h0q (i : Nat) : BitVec 64 :=
  [Spec.Sha256.H0[1] ++ Spec.Sha256.H0[0], Spec.Sha256.H0[3] ++ Spec.Sha256.H0[2],
    Spec.Sha256.H0[5] ++ Spec.Sha256.H0[4], Spec.Sha256.H0[7] ++ Spec.Sha256.H0[6]].getD i 0

/-- `x9 ← v`, four 16-bit pieces. -/
def movQ (v : BitVec 64) : List Instr :=
  [.movz .x .x9 (v.extractLsb' 0 16) 0, .movk .x .x9 (v.extractLsb' 16 16) 1,
    .movk .x .x9 (v.extractLsb' 32 16) 2, .movk .x .x9 (v.extractLsb' 48 16) 3]

/-- Where `midPrep` builds the key's block in `work`. -/
def oKey : Nat := 640

/-- The table `thash4` reads, for the 16-byte key at `x19 + key`, with
`work` at `x19`, which the functions the Rust code calls compute once: the
key's block (the key, then 48 zeros) at `work[KEY]`, SHA-256's initial hash
value at `work + oTab`, and a call of the compression function `name` (code
`code`) on them, with its scratch space at `work[SCR]`. -/
def midBlock (key : Nat) : List Instr :=
  [.ldr .x .x9 .x19 key, .str .x .x9 .x19 oKey, .ldr .x .x9 .x19 (key + 8), .str .x .x9 .x19 (oKey + 8),
      .movz .x .x9 0 0] ++ (List.range 6).map (fun i => .str .x .x9 .x19 (oKey + 16 + 8 * i)) ++
    (List.range 4).flatMap (fun i => movQ (h0q i) ++ [.str .x .x9 .x19 (oTab + 8 * i)]) ++
    [.addImm .x .x0 .x19 oTab, .addImm .x .x1 .x19 oKey, .movz .x .x2 1 0, .addImm .x .x3 .x19 oScr]

def midPrep (key : Nat) (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block (midBlock key)) (.call name code)

/-- Where `prep` keeps `x0`–`x2`: after the table, before the lanes. -/
def oArgs : Nat := 3104

/-- `midPrep` for the key at `PK.seed`'s place in `scratch`, `oPkSeed`, keeping
`x0`–`x2` (at `work + oArgs`) besides the registers the calling convention
preserves: what the functions the Rust code calls run before the trees
(`Shake.Fns.prep`). -/
def prep (key : Nat) (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block [.str .x .x0 .x19 oArgs, .str .x .x1 .x19 (oArgs + 8), .str .x .x2 .x19 (oArgs + 16)])
    (.seq (midPrep key name code)
      (.block [.ldr .x .x0 .x19 oArgs, .ldr .x .x1 .x19 (oArgs + 8), .ldr .x .x2 .x19 (oArgs + 16)]))

/-- The caller's hash value after the key's block, at `work + oTab`, to
`work[MID]`. -/
def midCopy : List Instr :=
  (List.range 4).flatMap fun i => [.ldr .x .x9 .x19 (oTab + 8 * i), .str .x .x9 .x19 (oMid + 8 * i)]

/-- A call of the compression function `name` (code `code`) on the hash
value at `work[st]`, the blocks at `work[buf]`, `x2` of them. -/
def compressAt (st buf : Nat) (nblk : Instr) (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block [.addImm .x .x0 .x19 st, .addImm .x .x1 .x19 buf, nblk, .addImm .x .x3 .x19 oScr])
    (.call name code)

/-- The padding: zero the `8·nb` quadwords of the blocks, store `0x80` at
`len − 26` and the bit length `8·(len + 38)`, big-endian, at `64·nb − 8`. -/
def padding : Prog isa :=
  .seq (.block [.movz .x .x9 0 0, .addImm .x .x12 .x19 oBuf, .lsl .x .x10 .x23 3])
    (.seq (.loop (.block [.str .x .x9 .x12 0, .addImm .x .x12 .x12 8, .subImm .x .x10 .x10 1])
        (.nonzero .x .x10))
      (.block [.add .x .x12 .x19 .x22, .subImm .x .x12 .x12 (26 - oBuf), .movz .x .x9 0x80 0, .strb .x9 .x12 0,
        .lsl .x .x12 .x23 6, .add .x .x12 .x19 .x12, .subImm .x .x12 .x12 (8 - oBuf),
        .addImm .x .x9 .x22 38, .lsl .x .x9 .x9 3, .rev .x9 .x9, .str .x .x9 .x12 0]))

/-- The index in the lane of byte `j < 22` of `ADRSᶜ`: `ADRS` is at 16. -/
def adrsIdx (j : Nat) : Nat := if j = 0 then 19 else if j < 9 then 23 + j else if j = 9 then 35 else 26 + j

/-- `ADRSᶜ` of the lane at `x20` to `work[BUF]`: its bytes 0 and 9 a byte at
a time, its bytes 1–8 (`ADRS[8 : 16]`) as a quadword, 10–13 as a word and
14–21 as a quadword, the stores' addresses in `x12`. -/
def adrsC : List Instr :=
  [.ldrb .x9 .x20 19, .strb .x9 .x19 oBuf,
    .ldr .x .x9 .x20 24, .addImm .x .x12 .x19 (oBuf + 1), .str .x .x9 .x12 0,
    .ldrb .x9 .x20 35, .strb .x9 .x19 (oBuf + 9),
    .ldr .w .x9 .x20 36, .addImm .x .x12 .x19 (oBuf + 10), .str .w .x9 .x12 0,
    .ldr .x .x9 .x20 40, .addImm .x .x12 .x19 (oBuf + 14), .str .x .x9 .x12 0]

/-- The hash value after the key's block to `work[ST]`, and `ADRSᶜ` of the
lane at `x20` to `work[BUF]`. -/
def laneHead : List Instr :=
  (List.range 2).flatMap (fun i => [.ldrq .v16 .x19 (oMid + 16 * i), .strq .v16 .x19 (oSt + 16 * i)]) ++ adrsC

/-- `M`, `(len − 48) / 8` quadwords from `x20 + 48`, to `work[BUF + 22]`. -/
def msgCopy : Prog isa :=
  .seq (.block [.subImm .x .x10 .x22 48, .lsr .x .x10 .x10 3, .addImm .x .x11 .x20 48,
      .addImm .x .x12 .x19 (oBuf + 22)])
    (.loop (.block [.ldr .x .x9 .x11 0, .str .x .x9 .x12 0, .addImm .x .x11 .x11 8, .addImm .x .x12 .x12 8,
      .subImm .x .x10 .x10 1]) (.nonzero .x .x10))

/-- The first four words of the hash value at `work[ST]`, big-endian, to the
lane's output, at 48; then the next lane's address. -/
def out : List Instr :=
  (List.range 4).flatMap (fun i => [.ldr .w .x9 .x19 (oSt + 4 * i), .rev32 .x9 .x9, .str .w .x9 .x20 (48 + 4 * i)]) ++
    [.add .x .x20 .x20 .x21]

/-- A lane. -/
def lane (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block laneHead) (.seq msgCopy (.seq (compressAt oSt oBuf (mov .x2 .x23) name code) (.block out)))

/-- `thash4` over the compression function `name` (code `code`). -/
def thash4 (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block (save ++ args ++ midCopy))
    (.seq padding (.seq (.block [.movz .x .x24 4 0])
      (.seq (.loop (.seq (lane name code) (.block [.subImm .x .x24 .x24 1])) (.nonzero .x .x24))
        (.block restore))))

/-- `thash1` over the compression function `name` (code `code`): `thash4`'s
first lane alone, for the hashes whose other lanes no one reads (`T_len` and
the authentication path in verification). -/
def thash1 (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block (save ++ args ++ midCopy)) (.seq padding (.seq (lane name code) (.block restore)))

/-- Verification uses two lanes for F and one for longer inputs. -/
def narrow (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block (save ++ args ++ midCopy)) (.seq padding
    (.seq (.block [.subImm .x .x24 .x22 64])
      (.seq (.ite (.nonzero .x .x24) (.block [.movz .x .x24 1 0]) (.block [.movz .x .x24 2 0]))
        (.seq (.loop (.seq (lane name code) (.block [.subImm .x .x24 .x24 1])) (.nonzero .x .x24))
          (.block restore)))))

end VG.Impl.SlhDsa.AArch64.Thash4Sha2
