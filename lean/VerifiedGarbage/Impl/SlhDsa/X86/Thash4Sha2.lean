module

public import VerifiedGarbage.Impl.SlhDsa.X86.Layout

/-!
# SLH-DSA on x86 (32-bit): four SHA-256 tweakable hashes, for the SHA2 parameter sets

`thash4(lanes, stride, len, ks)`, cdecl, with `work` in `ebx`, of the SHA2
parameter sets of security category 1 (`n = 16`): for each lane `k`, whose
message is `PK.seed ‖ ADRS ‖ M` (`len` bytes at `lanes + k·stride`), it
writes `Trunc_n(SHA-256(PK.seed ‖ toByte(0, 64 − n) ‖ ADRSᶜ ‖ M))` to the `n`
bytes at `lanes + k·stride + n + 32`, over the start of `M` (FIPS 205
§11.2.1). The hash value of SHA-256 after the first block,
`PK.seed ‖ toByte(0, 48)`, is the 32 bytes at `work + 1600`, which the
caller computed once for the key (and the code only reads): the code hashes,
from it, the rest of each lane's padded message, `ADRSᶜ ‖ M` with SHA-256's
padding for a message of `64 + 22 + |M|` bytes, `nb = (len + 46) / 64`
blocks (`|M| = len − 48`), and does not read the lane's own `PK.seed`. It
does not use `ks`.

`thash1`, with the same arguments, hashes lane 0 alone (its other lanes'
outputs are not written).

The lanes are hashed one after the other. For each, the code
* zeroes the `nb` blocks at `work[BUF]`, 16 bytes at a time from `xmm0`;
* copies the hash value after the key's block to `work[ST]`, 16 bytes at a
  time through `xmm1`;
* forms `ADRSᶜ = ADRS[3] ‖ ADRS[8 : 16] ‖ ADRS[19] ‖ ADRS[20 : 32]` at the
  start of the blocks, with two byte and five doubleword moves;
* copies `M` after it, 16 bytes at a time through `xmm1` (`|M|` is a
  positive multiple of 16);
* stores the padding's byte `0x80` after `M`, and the low doubleword of the
  bit length `8·(len + 38)`, big-endian, in the last four bytes of the
  blocks (its high doubleword, and the bytes between, are the zeros);
* calls the compression function `compress(work + ST, work + BUF, nb,
  work + SCR)`, a variant's (`Proof/Variants/Sha256/X86.lean`);
* and writes the first four words of the hash value, big-endian, to the
  lane's output.

Registers: `ebx` = `work`, `esi` = the lane, `edi` = `len`, all three kept
by the compression function (`ebp` is left for frame records); `eax` the
message's next 16 bytes, and with `ecx` and `edx` the call's arguments
(`ebx` is the second, `work + BUF`); `xmm0` (zero) and `xmm1`
temporaries. Every address
and branch depends only on the pointers, `stride` and `len`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Thash4Sha2

open VG.X86

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

/-- Where things are in `work`: the blocks (10, the most a message `LenOk`
allows takes), the hash value, the compression function's working space,
and the hash value after `PK.seed`'s block. -/
def oBuf : Nat := 0
def oSt : Nat := 640
def oScr : Nat := 672
def oMid : Nat := 1600

/-- The arguments, in the leaf's body. -/
def aLanes : MemOp := argAt 0
def aStride : MemOp := argAt 1
def aLen : MemOp := argAt 2

/-- `esi` = lane 0, `edi` = `len`. -/
def start : List Instr := [.mov .esi (.mem aLanes), .mov .edi (.mem aLen)]

/-- `r ← nb = (len + 46) / 64`. -/
def nbOf (r : Reg) : List Instr := [.mov r (.reg .edi), .alu .add r (.imm 46), .shift .shr r 6]

/-- `ecx` = the 16-byte rows of the blocks, `edx` = the blocks, `xmm0` = 0. -/
def zeroInit : List Instr :=
  nbOf .ecx +++ [.imul3 .ecx .ecx 4, .mov .edx (.reg .ebx), .xop (.bin .pxor .xmm0 .xmm0)]

/-- A row of the blocks zeroed. -/
def zeroBody : List Instr := [.movdquStore (at_ .edx 0) .xmm0, .alu .add .edx (.imm 16), .alu .sub .ecx (.imm 1)]

/-- The hash value after the key's block to `work[ST]`, through `xmm1`. -/
def midCopy : List Instr :=
  [.movdquLoad .xmm1 (at_ .ebx oMid), .movdquStore (at_ .ebx oSt) .xmm1,
    .movdquLoad .xmm1 (at_ .ebx (oMid + 16)), .movdquStore (at_ .ebx (oSt + 16)) .xmm1]

/-- `ADRSᶜ` of the lane (its address at `esi + 16`) to the start of the blocks. -/
def adrsC : List Instr :=
  [.movzx8 .eax (at_ .esi 19), .store8 (at_ .ebx 0) .al] +++ copyWords .ebx 1 .esi 24 2 +++
    [.movzx8 .eax (at_ .esi 35), .store8 (at_ .ebx 9) .al] +++ copyWords .ebx 10 .esi 36 3

/-- `ecx` = the 16-byte rows of `M`, `eax` = `M`, `edx` = where it goes. -/
def msgInit : List Instr :=
  [.mov .ecx (.reg .edi), .alu .sub .ecx (.imm 48), .shift .shr .ecx 4, .mov .eax (.reg .esi),
    .alu .add .eax (.imm 48), .mov .edx (.reg .ebx), .alu .add .edx (.imm 22)]

/-- A row of `M` copied, through `xmm1`. -/
def msgBody : List Instr :=
  [.movdquLoad .xmm1 (at_ .eax 0), .movdquStore (at_ .edx 0) .xmm1, .alu .add .eax (.imm 16),
    .alu .add .edx (.imm 16), .alu .sub .ecx (.imm 1)]

/-- The padding's `0x80` after `M` (at `edx`), and the low doubleword of the
bit length, big-endian, at the end of the blocks. -/
def pad : List Instr :=
  [.mov .eax (.imm 0x80), .store8 (at_ .edx 0) .al, .mov .eax (.reg .edi), .alu .add .eax (.imm 38),
    .imul3 .eax .eax 8, .bswap .eax] +++ nbOf .ecx +++
  [.imul3 .ecx .ecx 64, .alu .add .ecx (.reg .ebx), .alu .sub .ecx (.imm 4), .store (at_ .ecx 0) .eax]

/-- The arguments of the compression function: `eax` = `work + ST`, `ebx` =
`work + BUF` (`BUF` is 0), `edx` = `nb`, `ecx` = `work + SCR`. -/
def args : List Instr :=
  [.mov .eax (.reg .ebx), .alu .add .eax (.imm (BitVec.ofNat 32 oSt))] +++ nbOf .edx +++
    [.mov .ecx (.reg .ebx), .alu .add .ecx (.imm (BitVec.ofNat 32 oScr))]

/-- The lane's blocks, and the hash value to update, in `work`, and the
arguments of the call. -/
def build : Prog isa :=
  .seq (.block zeroInit)
    (.seq (.loop (.block zeroBody) .ne)
      (.seq (.block (midCopy +++ adrsC +++ msgInit))
        (.seq (.loop (.block msgBody) .ne) (.block (pad +++ args)))))

/-- The first four words of the hash value, big-endian, to the lane's output. -/
def out : List Instr :=
  (List.range 4).flatMap fun i =>
    [.mov .eax (.mem (at_ .ebx (oSt + 4 * i))), .bswap .eax, .store (at_ .esi (48 + 4 * i)) .eax]

/-- The next lane, setting ZF after the last (`esi = lanes + 4·stride`). -/
def next : List Instr :=
  [.alu .add .esi (.mem aStride), .mov .eax (.mem aStride), .imul3 .eax .eax 4, .alu .add .eax (.mem aLanes),
    .alu .cmp .esi (.reg .eax)]

/-- A lane, with the compression function `code` named `name`. -/
def lane (name : String) (code : Prog isa) : Prog isa :=
  .seq build (.seq (callWith [.ecx, .edx, .ebx, .eax] name code) (.block (out +++ next)))

/-- `thash4` for outputs of 16 bytes, with the compression function `code`
named `name`. -/
def thash4 (name : String) (code : Prog isa) : Prog isa :=
  leaf (.seq (.block start) (.loop (lane name code) .ne))

/-- `thash1` for outputs of 16 bytes: lane 0 of `thash4` alone, for the
hashes whose other lanes nothing reads (verification's `T_len`, `T_k` and
the `H`s up an authentication path). Its arguments are `thash4`'s. -/
def thash1 (name : String) (code : Prog isa) : Prog isa :=
  leaf (.seq (.block start) (lane name code))

end VG.Impl.SlhDsa.X86.Thash4Sha2
