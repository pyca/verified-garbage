module

public import VerifiedGarbage.Impl.Sha3.X86
public import VerifiedGarbage.Impl.SlhDsa.X86.Layout

/-!
# SLH-DSA on x86 (32-bit): four SHAKE256 hashes

`thash4(lanes, stride, len)`, cdecl, with `work` in `ebx`, computes
`SHAKE256(Mₖ, 8n)` of four messages of the same length, `Mₖ` the `len`
bytes at `lanes + k·stride`, to the `n` bytes at
`lanes + k·stride + n + 32`, for `k` from 0 to 3: every `F`, `H`, `PRF` and
`T_ℓ` of the SHAKE parameter sets is one lane of it. `len` is a positive
multiple of 8, and so is `n` (16 or 32), which the code is built for. Each
lane is `PK.seed ‖ ADRS ‖ M` and its output goes over the start of `M`.

The lanes are hashed one after the other, each in the Keccak state at
`work[0..200)`, permuted by `vg_keccak_f1600` (`Impl.Sha3.X86.permute`)
with `work[200..712)` as its working space. The code zeroes the state
(16 bytes at a time from `xmm0`, `zeroWords`), then
XORs the message into it a block at a time: each block's 17 rows of 8 bytes
at the state's fixed offsets, each row only if the message has a word left
for it (`absorbRow`), so that every store is at a known offset from `ebx`;
and permutes the state after each complete block. Then it XORs SHAKE's
suffix `0x1f` into the row after the message (one of 17 at fixed offsets),
`0x80` into the block's last byte, permutes the state, and copies its first
`n` bytes to the output.

Registers: `ebx` = `work`, `esi` = the lane, `edi` = the message's next
block, `edx` = the bytes of it left, computed again from `len`, `esi` and
`edi` after each permutation (which keeps `edx` in no contract), so that
`ebp` is left for frame records; the arguments are read from the stack,
which the code never writes but through its frames. Every address and branch
depends only on the pointers, `stride` and `len`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Thash4

open VG.X86

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

/-- Where the permutation's working space is, in `work`. -/
def oKs : Nat := 200

/-- The size of `work`. -/
def workLen : Nat := 2400

/-- The arguments, in the leaf's body. -/
def aLanes : MemOp := argAt 0
def aStride : MemOp := argAt 1
def aLen : MemOp := argAt 2
def aKs : MemOp := argAt 3

/-- The state zeroed (`eax` too). -/
def zero : List Instr := zeroWords .ebx 0 50

/-- Row `r` of the block at `edi` XORed into the state, through `eax`. -/
def xorRow (r : Nat) : List Instr :=
  (List.range 2).flatMap fun h =>
    [.mov .eax (.mem (at_ .edi (8 * r + 4 * h))), .alu .xor .eax (.mem (at_ .ebx (8 * r + 4 * h))),
      .store (at_ .ebx (8 * r + 4 * h)) .eax]

/-- Row `r`, if the message has a word for it: `edx ≥ 8(r + 1)`. -/
def absorbRow (r : Nat) : Prog isa :=
  .seq (.block [.alu .cmp .edx (.imm (BitVec.ofNat 32 (8 * (r + 1))))]) (.ite .ae (.block (xorRow r)) (.block []))

/-- The rows of a block. -/
def absorbRows : Nat → Prog isa
  | 0 => .block []
  | r + 1 => .seq (absorbRows r) (absorbRow r)

/-- `vg_keccak_f1600(work, ks)`. -/
def permuteCall : Prog isa :=
  .seq (.block [.mov .eax (.reg .ebx), .mov .ecx (.mem aKs)])
    (callWith [.ecx, .eax] "vg_keccak_f1600" Impl.Sha3.X86.permute)

/-- A block: its rows; then, if it was complete, the permutation and the
next block, with the bytes left `len - (edi - esi)`, setting CF = 0 to go
on (`cmp edx, 0`), and otherwise CF = 1 from the comparison. -/
def block : Prog isa :=
  .seq (absorbRows 17)
    (.seq (.block [.alu .cmp .edx (.imm 136)])
      (.ite .ae
        (.seq permuteCall
          (.block [.alu .add .edi (.imm 136), .mov .edx (.mem aLen), .alu .add .edx (.reg .esi),
            .alu .sub .edx (.reg .edi), .alu .cmp .edx (.imm 0)]))
        (.block [])))

/-- SHAKE's suffix `0x1f` XORed into row `r`, if the message ended there:
`edx = 8r`. -/
def padRow (r : Nat) : Prog isa :=
  .seq (.block [.alu .cmp .edx (.imm (BitVec.ofNat 32 (8 * r)))])
    (.ite .e
      (.block [.mov .eax (.mem (at_ .ebx (8 * r))), .alu .xor .eax (.imm 0x1f), .store (at_ .ebx (8 * r)) .eax])
      (.block []))

/-- The suffixes of the rows. -/
def padRows : Nat → Prog isa
  | 0 => .block []
  | r + 1 => .seq (padRows r) (padRow r)

/-- The padding: the suffix, and `0x80` in the block's last byte. -/
def pad : Prog isa :=
  .seq (padRows 17)
    (.block [.mov .eax (.mem (at_ .ebx 132)), .alu .xor .eax (.imm 0x80000000), .store (at_ .ebx 132) .eax])

/-- The first `n` bytes of the state to the lane's output, at `n + 32`. -/
def extract (n : Nat) : List Instr := copyWords .esi (n + 32) .ebx 0 (n / 4)

/-- A lane: the state zeroed, the message absorbed, the padding, the
permutation, the output; then the next lane, setting ZF after the last
(`esi = lanes + 4·stride`). -/
def lane (n : Nat) : Prog isa :=
  .seq (.block (zero +++ [.mov .edi (.reg .esi), .mov .edx (.mem aLen)]))
    (.seq (.loop block .ae)
      (.seq pad
        (.seq permuteCall
          (.block (extract n +++
            [.alu .add .esi (.mem aStride), .mov .eax (.mem aStride), .imul3 .eax .eax 4,
              .alu .add .eax (.mem aLanes), .alu .cmp .esi (.reg .eax)])))))

/-- `thash4` for outputs of `n` bytes. -/
def thash4 (n : Nat) : Prog isa :=
  leaf (.seq (.block [.mov .esi (.mem aLanes)]) (.loop (lane n) .ne))

end VG.Impl.SlhDsa.X86.Thash4
