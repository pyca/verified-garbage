module

public import VerifiedGarbage.Impl.Sha3.X86_64
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Layout

/-!
# SLH-DSA on x86-64: four SHAKE256 hashes, one after the other

The baseline implementation of `thash4` (`Impl/SlhDsa/X86_64/Thash4.lean` has
its arguments), for CPUs without AVX2: a loop over the lanes, each hashed in
the Keccak state at `work[0..200)`, permuted by the scalar Keccak-f[1600]
(`vg_keccak_f1600`, with its 512 bytes of working space at
`work[200..712)`). A lane's pass zeroes the state, XORs the message into it a
word at a time, permuting it after each 17th (136 bytes, SHAKE256's rate),
XORs SHAKE's suffix `0x1f` into the next word and `0x80` into the block's last
byte, permutes it, and copies its first `n` bytes to the output.

Registers: `rdi` = `work` and `rsi` = its working space, which the permutation
returns unchanged; `rbx` = the number of lanes done, `r12` = the lane, `r13` =
`stride`, `r14` = `len`, `r15` = the position in the message, whose callers'
values are saved in `work[712..752)` and restored at the end; and `rcx` = the
position in the block, zero after a permutation. Every address and branch
depends only on the pointers, `stride` and `len`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Thash4Base

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

/-- Where the permutation's working space and the saved registers are, in
`work`. -/
def oKs : Nat := 200
def oSave : Nat := 712

/-- The registers the code uses that the calling convention preserves, saved
in `work[oSave]`. -/
def saved : List Reg := [.rbx, .r12, .r13, .r14, .r15]

/-- Save the registers, and set those that hold for every lane, and the first
lane's. -/
def pro : List Instr :=
  (List.range 5).map (fun i => .store (at_ .r8 (oSave + 8 * i)) (saved.getD i .rbx)) ++
  [.mov32 .rbx (.imm 0), .mov .r12 (.reg .rdi), .mov .r13 (.reg .rsi), .mov .r14 (.reg .rdx),
    .mov .rdi (.reg .r8), .mov .rsi (.reg .r8), .alu .add .rsi (.imm (BitVec.ofNat 32 oKs))]

/-- Restore them. -/
def epi : List Instr :=
  (List.range 5).map fun i => .mov (saved.getD i .rbx) (.mem (at_ .rdi (oSave + 8 * i)))

/-- The state permuted. -/
def permute : Prog isa := .call "vg_keccak_f1600" Impl.Sha3.X86_64.permute

/-- `[rdi + rcx]`: the next word of the block. -/
def blockAt : MemOp := { base := .rdi, index := some .rcx, scale := 1 }

/-- The next word of the message XORed into the state, which is permuted if
the word completed the block; and ZF set if it was the message's last. -/
def word : Prog isa :=
  .seq (.block [.mov .rax (.mem { base := .r12, index := some .r15, scale := 1 }), .alu .xor .rax (.mem blockAt),
      .store blockAt .rax, .alu .add .r15 (.imm 8), .alu .add .rcx (.imm 8), .alu .cmp .rcx (.imm 136)])
    (.seq (.ite .ne (.block []) (.seq permute (.block [.mov32 .rcx (.imm 0)])))
      (.block [.alu .cmp .r15 (.reg .r14)]))

/-- The padding: `0x1f` XORed into the next word, and `0x80` into the block's
last byte. -/
def pad : List Instr :=
  [.mov32 .rax (.imm 0x1f), .alu .xor .rax (.mem blockAt), .store blockAt .rax,
    .movImm64 .rax 0x8000000000000000, .alu .xor .rax (.mem (at_ .rdi 128)), .store (at_ .rdi 128) .rax]

/-- The first `n` bytes of the state to the lane's output, at `n + 32`. -/
def out (n : Nat) : List Instr := copyWords .r12 (n + 32) .rdi 0 (n / 8)

/-- The lane in `r12`, and `rest` after it. -/
def lane (n : Nat) (rest : List Instr) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm 0)]) (.seq (zeroLoop .rdi 25)
    (.seq (.block [.mov32 .r15 (.imm 0), .mov32 .rcx (.imm 0)]) (.seq (.loop word .ne)
      (.seq (.block pad) (.seq permute (.block (out n ++ rest)))))))

/-- The next lane, setting ZF after the last. -/
def next : List Instr := [.alu .add .r12 (.reg .r13), .alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 4)]

/-- The baseline `thash4` for outputs of `n` bytes. -/
def thash4 (n : Nat) : Prog isa :=
  .seq (.block pro) (.seq (.loop (lane n next) .ne) (.block epi))

end VG.Impl.SlhDsa.X86_64.Thash4Base
