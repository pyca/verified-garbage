module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead`, with AVX-512

`masksAhead(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8)` permutes
eight Keccak states five times. The first absorbs the 680 bytes at `msg` (five
blocks of SHAKE256's 136 bytes) from the zero state, and is then written to
`st`; states 1 to 7 squeeze the first 680 bytes of SHAKE256 of the seven seeds
of `ExpandMask` from the counter `κ`, that of `κ + k - 1` to `out + 680 k`. The 64
bytes at `rho` are `ρ″`, and the 8 bytes after them are `κ`. The first 680 bytes at
`out` are written too, and mean nothing.

Signing calls it with the message of an attempt's commitment hash as `msg` and
the counter of the next attempt, so that the next attempt's masks cost no
permutations of their own.

The padded seed is lanes 0 to 7, of `ρ″`, lane 8, of the counter's two bytes
and SHAKE's suffix `0x1f`, and lane 16, of the last bit of the padding. The
states, their working space and the pointers are those of `Shake34`.

Every address is a pointer plus a constant, and the only branches are the
loops', so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Ahead

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb rcTable)
open VG.Impl.Sha3.X86_64.Shake34 (sOff zero)

/-- The pointers: `r11` to the message, `r8` to the output, `r9` to the first
state's result, `rdi` to the first four states, `rsi` to the four after them and
`rcx` to the end of the table of the round constants, after those; `r10` to the seed. -/
def args : List Instr :=
  [.mov .r10 (.reg .rdi), .mov .r11 (.reg .rsi), .mov .r9 (.reg .rcx), .mov .rdi (.reg .r8), .mov .rsi (.reg .r8),
    .alu .add .rsi (.imm 800), .mov .rcx (.reg .r8), .alu .add .rcx (.imm 2368), .mov .r8 (.reg .rdx)]

/-- `rax` to lane `i` of the seven states of the seeds, and 0 to that of the first. -/
def lane7 (i : Nat) : List Instr :=
  [.vop (.vmovq .xmm1 .rax), .vop (.vpbroadcastq .l256 .xmm1 .xmm1), Impl.Sha3.X86_64.X4.st .rdi i .xmm1,
    Impl.Sha3.X86_64.X4.st .rdi (25 + i) .xmm1,
    .store (at_ .rdi (sOff 0 i)) .rdx]

/-- The first state, zero, and the padded seeds. -/
def absorb : List Instr :=
  vb .vpxor .xmm0 .xmm0 .xmm0 :: (zero 0 ++ zero 1 ++ [.mov32 .rdx (.imm 0)] ++
    (List.range 8).flatMap (fun i => .mov .rax (.mem (at_ .r10 (8 * i))) :: lane7 i) ++
    .movImm64 .rax 0x8000000000000000 :: lane7 16 ++
    [.mov .rax (.mem (at_ .r10 64)), .alu .add .rax (.imm 0x1f0000)] ++
    (List.range 7).flatMap (fun k => [.store (at_ .rdi (sOff (k + 1) 8)) .rax, .alu .add .rax (.imm 1)]))

/-- A block of the message to the first state: each lane with the four states', of which it changes
the first, so that the permutation loads what one store wrote. -/
def xorBlock : List Instr :=
  (List.range 17).flatMap fun i =>
    [.vmovqLoad .xmm1 (at_ .r11 (8 * i)), Impl.Sha3.X86_64.X4.vbl .vpxor .xmm1 .xmm1 .rdi i, Impl.Sha3.X86_64.X4.st .rdi i .xmm1]

/-- The first 136 bytes of each state to the block of its output at `r8`. -/
def extract : List Instr :=
  (List.range 2).flatMap fun g => Impl.Sha3.X86_64.X4.unzip4 .rdi .r8 (800 * g) (2720 * g) 680 4

/-- Absorb a block, permute the states with `perm`, and write a block of each output. -/
def block (perm : Prog isa) : Prog isa :=
  .seq (.block (xorBlock ++ ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm 1600)] : List Instr)))
    (.seq perm
      (.block (extract ++ ([.alu .add .r8 (.imm 136), .alu .add .r11 (.imm 136), .alu .sub .r10 (.imm 1)] : List Instr))))

/-- The first state to `st`. -/
def result : List Instr :=
  (List.range 25).flatMap fun i => [.mov .rax (.mem (at_ .rdi (sOff 0 i))), .store (at_ .r9 (8 * i)) .rax]

/-- `vg_mldsa_masks_ahead`, with the states permuted by `perm`. -/
def masksAheadWith (perm : Prog isa) : Prog isa :=
  .seq (.block (args ++ rcTable .rdi 50 ++ absorb ++ ([.mov32 .r10 (.imm 5)] : List Instr)))
    (.seq (.loop (block perm) .ne) (.block (result ++ ([.vop .vzeroupper] : List Instr))))

/-- `vg_mldsa_masks_ahead`. -/
def masksAhead : Prog isa := masksAheadWith Impl.Sha3.X86_64.X4.permute8C

/-- `masksAhead` with the permutation inlined, which its proofs are about. -/
def masksAheadI : Prog isa := masksAheadWith Impl.Sha3.X86_64.X4R.permute8R

end VG.Impl.MlDsa.X86_64.Sample.Ahead
