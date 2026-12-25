module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead`, with AVX-512

`masksAhead(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8, n = r9)` permutes
eight Keccak states `n` times, from once to five times. The first absorbs the first
`n` blocks (of SHAKE256's 136 bytes) at `msg` from the zero state, and is then written to
`st`; states 1 to 7 squeeze the first `n` blocks of SHAKE256 of the seven seeds
of `ExpandMask` from the counter `κ`, that of `κ + k - 1` to `out + 680 k`. The 64
bytes at `rho` are `ρ″`, and the 8 bytes after them are `κ`. The first blocks at
`out` are written too, and mean nothing. The states are left in `scratch`, interleaved
four and four, for the caller to go on with (`MasksWide`).

Signing calls it with the message of an attempt's commitment hash as `msg` and
the counter of the next attempt, so that the next attempt's masks cost no
permutations of their own.

The padded seed is lanes 0 to 7, of `ρ″`, lane 8, of the counter's two bytes
and SHAKE's suffix `0x1f`, and lane 16, of the last bit of the padding. The
states, their working space and the pointers are those of `Shake34`, and as in
`Shake34.shake34K` they stay in registers from the first permutation to the last,
lane `i` in `X4R.lreg i`.

Every address is a pointer plus a constant, and the only branches are the
loops', so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Ahead

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb)
open VG.Impl.Sha3.X86_64.Shake34 (sOff zero xorBlockK rowsK saveK)

/-- The pointers: `r11` to the message, `r8` to the output, `rdi` to the first four states and
`rsi` to the four after them; `r10` to the seed. `rcx` stays the pointer to the first state's result, and `r9` the
number of blocks. -/
def args : List Instr :=
  [.mov .r10 (.reg .rdi), .mov .r11 (.reg .rsi), .mov .rdi (.reg .r8), .mov .rsi (.reg .r8),
    .alu .add .rsi (.imm 800), .mov .r8 (.reg .rdx)]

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

/-- The first 136 bytes of each state to the block of its output at `r8`: lanes 0 to 7, 8 to 15 and 9 to 16. -/
def extract : List Instr := [0, 8, 9].flatMap fun b => rowsK 680 b false ++ rowsK 680 b true

/-- Absorb a block, permute the states, and write a block of each output. -/
def block : Prog isa :=
  .seq (.block xorBlockK)
    (.seq (.block Impl.Sha3.X86_64.X4R.rcInit)
      (.seq (.loop (.block (Impl.Sha3.X86_64.X4R.body true)) .ne)
        (.block (extract ++ ([.alu .add .r8 (.imm 136), .alu .add .r11 (.imm 136), .alu .sub .r10 (.imm 1)] : List Instr)))))

/-- `vg_mldsa_masks_ahead`. -/
def masksAhead : Prog isa :=
  .seq (.block (args ++ absorb ++ ([.mov .r10 (.reg .r9)] : List Instr)))
    (.seq (.block (Impl.Sha3.X86_64.X4R.load ++ Impl.Sha3.X86_64.X4R.loadH))
      (.seq (.loop block .ne)
        (.block (saveK .rcx ++ (Impl.Sha3.X86_64.X4R.store ++ (Impl.Sha3.X86_64.X4R.storeH ++ ([.vop .vzeroupper] : List Instr)))))))

end VG.Impl.MlDsa.X86_64.Sample.Ahead
