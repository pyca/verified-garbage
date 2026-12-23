module

public import VerifiedGarbage.Impl.Sha3.X86_64.X4

/-!
# SHAKE128 of four or eight seeds at once: x86-64 with AVX2 or AVX-512

`shake34 w(seeds = rdi, out = rsi, scratch = rdx, st = rcx, data = r8, idle = r9)`
writes the first 840 bytes (five blocks) of SHAKE128 of each of `nS w` seeds of
34 bytes, seed `k` at `seeds + 34 k`, to `out + 840 k`. It writes only
caller-saved registers.

With `idle = 5 - m`, for `m` from 1 to 5, the first state is not that of a seed:
it is a sponge of rate 136, which starts from the 200 bytes at `st` and absorbs
the `m` blocks at `data`, one before each of the first `m` permutations, and is
then written back to `st`. What is written to `out` for it means nothing. So a
hash that the caller also needs costs no permutations of its own. With
`idle = 5` neither `st` nor `data` is read.

With `w` (AVX-512) there are eight seeds, whose states are permuted together
(`X4.permute8C`), and otherwise four (`X4.permute4C`), by AVX2's code or, with `fast`,
AVX-512VL's. `scratch` is
2368 bytes: the states of seeds 0 to 3, interleaved as in `X4.lean`, then
those of seeds 4 to 7 (or the second buffer of `X4.permute4`), then the table
of the round constants. The seeds are shorter than a block, so each padded
message is one block, which is the state before the first permutation
(`absorb`): the seed, SHAKE's suffix `0x1f` at byte 34 and the last bit of
the padding (`0x80`) at byte 167.

Every address is a pointer plus a constant, and the only branches are the
loop's and those on `idle`, so only the arguments can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Shake34

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb rcTable permuteN permuteNC)

/-- The number of seeds. -/
def nS (w : Bool) : Nat := bif w then 8 else 4

/-- The number of groups of four seeds. -/
def nG (w : Bool) : Nat := bif w then 2 else 1

/-- The offset of lane `i` of state `k` in `scratch`. -/
def sOff (k i : Nat) : Nat := 800 * (k / 4) + 32 * i + 8 * (k % 4)

/-- The pointers: `r11` to the seeds, `r10` to the data, `r8` to the output,
`rdi` to the first four states, `rsi` to the sponge's state and `rcx` to the end
of the table of the round constants, the last in `scratch`. -/
def args : List Instr :=
  [.mov .r11 (.reg .rdi), .mov .r10 (.reg .r8), .mov .r8 (.reg .rsi), .mov .rdi (.reg .rdx),
    .mov .rsi (.reg .rcx), .mov .rcx (.reg .rdx), .alu .add .rcx (.imm 2368)]

/-- Lane `i` of the states of seeds `4 g` to `4 g + 3`, zeroed for each `i`. -/
def zero (g : Nat) : List Instr := (List.range 25).map fun i => X4.st .rdi (25 * g + i) .xmm0

/-- The padded seed `k` to its state, which is zero: lanes 0 to 3, then lane
4, of the seed's last two bytes and SHAKE's suffix, and lane 20, of the
padding's last bit, from `rdx`. -/
def seed (k : Nat) : List Instr :=
  (List.range 4).flatMap (fun i =>
    [.mov .rax (.mem (at_ .r11 (34 * k + 8 * i))), .store (at_ .rdi (sOff k i)) .rax]) ++
  [.movzx16 .rax (at_ .r11 (34 * k + 32)), .alu32 .or .rax (.imm 0x1f0000), .store (at_ .rdi (sOff k 4)) .rax,
    .store (at_ .rdi (sOff k 20)) .rdx]

/-- The padded seeds to the states. -/
def absorb (w : Bool) : List Instr :=
  vb .vpxor .xmm0 .xmm0 .xmm0 :: (zero 0 ++ (bif w then zero 1 else []) ++
    .movImm64 .rdx 0x8000000000000000 :: (List.range (nS w)).flatMap seed)

/-- The first 168 bytes of each state to the block of its output at `r8`
(that of state `k` at `r8 + 840 k`). -/
def extract (w : Bool) : List Instr :=
  (List.range (nG w)).flatMap fun g => X4.unzip4 .rdi .r8 (800 * g) (3360 * g) 840 5

/-- The 200 bytes at `rsi` to the first state. -/
def load : List Instr :=
  (List.range 25).flatMap fun i => [.mov .rax (.mem (at_ .rsi (8 * i))), .store (at_ .rdi (sOff 0 i)) .rax]

/-- The first state to the 200 bytes at `rsi`. -/
def save : List Instr :=
  (List.range 25).flatMap fun i => [.mov .rax (.mem (at_ .rdi (sOff 0 i))), .store (at_ .rsi (8 * i)) .rax]

/-- The 136 bytes at `r11` to the first state: each lane with the four states', of which it changes
the first, so that the permutation loads what one store wrote. -/
def xorBlock : List Instr :=
  (List.range 17).flatMap fun i =>
    [.vmovqLoad .xmm1 (at_ .r11 (8 * i)), X4.vbl .vpxor .xmm1 .xmm1 .rdi i, X4.st .rdi i .xmm1]

/-- Permute the states with `perm`, whose pointers are `rdi`, `rsi`, `rdx` and `rcx`; `rax` keeps `rsi`. -/
def perms (perm : Prog isa) : Prog isa :=
  .seq (.block [.mov .rax (.reg .rsi), .mov .rsi (.reg .rdi), .alu .add .rsi (.imm 800), .mov .rdx (.reg .rdi),
    .alu .add .rdx (.imm 1600)]) (.seq perm (.block [.mov .rsi (.reg .rax)]))

/-- With `r10` blocks to go, absorb a block if more than `r9` are, permute the
states with `perm`, write a block of each output, and write the first state back
when `r9` blocks are left. -/
def block (w : Bool) (perm : Prog isa) : Prog isa :=
  .seq (.block [.alu .cmp .r10 (.reg .r9)])
    (.seq (.ite .a (.block (xorBlock ++ ([.alu .add .r11 (.imm 136)] : List Instr))) (.block []))
      (.seq (perms perm)
        (.seq (.block (extract w ++ ([.alu .add .r8 (.imm 168), .alu .sub .r10 (.imm 1), .alu .cmp .r10 (.reg .r9)] : List Instr)))
          (.seq (.ite .e (.block save) (.block [])) (.block [.alu .test .r10 (.reg .r10)])))))

/-- The states, and the pointers and the counter of the loop. -/
def setup (w : Bool) : Prog isa :=
  .seq (.block (args ++ rcTable .rdi 50 ++ absorb w ++ ([.mov .r11 (.reg .r10), .alu .cmp .r9 (.imm 5)] : List Instr)))
    (.seq (.ite .ne (.block load) (.block [])) (.block [.mov32 .r10 (.imm 5)]))

/-- SHAKE128 of the seeds, with the states permuted by `perm`. -/
def shake34With (w : Bool) (perm : Prog isa) : Prog isa :=
  .seq (setup w) (.seq (.loop (block w perm) .ne) (.block [.vop .vzeroupper]))

/-- SHAKE128 of the seeds. -/
def shake34 (w : Bool) (fast : Bool := false) : Prog isa := shake34With w (permuteNC w fast)

/-- `shake34` with the permutation inlined, which its proofs are about. -/
def shake34I (w : Bool) (fast : Bool := false) : Prog isa := shake34With w (permuteN w fast)

end VG.Impl.Sha3.X86_64.Shake34
