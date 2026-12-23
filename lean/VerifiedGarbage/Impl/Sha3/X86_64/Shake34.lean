module

public import VerifiedGarbage.Impl.Sha3.X86_64.X4

/-!
# SHAKE128 of four or eight seeds at once: x86-64 with AVX2 or AVX-512

`shake34 w(seeds = rdi, out = rsi, scratch = rdx)` writes the first 840
bytes (five blocks) of SHAKE128 of each of `nS w` seeds of 34 bytes, seed `k`
at `seeds + 34 k`, to `out + 840 k`. It is a leaf function that writes only
caller-saved registers.

With `w` (AVX-512) there are eight seeds, whose states are permuted together
(`X4.permute8C`), and otherwise (AVX2) four (`X4.permute4C`). `scratch` is
2368 bytes: the states of seeds 0 to 3, interleaved as in `X4.lean`, then
those of seeds 4 to 7 (or the second buffer of `X4.permute4`), then the table
of the round constants. The seeds are shorter than a block, so each padded
message is one block, which is the state before the first permutation
(`absorb`): the seed, SHAKE's suffix `0x1f` at byte 34 and the last bit of
the padding (`0x80`) at byte 167.

Every address is a pointer plus a constant, and the only branches are the
loops', so only the pointers can affect timing.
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

/-- The pointers: `r11` to the seeds, `r8` to the output, `rdi` to the first
four states, `rsi` to the 800 bytes after them and `rcx` to the end of the
table of the round constants, after those. -/
def args : List Instr :=
  [.mov .r11 (.reg .rdi), .mov .r8 (.reg .rsi), .mov .rdi (.reg .rdx), .mov .rsi (.reg .rdx),
    .alu .add .rsi (.imm 800), .mov .rcx (.reg .rdx), .alu .add .rcx (.imm 2368)]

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

/-- Permute the states with `perm`, and write a block of each output. -/
def block (w : Bool) (perm : Prog isa) : Prog isa :=
  .seq (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm 1600)])
    (.seq perm
      (.block (extract w ++ ([.alu .add .r8 (.imm 168), .alu .sub .r10 (.imm 1)] : List Instr))))

/-- SHAKE128 of the seeds, with the states permuted by `perm`. -/
def shake34With (w : Bool) (perm : Prog isa) : Prog isa :=
  .seq (.block (args ++ rcTable .rdi 50 ++ absorb w ++ ([.mov32 .r10 (.imm 5)] : List Instr)))
    (.seq (.loop (block w perm) .ne) (.block [.vop .vzeroupper]))

/-- SHAKE128 of the seeds. -/
def shake34 (w : Bool) : Prog isa := shake34With w (permuteNC w)

/-- `shake34` with the permutation inlined, which its proofs are about. -/
def shake34I (w : Bool) : Prog isa := shake34With w (permuteN w)

end VG.Impl.Sha3.X86_64.Shake34
