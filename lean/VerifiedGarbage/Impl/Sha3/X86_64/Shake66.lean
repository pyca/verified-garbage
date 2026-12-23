module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34

/-!
# SHAKE256 of four or eight seeds of 66 bytes at once: x86-64 with AVX2 or AVX-512

`shake66 w(seeds = rdi, out = rsi, scratch = rdx)` writes the first 680
bytes (five blocks) of SHAKE256 of each of `nS w` seeds of 66 bytes, seed `k`
at `seeds + 66 k`, to `out + 680 k`. It is `Shake34.shake34` (whose states,
working space and pointers it shares) with SHAKE256's rate, 136 bytes, and
seeds of 66 bytes: the padded seed is lanes 0 to 7 of the seed, lane 8 of
its last two bytes and SHAKE's suffix `0x1f` (at byte 66), and lane 16 of the
last bit of the padding (`0x80`, at byte 135); each block of output is the
first 17 lanes of the state. With `fast`, four seeds are permuted with
AVX-512VL's four-state permutation (`X4.permute4C true`).

Every address is a pointer plus a constant, and the only branches are the
loops', so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Shake66

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb rcTable permuteN permuteNC)
open VG.Impl.Sha3.X86_64.Shake34 (nS nG sOff zero)

/-- The pointers: `r11` to the seeds, `r8` to the output, `rdi` to the first
four states, `rsi` to the 800 bytes after them and `rcx` to the end of the
table of the round constants, after those. -/
def args : List Instr :=
  [.mov .r11 (.reg .rdi), .mov .r8 (.reg .rsi), .mov .rdi (.reg .rdx), .mov .rsi (.reg .rdx),
    .alu .add .rsi (.imm 800), .mov .rcx (.reg .rdx), .alu .add .rcx (.imm 2368)]

/-- The padded seed `k` to its state, which is zero: lanes 0 to 7, then lane
8, of the seed's last two bytes and SHAKE's suffix, and lane 16, of the
padding's last bit, from `rdx`. -/
def seed (k : Nat) : List Instr :=
  (List.range 8).flatMap (fun i =>
    [.mov .rax (.mem (at_ .r11 (66 * k + 8 * i))), .store (at_ .rdi (sOff k i)) .rax]) ++
  [.movzx16 .rax (at_ .r11 (66 * k + 64)), .alu32 .or .rax (.imm 0x1f0000), .store (at_ .rdi (sOff k 8)) .rax,
    .store (at_ .rdi (sOff k 16)) .rdx]

/-- The padded seeds to the states. -/
def absorb (w : Bool) : List Instr :=
  vb .vpxor .xmm0 .xmm0 .xmm0 :: (zero 0 ++ (bif w then zero 1 else []) ++
    .movImm64 .rdx 0x8000000000000000 :: (List.range (nS w)).flatMap seed)

/-- The first 136 bytes of each state to the block of its output at `r8`
(that of state `k` at `r8 + 680 k`). -/
def extract (w : Bool) : List Instr :=
  (List.range (nG w)).flatMap fun g => X4.unzip4 .rdi .r8 (800 * g) (2720 * g) 680 4

/-- Permute the states with `perm`, and write a block of each output. -/
def block (w : Bool) (perm : Prog isa) : Prog isa :=
  .seq (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm 1600)])
    (.seq perm
      (.block (extract w ++ ([.alu .add .r8 (.imm 136), .alu .sub .r10 (.imm 1)] : List Instr))))

/-- SHAKE256 of the seeds, with the states permuted by `perm`. -/
def shake66With (w : Bool) (perm : Prog isa) : Prog isa :=
  .seq (.block (args ++ rcTable .rdi 50 ++ absorb w ++ ([.mov32 .r10 (.imm 5)] : List Instr)))
    (.seq (.loop (block w perm) .ne) (.block [.vop .vzeroupper]))

/-- SHAKE256 of the seeds: of four with AVX-512VL's permutation if `fast`. -/
def shake66 (w : Bool) (fast : Bool := false) : Prog isa := shake66With w (permuteNC w fast)

/-- `shake66` with the permutation inlined, which its proofs are about. -/
def shake66I (w : Bool) (fast : Bool := false) : Prog isa := shake66With w (permuteN w fast)

end VG.Impl.Sha3.X86_64.Shake66
