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
AVX-512VL's four-state permutation (`X4.permute4 true`).

Every address is a pointer plus a constant, and the only branches are the
loops', so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Shake66

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb rcTable permute4)
open VG.Impl.Sha3.X86_64.Shake34 (nS sOff args zero)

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
  (List.range (nS w)).flatMap fun k => (List.range 17).flatMap fun i =>
    [.mov .rax (.mem (at_ .rdi (sOff k i))), .store (at_ .r8 (680 * k + 8 * i)) .rax]

/-- Permute the states, and write a block of each output. -/
def block (w : Bool) (fast : Bool := false) : Prog isa :=
  .seq (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm 1600)])
    (.seq (bif w then X4R.permute8R else permute4 fast)
      (.block (extract w ++ ([.alu .add .r8 (.imm 136), .alu .sub .r10 (.imm 1)] : List Instr))))

/-- SHAKE256 of the seeds: of four with AVX-512VL's permutation if `fast`. -/
def shake66 (w : Bool) (fast : Bool := false) : Prog isa :=
  .seq (.block (args ++ rcTable .rdi 50 ++ absorb w ++ ([.mov32 .r10 (.imm 5)] : List Instr)))
    (.seq (.loop (block w fast) .ne) (.block [.vop .vzeroupper]))

end VG.Impl.Sha3.X86_64.Shake66
