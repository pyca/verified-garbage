module

public import VerifiedGarbage.Impl.MlKem.X86_64.SampleH
public import VerifiedGarbage.Impl.Sha3.X86_64.X4Reg

/-!
# ML-KEM on x86-64: `SampleNTT` on eight seeds at once, with AVX-512

Permuting eight states of Keccak in `zmm` registers (`X4R.permute8R`) takes
less time than permuting four in `ymm` registers twice. So eight seeds are
sampled as two groups of four, each with the layout of
`vg_mlkem16_sample_ntt4_avx512` (`Sample4.lean`) in a working space of its
own, by three functions:

* `start(seeds = rdi, a = rsi, scratch = rdx)` writes the round constants
  and the padded seeds of a group, as that function does first;
* `squeeze8(p = rdi, q = rsi)` permutes the states of the groups with the
  working spaces `p` and `q` together, and squeezes a block of each, three
  times;
* `fin(seeds = rdi, a = rsi, scratch = rdx) -> eax` is the rest of that
  function, from the three blocks: it returns the polynomials of a group.

Every address and branch of the first two depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Sample8

open VG.X86_64
open VG.Impl.MlKem.X86_64.Sample4
open VG.Impl.Sha3.X86_64.X4 (rcTable)

/-- The round constants and the padded seeds of four states. -/
def start : Prog isa := .block (pro ++ rcTable .rbx (oRc / 32) ++ absorb4 ++ epi)

/-- The first 168 bytes of each of the four states at `p`, to `d + 504 k` for state `k`. -/
def ext (p d : Reg) : List Instr :=
  (List.range 4).flatMap fun k => (List.range 21).flatMap fun i =>
    [.mov .rax (.mem (at_ p (32 * i + 8 * k))), .store (at_ d (504 * k + 8 * i)) .rax]

/-- Permute the eight states, and squeeze a block of each to `r8` and `r9`; `r10` counts down. -/
def step8 : Prog isa :=
  .seq (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 oRc))])
    (.seq Impl.Sha3.X86_64.X4R.permute8R (.block (ext .rdi .r8 ++ ext .rsi .r9 ++
      ([.alu .add .r8 (.imm 168), .alu .add .r9 (.imm 168), .alu .sub .r10 (.imm 1)] : List Instr))))

/-- Three blocks of each of the eight states. -/
def squeeze8 : Prog isa :=
  .seq (.block [.mov .rcx (.reg .rdi), .alu .add .rcx (.imm (BitVec.ofNat 32 oBuf)), .mov .r8 (.reg .rcx),
      .mov .r9 (.reg .rsi), .alu .add .r9 (.imm (BitVec.ofNat 32 oBuf)), .mov32 .r10 (.imm 3)])
    (.loop step8 .ne)

/-- The polynomials of four seeds, from three blocks of each. -/
def fin : Prog isa := .seq (.block pro) finCall

end VG.Impl.MlKem.X86_64.Sample8
