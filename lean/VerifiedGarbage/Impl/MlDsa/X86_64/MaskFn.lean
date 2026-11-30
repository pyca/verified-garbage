module

public import VerifiedGarbage.Impl.MlKem.X86_64.Sample

/-!
# ML-DSA on x86-64: masking sampled polynomials

`vg_mldsa_mask(a = rdi, n = rcx, ok = eax)`: the `16 n` bytes at `a` ANDed with
`-ok` in each doubleword (`ok` is 0 or 1), as the samplers' callers do with what
they wrote, so that it is reduced whether or not they succeeded, without a
branch.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)

/-- `edx ← -eax` in each doubleword of `xmm0`, then each 16 bytes `∧ xmm0`. -/
def maskFn : Prog isa :=
  .seq (.block [.alu32 .xor .rdx (.reg .rdx), .alu32 .sub .rdx (.reg .rax),
      .xop (.movq .xmm0 .rdx), .xop (.pshufd .xmm0 .xmm0 0)])
    (.loop (.block [.movdquLoad .xmm1 (at_ .rdi 0), .xop (.bin .pand .xmm1 .xmm0), .movdquStore (at_ .rdi 0) .xmm1,
      .alu .add .rdi (.imm 16), .alu .sub .rcx (.imm 1)]) .ne)

def maskCall : Prog isa := .call "vg_mldsa_mask" maskFn

end VG.Impl.MlDsa.X86_64
