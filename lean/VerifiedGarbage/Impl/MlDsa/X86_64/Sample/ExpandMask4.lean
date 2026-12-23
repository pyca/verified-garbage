module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.ExpandMask
public import VerifiedGarbage.Impl.MlKem.X86_64.Sample4
public import VerifiedGarbage.Impl.Sha3.X86_64.Shake66
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx2

/-!
# ML-DSA on x86-64: `vg_mldsa_expand_mask_poly4` and `vg_mldsa_expand_mask_poly4_avx2`

`expandMask4(seeds = rdi, gamma1 = esi, a = rdx, scratch = rcx)` runs
`ExpandMask`'s sampling of a polynomial (`vg_mldsa_expand_mask_poly`) on four
66-byte seeds, to the four polynomials from `a`. Both keep `scratch` in
`rbx`, `seeds` in `r12`, `a` in `r13` and `γ₁` in `r14`, and save their
caller's values and `r15`'s in `scratch[5088..5128)`. The baseline
implementation (`expandMask4`) calls `vg_mldsa_expand_mask_poly` on each
seed, with its scratch space from byte 6144 of `scratch`.

The one for AVX2 (`expandMask4Avx2`) first writes 680 bytes of SHAKE256 of
each seed (five blocks, which hold the 640 that `γ₁ = 2¹⁹` needs and the
576 of `γ₁ = 2¹⁷`) from byte `2368 + 680 k` of `scratch`, with
`vg_shake256_66x4_avx2` (`Shake66.shake66`, its working space the first 2368
bytes of `scratch`), and then unpacks the output of each seed
(`vg_mldsa_bit_unpack_avx2`). `fast` calls `vg_shake256_66x4_avx512`
instead, which uses the AVX-512VL four-state permutation.

There is no branch on secrets, and every address depends only on the pointers
and `γ₁`: it is constant time.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Mask4

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.MlKem.X86_64.Sample4 (oBuf)
open VG.Impl.Sha3.X86_64.Shake66 (shake66)

/-- Where the callee-saved registers are saved. -/
def oSave : Nat := 5088

/-- The scratch space of `vg_mldsa_expand_mask_poly`, in the baseline implementation. -/
def oScalar : Nat := 6144

/-- The registers saved, at `scratch + oSave + 8 k`. -/
def saved : List Reg := [.rbx, .r15, .r12, .r13, .r14]

/-- Save the callee-saved registers, and keep the pointers and `γ₁`. -/
def pro : List Instr :=
  (List.range 5).map (fun k => .store (at_ .rcx (oSave + 8 * k)) (saved.getD k .rbx)) ++
    ([.mov .rbx (.reg .rcx), .mov .r12 (.reg .rdi), .mov .r13 (.reg .rdx), .mov .r14 (.reg .rsi)] : List Instr)

/-- Restore the callee-saved registers (`rbx` last). -/
def epi : List Instr :=
  ((List.range 4).map fun k => .mov (saved.getD (4 - k) .rbx) (.mem (at_ .rbx (oSave + 8 * (4 - k))))) ++
    ([.mov .rbx (.mem (at_ .rbx oSave))] : List Instr)

/-- The arguments of SHAKE256 of the seeds (`Shake66.shake66 false fast`): the
seeds, the output at `scratch + oBuf` and its working space at `scratch`. -/
def fillArgs : List Instr :=
  [.mov .rdi (.reg .r12), .mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oBuf)), .mov .rdx (.reg .rbx)]

/-- 680 bytes of SHAKE256 of each seed, that of seed `k` at `scratch + oBuf + 680 k`. -/
def fill (fast : Bool := false) (o : Impl.Sha3.X86_64.X4R.Order := .general) : Prog isa :=
  .seq (.block fillArgs)
    (.call (bif fast then "vg_shake256_66x4_avx512" ++ o.sfx else "vg_shake256_66x4_avx2") (shake66 false fast o))

/-- The arguments of `vg_mldsa_bit_unpack_avx2` for polynomial `k`: the output of seed `k`, `γ₁` and the polynomial. -/
def unpackArgs (k : Nat) : List Instr :=
  [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 (oBuf + 680 * k))), .mov .rcx (.reg .r14),
    .mov .r8 (.reg .r13), .alu .add .r8 (.imm (BitVec.ofNat 32 (1024 * k)))]

/-- Polynomial `k`, from the output of seed `k`. -/
def unpack (k : Nat) : Prog isa :=
  .seq (.block (unpackArgs k)) (.call "vg_mldsa_bit_unpack_avx2" Pack.bitUnpackAvx2)

/-- `vg_mldsa_expand_mask_poly4_avx2`. -/
def expandMask4Avx2 (fast : Bool := false) (o : Impl.Sha3.X86_64.X4R.Order := .general) : Prog isa :=
  .seq (.block pro)
    (.seq (fill fast o) (.seq (unpack 0) (.seq (unpack 1) (.seq (unpack 2) (.seq (unpack 3) (.block epi))))))

/-- `vg_mldsa_expand_mask_poly` on seed `k`. -/
def callK (k : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (66 * k))), .mov .rsi (.reg .r14),
      .mov .rdx (.reg .r13), .alu .add .rdx (.imm (BitVec.ofNat 32 (1024 * k))), .mov .rcx (.reg .rbx),
      .alu .add .rcx (.imm (BitVec.ofNat 32 oScalar))])
    (.call "vg_mldsa_expand_mask_poly" expandMask)

/-- `vg_mldsa_expand_mask_poly4`: `vg_mldsa_expand_mask_poly` on each seed,
with the prologue and epilogue of `vg_mldsa_expand_mask_poly4_avx2`. -/
def expandMask4 : Prog isa :=
  .seq (.block pro) (.seq (callK 0) (.seq (callK 1) (.seq (callK 2) (.seq (callK 3) (.block epi)))))

end VG.Impl.MlDsa.X86_64.Sample.Mask4
