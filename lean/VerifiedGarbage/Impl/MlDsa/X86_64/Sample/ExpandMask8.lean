module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.ExpandMask
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx2
public import VerifiedGarbage.Impl.Sha3.X86_64.Shake66

/-!
# ML-DSA on x86-64: `vg_mldsa_expand_mask_poly8`

`expandMask8 w(seeds = rdi, gamma1 = esi, a = rdx, scratch = rcx)` runs
`ExpandMask`'s sampling of a polynomial (`vg_mldsa_expand_mask_poly`) on
eight 66-byte seeds, to the eight polynomials from `a`, as
`vg_mldsa_rej_ntt_poly8` (`Rej8.lean`) runs `RejNTTPoly` on eight seeds. It
keeps `scratch` in `rbx`, `seeds` in `r12`, `a` in `r13` and `γ₁` in `r14`,
and saves its caller's values of these in `scratch[7808..7840)`.

The baseline implementation (`none`) calls `vg_mldsa_expand_mask_poly` on
each seed, with its working space at `oWork`. The others first write 680
bytes of SHAKE256 of each seed to `scratch + 680 k` (`Shake66.shake66`, with
its working space at `oWork`): with AVX2 (`some false`) four seeds at a
time, and with AVX-512 (`some true`) all eight at once; they then unpack
each polynomial from its seed's output (`vg_mldsa_bit_unpack_avx2`).

There is no branch on secrets, and every address depends only on the
pointers and `γ₁`: it is constant time.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Mask8

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.Sha3.X86_64.Shake66 (shake66)

/-- The working space of the calls, after the 5440 bytes of output. -/
def oWork : Nat := 5440
/-- Where the registers are saved. -/
def oSave : Nat := 7808

/-- The callee-saved registers the function uses. -/
def saved : List Reg := [.rbx, .r12, .r13, .r14]

/-- `rbx`, `r12`, `r13` and `r14` hold the arguments. -/
def pro : List Instr :=
  (List.range 4).map (fun k => .store (at_ .rcx (oSave + 8 * k)) (saved.getD k .rbx)) ++
    [.mov .rbx (.reg .rcx), .mov .r12 (.reg .rdi), .mov .r13 (.reg .rdx), .mov .r14 (.reg .rsi)]

/-- The registers restored. -/
def epi : List Instr :=
  .mov .rdx (.reg .rbx) :: (List.range 4).map (fun k => .mov (saved.getD k .rbx) (.mem (at_ .rdx (oSave + 8 * k))))

/-- 680 bytes of output of the seeds from `4 g` on: of eight of them if `w`, and of four otherwise. -/
def fill (w : Bool) (g : Nat) (o : Impl.Sha3.X86_64.X4R.Order := .general) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (264 * g))), .mov .rsi (.reg .rbx),
    .alu .add .rsi (.imm (BitVec.ofNat 32 (2720 * g))), .mov .rdx (.reg .rbx), .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))])
    (.call (bif w then "vg_shake256_66x8_avx512" ++ o.sfx else "vg_shake256_66x4_avx2") (shake66 w (o := o)))

/-- The output of every seed, which the baseline implementation does not need. -/
def fills (o : Impl.Sha3.X86_64.X4R.Order := .general) : Option Bool → Prog isa
  | none => .block []
  | some false => .seq (fill false 0) (fill false 1)
  | some true => fill true 0 o

/-- `vg_mldsa_expand_mask_poly` on seed `k`. -/
def scalar (k : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (66 * k))), .mov .rsi (.reg .r14),
      .mov .rdx (.reg .r13), .alu .add .rdx (.imm (BitVec.ofNat 32 (1024 * k))), .mov .rcx (.reg .rbx),
      .alu .add .rcx (.imm (BitVec.ofNat 32 oWork))])
    (.call "vg_mldsa_expand_mask_poly" expandMask)

/-- Polynomial `k`, from the output of seed `k`. -/
def vector (k : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 (680 * k))), .mov .rcx (.reg .r14),
      .mov .r8 (.reg .r13), .alu .add .r8 (.imm (BitVec.ofNat 32 (1024 * k)))])
    (.call "vg_mldsa_bit_unpack_avx2" Pack.bitUnpackAvx2)

/-- Polynomial `k`. -/
def step (w : Option Bool) (k : Nat) : Prog isa := w.elim (scalar k) fun _ => vector k

/-- The first `n` polynomials. -/
def steps (w : Option Bool) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (steps w n) (step w n)

/-- `vg_mldsa_expand_mask_poly8`: the baseline implementation for `none`, with AVX2 for `some false`
and with AVX-512 for `some true`. -/
def expandMask8 (w : Option Bool) (o : Impl.Sha3.X86_64.X4R.Order := .general) : Prog isa :=
  .seq (.block pro) (.seq (fills o w) (.seq (steps w 8) (.block epi)))

end VG.Impl.MlDsa.X86_64.Sample.Mask8
