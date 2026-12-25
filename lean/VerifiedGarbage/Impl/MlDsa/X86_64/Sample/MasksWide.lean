module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksAhead
public import VerifiedGarbage.Impl.Sha3.X86_64.Stream

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead7`, with AVX-512

`masksWide(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8, hash = r9)` absorbs
the `H` blocks at `msg` into the state it writes to `st` if `hash ≠ 0`, and writes the first
680 bytes of SHAKE256 of the seeds of the next attempt's masks to `out`, that of seed
`r` at `out + 680 (r + 1)`, as `MasksLanes` does in four lanes. The eight lanes of
`vg_mldsa_masks_ahead8` absorb the first five blocks beside the seeds, and
`vg_keccak_absorb_scratch` the others, which are left out if `hash = 0`: the masks of
the first attempt have no commitment hash beside them.

`rbx`, `r12`, `r13` and `r14` hold `scratch`, `st`, `msg` and `hash` across the calls. The
caller's values of them are after the working space of the calls.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Wide

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

/-- Save the registers, and move the arguments to them, `g` to `r14`, and the count of blocks for `vg_mldsa_masks_ahead8`. -/
def pro (g : Reg) (n : BitVec 32) : List Instr :=
  [.store (at_ .r8 2368) .rbx, .store (at_ .r8 2376) .r12, .store (at_ .r8 2384) .r13, .store (at_ .r8 2392) .r14,
    .mov .rbx (.reg .r8), .mov .r12 (.reg .rcx), .mov .r13 (.reg .rsi), .mov .r14 (.reg g), .mov32 .r9 (.imm n)]

/-- The arguments of the absorption of the blocks from the sixth of `H` on. -/
def args (H : Nat) : List Instr :=
  [.mov .rdi (.reg .r12), .mov32 .rsi (.imm 136), .mov32 .rdx (.imm 0), .mov .rcx (.reg .r13), .alu .add .rcx (.imm 680),
    .mov32 .r8 (.imm (BitVec.ofNat 32 (136 * H - 680))), .mov .r9 (.reg .rbx)]

/-- Restore the registers. -/
def epi : List Instr :=
  [.mov .rdx (.reg .rbx), .mov .rbx (.mem (at_ .rdx 2368)), .mov .r12 (.mem (at_ .rdx 2376)), .mov .r13 (.mem (at_ .rdx 2384)),
    .mov .r14 (.mem (at_ .rdx 2392))]

/-- The blocks from the sixth on. -/
def others (K : Impl.Sha3.X86_64.Stream.Callee) (H : Nat) : Prog isa :=
  .seq (.block (args H)) (.call ("vg_keccak_absorb_scratch" ++ K.suffix) (Impl.Sha3.X86_64.Stream.absorbWith K))

/-- The function, for messages of `H` blocks, over an implementation `K` of the sponge. -/
def masksWide (K : Impl.Sha3.X86_64.Stream.Callee) (H : Nat) : Prog isa :=
  .seq (.block (pro .r9 5)) (.seq (.call "vg_mldsa_masks_ahead8_avx512" Ahead.masksAhead)
    (.seq (.block [.alu .test .r14 (.reg .r14)]) (.seq (.ite .ne (others K H) (.block [])) (.block epi))))

/-! ## Four states in registers (`MasksRegs`) -/

open VG.Impl.Sha3.X86_64.Shake34 (srcK cpK)

/-- Lanes `i` and `i + 2` of the first four states to the halves of `d`. -/
def halvesK (d : XReg) (i : Nat) : List Instr :=
  cpK .xmm14 i ++ (cpK .xmm15 (i + 2) ++ [.zop (.vshufi32x4 d (srcK .xmm14 i) (srcK .xmm15 (i + 2)) 0x44)])

/-- `vpunpcklqdq d, a, b`, or with `odd` `vpunpckhqdq`. -/
def unpK (odd : Bool) (d a b : XReg) : Instr := .zop (.zbin (bif odd then .vpunpckhqdq else .vpunpcklqdq) d a b)

end VG.Impl.MlDsa.X86_64.Sample.Wide
