module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksAhead
public import VerifiedGarbage.Impl.Sha3.X86_64.Stream

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead5` and `7`, with AVX-512

`masksWide`, for ML-DSA-87, and `masksSplit`, for ML-DSA-65, have one interface.
`masksWide(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8, hash = r9)` absorbs
the `H` blocks at `msg` into the state it writes to `st` if `hash ≠ 0`, and writes the first
680 bytes of SHAKE256 of the seeds of the next attempt's masks to `out`, that of seed
`r` at `out + 680 (r + 1)`, as `MasksLanes` does in four lanes. The eight lanes of
`vg_mldsa_masks_ahead8` absorb the first five blocks beside the seeds, and
`vg_keccak_absorb_scratch` the others, which are left out if `hash = 0`: the masks of
the first attempt have no commitment hash beside them.

`rbx`, `r12`, `r13` and `r14` hold `scratch`, `st`, `msg` and `hash` (`masksSplit`: `out`) across the calls. The
caller's values of them are after the working space of the calls.

`masksSplit` is for messages of seven blocks and five masks, whose 32 permutations fit
in three of eight states and four of four, with none of a single state: the message is in
state 0 throughout, seeds `r` from 0 to 6 in state `r + 1` for the first three blocks
(`vg_mldsa_masks_ahead8`), and then, two blocks each, seeds 0 to 2 beside the message in
the first four states and seeds 3 to 5 in their place (`swap`), from `scratch`, where
`vg_mldsa_masks_ahead8` leaves them. If `hash = 0`, it does all five blocks.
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

/-! ## Eight states, then four -/

open VG.Impl.Sha3.X86_64.Shake34 (xorBlockK saveK srcK cpK shufK outK)
open VG.Impl.Sha3.X86_64.X4R (lreg rcInit body)

/-- Lanes `i` and `i + 2` of the first four states to the halves of `d`. -/
def halvesK (d : XReg) (i : Nat) : List Instr :=
  cpK .xmm14 i ++ (cpK .xmm15 (i + 2) ++ [.zop (.vshufi32x4 d (srcK .xmm14 i) (srcK .xmm15 (i + 2)) 0x44)])

/-- `vpunpcklqdq d, a, b`, or with `odd` `vpunpckhqdq`. -/
def unpK (odd : Bool) (d a b : XReg) : Instr := .zop (.zbin (bif odd then .vpunpckhqdq else .vpunpcklqdq) d a b)

/-- Lanes `b` to `b + 7` of states 1 to 3 to their outputs at `r8`, `u` bytes apart: a transposition. -/
def rows3 (u b : Nat) : List Instr :=
  halvesK .xmm10 b ++ (halvesK .xmm11 (b + 1) ++ (halvesK .xmm12 (b + 4) ++ (halvesK .xmm13 (b + 5) ++
    [unpK false .xmm14 .xmm10 .xmm11, unpK true .xmm10 .xmm10 .xmm11, unpK false .xmm15 .xmm12 .xmm13, unpK true .xmm11 .xmm12 .xmm13,
      shufK true .xmm12 .xmm14 .xmm15, outK u b 2 .xmm12,
      shufK false .xmm12 .xmm10 .xmm11, outK u b 1 .xmm12,
      shufK true .xmm12 .xmm10 .xmm11, outK u b 3 .xmm12])))

/-- States 4 to 6, from 8 bytes after `rdi`, in place of states 1 to 3, and the pointer to their outputs. -/
def swap : List Instr :=
  [.alu .add .r8 (.imm 1768), .mov32 .rax (.imm 1), .kmovwK .k1 .rax] ++
    (List.range 25).flatMap fun i => [.evLoad (.lo .xmm10) (at_ .rdi (32 * i)), .vpblendmq (lreg i) .k1 (.lo .xmm10) (lreg i)]

/-- Absorb a block, permute four states, write a block of three outputs, and change the states when two blocks are left. -/
def block4 : Prog isa :=
  .seq (.block xorBlockK)
    (.seq (.block rcInit)
      (.seq (.loop (.block (body false)) .ne)
        (.seq (.block (([0, 8, 9].flatMap (rows3 680)) ++
            ([.alu .add .r8 (.imm 136), .alu .add .r11 (.imm 136), .alu .sub .r10 (.imm 1), .alu .cmp .r10 (.imm 2)] : List Instr)))
          (.seq (.ite .e (.block swap) (.block [])) (.block [.alu .test .r10 (.reg .r10)])))))

/-- The states and the pointers for the last four blocks, `rdi` 8 bytes before states 4 to 7. -/
def load4 : List Instr :=
  ([.mov .rdi (.reg .rbx), .mov .r11 (.reg .r13), .alu .add .r11 (.imm 408), .mov .r8 (.reg .r14), .alu .add .r8 (.imm 408)] : List Instr) ++
    (Impl.Sha3.X86_64.X4R.load ++ ([.alu .add .rdi (.imm 792), .mov32 .r10 (.imm 4)] : List Instr))

/-- Three blocks of eight states, and then four of four. -/
def split : Prog isa :=
  .seq (.block (pro .rdx 3)) (.seq (.call "vg_mldsa_masks_ahead8_avx512" Ahead.masksAhead)
    (.seq (.block load4) (.seq (.loop block4 .ne) (.block (saveK .r12 ++ (([.vop .vzeroupper] : List Instr) ++ epi))))))

/-- `vg_mldsa_masks_ahead5`. -/
def masksSplit : Prog isa :=
  .seq (.block [.alu .test .r9 (.reg .r9)])
    (.ite .ne split (.seq (.block [.mov32 .r9 (.imm 5)]) (.call "vg_mldsa_masks_ahead8_avx512" Ahead.masksAhead)))

end VG.Impl.MlDsa.X86_64.Sample.Wide
