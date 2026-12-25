module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksWide

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead4` and `5`, with AVX-512

`masksRegs`, for ML-DSA-44, and `masksRegs5`, for ML-DSA-65, have the interface of `masksWide`, for messages of seven
blocks and four and five masks. The four Keccak
states stay in registers, lane `i` of each in `X4R.lreg i`, from the first permutation to the last,
but for those of a mask that makes way for another one and goes on later.

They are made of four functions, which only this file's code calls, with an interface of their own in registers:

* `absorb4` absorbs the block at `r11` into state 0, and moves `r11` to the next;
* `permute4` permutes the states, and writes the first 136 bytes of states 0 to 3 to `rdi`,
  `r9`, `r10` and `rsi`, which it moves to the blocks after them;
* `park` writes the states to the 800 bytes at `rax`, interleaved as in `X4.lean`;
* `pull` puts the state whose lanes are at `rax`, 32 bytes apart, in the place that `k1` has.

In `masksRegs`, if `hash ≠ 0` the message is in state 0 for all seven permutations, whose output for it goes to
blocks of `out` that no mask uses. The others have, in this order (`m.n` is block `n` of mask `m`):

| state | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| 1 | 1.0 | 1.1 | 1.2 | 1.3 | 1.4 | 2.3 | 2.4 |
| 2 | 2.0 | 2.1 | 2.2 | 3.1 | 3.2 | 3.3 | 3.4 |
| 3 | 3.0 | 4.0 | 4.1 | 4.2 | 4.3 | 4.4 | |

If `hash = 0`, mask 4 is in state 0, and there are five.

`masksRegs5` starts with one permutation of eight states (`vg_mldsa_masks_ahead8`), which does the first block of the
message and of the masks, and goes on with seven of four:

| state | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| 1 | 1.1 | 1.2 | 1.3 | 1.4 | 2.4 | 3.4 | |
| 2 | 2.1 | 2.2 | 2.3 | 4.1 | 4.2 | 4.3 | 4.4 |
| 3 | 3.1 | 3.2 | 3.3 | 5.1 | 5.2 | 5.3 | 5.4 |

The message is done after the sixth, and its first 48 bytes, which are ML-DSA-65's `c̃`, are then a message of their own in
state 0: the first permutation of `SampleInBall`, whose states `masksRegs5` leaves at `out + 4080`, after the masks, for
`vg_mldsa_ball_of_state`. If `hash = 0`, `vg_mldsa_masks_ahead8` does all five blocks.

Every address is a pointer plus a constant, and the only branches are the one on `hash` and the rounds'
loop, so only the arguments can affect timing.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Regs

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4R (lreg rcInit body)
open VG.Impl.Sha3.X86_64.Shake34 (xorBlockK saveK shufK)
open VG.Impl.MlDsa.X86_64.Sample.Wide (halvesK unpK)

/-! ## The functions -/

/-- The pointer to the output of state `k`. -/
def ptr (k : Nat) : Reg := if k = 0 then .rdi else if k = 1 then .r9 else if k = 2 then .r10 else .rsi

/-- `d` to lanes `b` to `b + 7` of the output of state `k`. -/
def out (b k : Nat) (d : XReg) : Instr := .e5Store (at_ (ptr k) (8 * b)) (.lo d)

/-- Lanes `b` to `b + 7` of the states to their outputs: a transposition. -/
def rows (b : Nat) : List Instr :=
  halvesK .xmm10 b ++ (halvesK .xmm11 (b + 1) ++ (halvesK .xmm12 (b + 4) ++ (halvesK .xmm13 (b + 5) ++
    [unpK false .xmm14 .xmm10 .xmm11, unpK true .xmm10 .xmm10 .xmm11, unpK false .xmm15 .xmm12 .xmm13, unpK true .xmm11 .xmm12 .xmm13,
      shufK false .xmm12 .xmm14 .xmm15, out b 0 .xmm12,
      shufK false .xmm12 .xmm10 .xmm11, out b 1 .xmm12,
      shufK true .xmm12 .xmm14 .xmm15, out b 2 .xmm12,
      shufK true .xmm12 .xmm10 .xmm11, out b 3 .xmm12])))

/-- The pointers to the next blocks. -/
def next : List Instr := (List.range 4).map fun k => .alu .add (ptr k) (.imm 136)

/-- `vg_mldsa_masks_permute4`. -/
def permute4 : Prog isa :=
  .seq (.block rcInit) (.seq (.loop (.block (body false)) .ne) (.block ([0, 8, 9].flatMap rows ++ next)))

/-- `vg_mldsa_masks_absorb4`. -/
def absorb4 : Prog isa := .block (xorBlockK ++ ([.alu .add .r11 (.imm 136)] : List Instr))

/-- `vg_mldsa_masks_park`. -/
def park : Prog isa := .block ((List.range 25).map fun i => .evStore (at_ .rax (32 * i)) (lreg i))

/-- `vg_mldsa_masks_pull`: 0 and each lane, added in the element that `k1` has. -/
def pull : Prog isa := .block (.eop (.bin .vpxorq (.lo .xmm10) (.lo .xmm10) (.lo .xmm10)) ::
  (List.range 25).map fun i => .kAddSubBcst false (lreg i) .k1 (.lo .xmm10) (at_ .rax (32 * i)))

/-- Their calls. -/
def permute4C : Prog isa := .call "vg_mldsa_masks_permute4_avx512" permute4
def absorb4C : Prog isa := .call "vg_mldsa_masks_absorb4_avx512" absorb4
def parkC : Prog isa := .call "vg_mldsa_masks_park_avx512" park
def pullC : Prog isa := .call "vg_mldsa_masks_pull_avx512" pull

/-! ## Steps -/

/-- The states to the 800 bytes at `scratch + a`. -/
def parkAt (a : Nat) : Prog isa :=
  .seq (.block [.mov .rax (.reg .r8), .alu .add .rax (.imm (BitVec.ofNat 32 a))]) parkC

/-- State `k` from state `j` of those at `scratch + a`, whose next output is `n` blocks after that of the one it replaces. -/
def pullAt (k a j n : Nat) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm (BitVec.ofNat 32 (2 ^ k))), .kmovwK .k1 .rax, .mov .rax (.reg .r8), .alu .add .rax (.imm (BitVec.ofNat 32 (a + 8 * j))),
    .alu .add (ptr k) (.imm (BitVec.ofNat 32 (136 * n)))]) pullC

/-- A permutation, after a block of the message. -/
def step : Prog isa := .seq absorb4C permute4C

/-- `n` times `c`. -/
def times (n : Nat) (c : Prog isa) : Prog isa :=
  match n with
  | 0 => .block []
  | 1 => c
  | n + 2 => .seq c (times (n + 1) c)

/-! ## `vg_mldsa_masks_ahead4` -/

/-- `κ` to `κ + 3` with the padding after them, as lane 8 of the seeds of masks 1, 2, 3 and 4, to the first 32 bytes of the working space. -/
def ctrs : List Instr :=
  [.mov .rax (.mem (at_ .rdi 64)), .alu .add .rax (.imm 0x1f0000), .store (at_ .r8 8) .rax, .alu .add .rax (.imm 1), .store (at_ .r8 16) .rax,
    .alu .add .rax (.imm 1), .store (at_ .r8 24) .rax, .alu .add .rax (.imm 1), .store (at_ .r8 0) .rax]

/-- The padded seeds of masks 4, 1, 2 and 3 to states 0 to 3. -/
def seeds : List Instr :=
  (List.range 8).map (fun i => .evBroadcastLoad (lreg i) (at_ .rdi (8 * i))) ++ (ctrs ++ (.evLoad (lreg 8) (at_ .r8 0) ::
    (([.movImm64 .rax 0x8000000000000000, .store (at_ .r8 0) .rax] : List Instr) ++ (.evBroadcastLoad (lreg 16) (at_ .r8 0) ::
      [9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24].map fun i => .eop (.bin .vpxorq (lreg i) (lreg i) (lreg i))))))

/-- The pointers to the message and to the first blocks of outputs 1 to 3, and to block `b` of `out` for state 0. -/
def ptrs (b : Nat) : List Instr :=
  [.mov .r11 (.reg .rsi), .mov .rdi (.reg .rdx), .alu .add .rdi (.imm (BitVec.ofNat 32 (136 * b))), .mov .r9 (.reg .rdx), .alu .add .r9 (.imm 680),
    .mov .r10 (.reg .rdx), .alu .add .r10 (.imm 1360), .mov .rsi (.reg .rdx), .alu .add .rsi (.imm 2040)]

/-- The zero state in place of state 0, that of a seed. -/
def zero0 : List Instr :=
  .eop (.bin .vpxorq (.lo .xmm10) (.lo .xmm10) (.lo .xmm10)) :: .mov32 .rax (.imm 1) :: .kmovwK .k1 .rax ::
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 16].map fun i => .vpblendmq (lreg i) .k1 (lreg i) (.lo .xmm10)

/-- With a message. -/
def withHash : Prog isa :=
  .seq (.block (ptrs 30)) (.seq (parkAt 0) (.seq (.block zero0) (.seq step
    (.seq (parkAt 800) (.seq (pullAt 3 0 0 4) (.seq (times 2 step)
      (.seq (parkAt 0) (.seq (pullAt 2 800 3 3) (.seq (times 2 step)
        (.seq (pullAt 1 0 2 3) (.seq (times 2 step) (.block (saveK .rcx)))))))))))))

/-- `vg_mldsa_masks_ahead4`. -/
def masksRegs : Prog isa :=
  .seq (.block (seeds ++ ([.alu .test .r9 (.reg .r9)] : List Instr)))
    (.seq (.ite .ne withHash (.seq (.block (ptrs 20)) (times 5 permute4C))) (.block [.vop .vzeroupper]))

/-! ## `vg_mldsa_masks_ahead5` -/

/-- After `vg_mldsa_masks_ahead8`: the arguments from the registers that keep them, and what these had. -/
def epi5 : List Instr :=
  [.mov .r8 (.reg .rbx), .mov .rcx (.reg .r12), .mov .rsi (.reg .r13), .mov .rdx (.reg .r14),
    .mov .rbx (.mem (at_ .r8 2368)), .mov .r12 (.mem (at_ .r8 2376)), .mov .r13 (.mem (at_ .r8 2384)), .mov .r14 (.mem (at_ .r8 2392))]

/-- The pointers to the message's second block, to those of masks 1 to 3, and to block 30 of `out` for state 0. -/
def ptrs5 : List Instr :=
  [.mov .r11 (.reg .rsi), .alu .add .r11 (.imm 136), .mov .rdi (.reg .rdx), .alu .add .rdi (.imm 4080), .mov .r9 (.reg .rdx), .alu .add .r9 (.imm 816),
    .mov .r10 (.reg .rdx), .alu .add .r10 (.imm 1496), .mov .rsi (.reg .rdx), .alu .add .rsi (.imm 2176)]

/-- The states at `scratch`. -/
def load0 : List Instr := (List.range 25).map fun i => .evLoad (lreg i) (at_ .r8 (32 * i))

/-- State 0 cut to the challenge's hash, its first 48 bytes, with the padding after it: a SHAKE256 message of its own. -/
def ball0 : List Instr :=
  ([.mov32 .rax (.imm 0x1f), .store (at_ .r8 0) .rax, .movImm64 .rax 0x8000000000000000, .store (at_ .r8 8) .rax,
    .mov32 .rax (.imm 1), .kmovwK .k1 .rax, .eop (.bin .vpxorq (.lo .xmm10) (.lo .xmm10) (.lo .xmm10))] : List Instr) ++
  (((List.range 19).map fun i => .vpblendmq (lreg (i + 6)) .k1 (lreg (i + 6)) (.lo .xmm10)) ++
    ([.kAddSubBcst false (lreg 6) .k1 (.lo .xmm10) (at_ .r8 0), .kAddSubBcst false (lreg 16) .k1 (.lo .xmm10) (at_ .r8 8),
      .alu .add .r9 (.imm 2312)] : List Instr))

/-- The permutations of four states. -/
def rest5 : Prog isa :=
  .seq (times 3 step) (.seq (parkAt 0) (.seq (pullAt 2 800 0 7) (.seq (pullAt 3 800 1 7) (.seq step
    (.seq (pullAt 1 0 2 4) (.seq step (.seq (pullAt 1 0 3 4) (.seq step
      (.seq (.block (saveK .rcx ++ ball0)) (.seq permute4C
        (.block ((.alu .sub .rdi (.imm 952) :: saveK .rdi) ++ ([.vop .vzeroupper] : List Instr)))))))))))))

/-- With a message: a permutation of eight states, and seven of four. -/
def withHash5 : Prog isa :=
  .seq (.block (Wide.pro .rdx 1)) (.seq (.call "vg_mldsa_masks_ahead8_avx512" Ahead.masksAhead) (.seq (.block (epi5 ++ (ptrs5 ++ load0))) rest5))

/-- `vg_mldsa_masks_ahead5`. -/
def masksRegs5 : Prog isa :=
  .seq (.block [.alu .test .r9 (.reg .r9)])
    (.ite .ne withHash5 (.seq (.block [.mov32 .r9 (.imm 5)]) (.call "vg_mldsa_masks_ahead8_avx512" Ahead.masksAhead)))

end VG.Impl.MlDsa.X86_64.Sample.Regs
