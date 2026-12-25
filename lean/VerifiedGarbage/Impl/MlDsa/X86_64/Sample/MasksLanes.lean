module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34

/-!
# ML-DSA on x86-64: the commitment hash beside the next attempt's masks, in four lanes

`masksLanes(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8, hash = r9)` absorbs the
message at `msg`, the whole blocks of SHAKE256 of the commitment hash with its
padding, into the state it writes to `st`, and writes the first 680 bytes of
SHAKE256 of the seed of `ExpandMask` with the counter `κ + r` to
`out + 680 (r + 1)`, for each of the `ℓ` masks of the next attempt. The 64 bytes at
`rho` are `ρ″`, and the 8 bytes after them are `κ`.

It does so with as few permutations of four Keccak states as hold them all: 7
for ML-DSA-44 (7 blocks of the message, and 5 of each of 4 seeds), 8 for ML-DSA-65
and 11 for ML-DSA-87. More states than four are in progress at once, so the others
are parked, in four slots, and before a permutation one of the four lanes may change
places with a slot.

`core plan` is that schedule, for any `plan`, and is one function for all three:
`r9` holds a word of five bits for each permutation (`planWord`), the lowest first,
and a 1 above them. Lane 0 starts with the zero state, which absorbs a block of the
message before each permutation until it changes places with a slot (the message is
then over); lanes 1, 2 and 3 with the seeds of `κ + 2`, `κ + 1` and `κ`, and slot `s`
with that of `κ + 3 + s`. Permutation `t` writes 136 bytes of lane `k` to
`out + 136 (11 k + t)`.

`masksLanes` calls it with the output some blocks further, copies the state of the
message, and then moves blocks of the output (`joins`) so that each seed's are
together, in order.

If `hash = 0`, there is no message, as before the first attempt, and `masksFirst4`, for ML-DSA-44, takes
5 permutations: lane 0 absorbs the padded seed of the last mask and then zeros for a message
(`lastSeed`), so that its state is that seed's.

Every address is a pointer plus a constant or a value of the plan, which is a
constant, and so are the branches, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Lanes

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb vbl st permute4 permute4C tr4)

/-- What changes places before a permutation: a lane and a slot, if anything does. -/
abbrev Swap := Option (Nat × Nat)

/-- The bits of a permutation: 0, or 1, twice the lane and 8 times the slot. -/
def swapBits : Swap → Nat
  | none => 0
  | some (l, s) => 1 + 2 * l + 8 * s

/-- The word of a plan. -/
def planWord : List Swap → Nat
  | [] => 1
  | j :: js => swapBits j + 32 * planWord js

/-- The pointers: `r10` to the seed, `r11` to the message, `r8` to the output, `rdi` to the lanes,
`rcx` to the slots and `r9` to `st`; `rsi` holds the plan. -/
def args : List Instr :=
  [.mov .r10 (.reg .rdi), .mov .r11 (.reg .rsi), .mov .rsi (.reg .r9), .mov .r9 (.reg .rcx), .mov .rdi (.reg .r8),
    .mov .rcx (.reg .r8), .alu .add .rcx (.imm 2368), .mov .r8 (.reg .rdx)]

/-- `n` times `c`, with `rdx` from `r` in steps of `s`, counted in `rax`. -/
def loopN (n s : Nat) (r : Reg) (c : List Instr) : Prog isa :=
  .seq (.block [.mov .rdx (.reg r), .mov32 .rax (.imm (BitVec.ofNat 32 n))])
    (.loop (.block (c ++ ([.alu .add .rdx (.imm (BitVec.ofNat 32 s)), .alu .sub .rax (.imm 1)] : List Instr))) .ne)

/-- `rax` to quadword `i` of the state in every lane and slot, and `rdx`, 0, to that of lane 0. -/
def lane8 (i : Nat) : List Instr :=
  [.vop (.vmovq .xmm1 .rax), .vop (.vpbroadcastq .l256 .xmm1 .xmm1), st .rdi i .xmm1, st .rcx (2 * i) .xmm1,
    st .rcx (2 * i + 1) .xmm1, .store (at_ .rdi (32 * i)) .rdx]

/-- The zero state and the padded seeds, after zeros in every lane and slot. -/
def seeds : List Instr :=
  ([.mov32 .rdx (.imm 0), .movImm64 .rax 0x8000000000000000] ++ lane8 16) ++
    (List.range 8).flatMap (fun i => .mov .rax (.mem (at_ .r10 (8 * i))) :: lane8 i) ++
    [.mov .rax (.mem (at_ .r10 64)), .alu .add .rax (.imm 0x1f0000)] ++
    (List.range 3).flatMap (fun k => [.store (at_ .rdi (256 + 8 * (3 - k))) .rax, .alu .add .rax (.imm 1)]) ++
    (List.range 4).flatMap (fun k => [.store (at_ .rcx (512 + 16 * k)) .rax, .alu .add .rax (.imm 1)])

/-- The lane and the slot of the plan's next step change places. A slot's quadwords are 64 bytes apart, and
the 8 bytes after each are the slot's too, so that a store of 16 bytes needs no more registers. It leaves `rsi`
and `rcx`, which it uses, as they were. -/
def swap : Prog isa :=
  .seq (.block [.mov .rax (.reg .r10), .alu .and .rax (.imm 6), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax),
    .alu .add .rax (.reg .rdi), .mov .rdx (.reg .r10), .alu .and .rdx (.imm 24), .alu .add .rdx (.reg .rdx),
    .alu .add .rcx (.reg .rdx), .mov32 .rsi (.imm 25)])
  (.seq (.loop (.block [.vmovqLoad .xmm1 (at_ .rax 0), .mov .rdx (.mem (at_ .rcx 0)), .store (at_ .rax 0) .rdx,
      .vmovdquStore .l128 (at_ .rcx 0) .xmm1, .alu .add .rax (.imm 32), .alu .add .rcx (.imm 64), .alu .sub .rsi (.imm 1)]) .ne)
    (.block [.mov .rsi (.reg .rdi), .alu .add .rsi (.imm 800), .mov .rcx (.reg .rdi), .alu .add .rcx (.imm 2368)]))

/-- A block of the message to lane 0: each quadword with the four lanes', of which it changes
the first, so that the permutation loads what one store wrote. -/
def xorBlock : Prog isa :=
  loopN 17 32 .rdi [.vmovqLoad .xmm1 (at_ .r11 0), vbl .vpxor .xmm1 .xmm1 .rdx 0, st .rdx 0 .xmm1, .alu .add .r11 (.imm 8)]

/-- The first 136 bytes of each lane to the block of its output at `r8`, which it advances by 128. -/
def extract : Prog isa :=
  .seq (loopN 4 128 .rdi (tr4 .rdx .r8 0 0 1496 0 ++ ([.alu .add .r8 (.imm 32)] : List Instr)))
    (.block ((List.range 4).flatMap fun k => [.mov .rax (.mem (at_ .rdi (512 + 8 * k))), .store (at_ .r8 (1496 * k)) .rax]))

/-- Absorb a block unless lane 0 changes places now, then a step of the plan, the permutation `perm`, and a block of each output. -/
def step (perm : Prog isa) : Prog isa :=
  .seq (.block [.mov .rax (.reg .r10), .alu .and .rax (.imm 7), .alu .cmp .rax (.imm 1)])
    (.seq (.ite .ne xorBlock (.block []))
      (.seq (.block [.alu32 .test .r10 (.imm 1)])
        (.seq (.ite .ne swap (.block []))
          (.seq perm
            (.seq extract (.block ([.alu .add .r8 (.imm 8), .shift .shr .r10 5, .alu .cmp .r10 (.imm 1)] : List Instr)))))))

/-- `vg_mldsa_masks_core(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8, plan = r9)`, with the lanes
permuted by `perm`. It leaves `rdi` at `scratch`, `r9` at `st` and `r8` after the last block of lane 0. -/
def coreWith (perm : Prog isa) : Prog isa :=
  .seq (.block (args ++ ([vb .vpxor .xmm0 .xmm0 .xmm0] : List Instr)))
    (.seq (loopN 25 32 .rdi [st .rdx 0 .xmm0])
      (.seq (loopN 50 32 .rcx [st .rdx 0 .xmm0])
        (.seq (.block (seeds ++ ([.mov .r10 (.reg .rsi), .mov .rsi (.reg .rdi), .alu .add .rsi (.imm 800)] : List Instr)))
          (.loop (step perm) .ne))))

/-- `vg_mldsa_masks_core`. -/
def core (fast : Bool) : Prog isa := coreWith (permute4C fast)

/-- `core` with the permutation inlined, which its proofs are about. -/
def coreI (fast : Bool) : Prog isa := coreWith (permute4 fast)

/-- The state whose quadwords are at `rdi + o` in steps of `s` to `st`, which moves `r9`. -/
def result (o s : Nat) : Prog isa :=
  loopN 25 s .rdi [.mov .r11 (.mem (at_ .rdx o)), .store (at_ .r9 0) .r11, .alu .add .r9 (.imm 8)]

/-- Blocks of the output, of 136 bytes, that move: from the first number to the second, and how many. -/
abbrev Join := Nat × Nat × Nat

/-- They move: the first 32 bytes, and then the others 32 at a time up to the end. -/
def join (j : Join) : Prog isa :=
  .seq (.block [.vmovdquLoad .l256 .xmm0 (at_ .r8 (136 * j.1)), .vmovdquStore .l256 (at_ .r8 (136 * j.2.1)) .xmm0])
    (loopN (136 * j.2.2 / 32) 32 .r8
      [.vmovdquLoad .l256 .xmm0 (at_ .rdx (136 * j.1 + 136 * j.2.2 % 32)),
        .vmovdquStore .l256 (at_ .rdx (136 * j.2.1 + 136 * j.2.2 % 32)) .xmm0])

/-- Every one of them, and the end. -/
def joinAll : List Join → Prog isa
  | [] => .block [.vop .vzeroupper]
  | j :: js => .seq (join j) (joinAll js)

/-- How the masks of a parameter set are sampled. -/
structure Sched where
  /-- The blocks of the message. -/
  blocks : Nat
  /-- The masks. -/
  masks : Nat
  /-- The blocks before the core's output. -/
  first : Nat
  plan : List Swap
  /-- Where the state of the message is in the end, and how far its quadwords are apart. -/
  hashAt : Nat
  hashStep : Nat
  joins : List Join
  /-- The mask whose seed the message is, counted from 1, and 0 if it is another message. -/
  own : Nat := 0

/-- ML-DSA-44's. -/
def sched4 : Sched where
  blocks := 7
  masks := 4
  first := 4
  plan := [none, none, some (2, 0), none, some (1, 0), none, some (3, 0)]
  hashAt := 0
  hashStep := 32
  joins := [(26, 10, 2), (19, 12, 3), (43, 19, 1), (37, 5, 5), (28, 20, 5)]

/-- ML-DSA-65's. -/
def sched5 : Sched where
  blocks := 7
  masks := 5
  first := 1
  plan := [some (1, 0), none, some (2, 1), some (1, 0), none, some (3, 1), some (2, 0), some (0, 0)]
  hashAt := 2368
  hashStep := 64
  joins := [(23, 10, 2), (12, 20, 3), (39, 12, 3), (29, 23, 2), (8, 29, 1), (34, 5, 5)]

/-- ML-DSA-87's. -/
def sched7 : Sched where
  blocks := 9
  masks := 7
  first := 4
  plan := [none, some (3, 1), none, none, some (2, 2), some (1, 0), some (3, 3), some (1, 1), some (2, 1), some (0, 1),
    some (0, 2)]
  hashAt := 2384
  hashStep := 64
  joins := [(37, 5, 1), (22, 6, 4), (34, 22, 3), (13, 34, 1), (26, 10, 4), (38, 25, 5), (43, 35, 5)]

/-- ML-DSA-44's for the first attempt. -/
def sched4First : Sched where
  blocks := 5
  masks := 4
  first := 4
  plan := [none, none, none, none, none]
  hashAt := 0
  hashStep := 32
  joins := [(4, 20, 5), (37, 5, 5), (26, 10, 5)]
  own := 4

/-- The schedules, by `ℓ`. -/
def schedOf (ℓ : Nat) : Sched := if ℓ = 4 then sched4 else if ℓ = 5 then sched5 else sched7

/-- The function of a schedule: `vg_mldsa_masks_ahead5` and `_ahead7`, and most of `_ahead4`. -/
def masksLanes (fast : Bool) (sfx : String) (c : Sched) : Prog isa :=
  .seq (.block [.alu .add .rdx (.imm (BitVec.ofNat 32 (136 * c.first))), .movImm64 .r9 (BitVec.ofNat 64 (planWord c.plan))])
    (.seq (.call ("vg_mldsa_masks_core" ++ sfx) (core fast))
      (.seq (result c.hashAt c.hashStep)
        (.seq (.block [.alu .sub .r8 (.imm (BitVec.ofNat 32 (136 * (c.first + c.plan.length))))]) (joinAll c.joins))))

/-- The padded seed of mask `m`, counted from 1, and zeros to the 680 bytes after the
working space, and `rsi` to them. -/
def lastSeed (m : Nat) : Prog isa :=
  .seq (.block [.mov .r10 (.reg .rdx), .mov .rsi (.reg .r8), .alu .add .rsi (.imm 3968), .mov32 .r11 (.imm 0)])
    (.seq (loopN 85 8 .rsi [.store (at_ .rdx 0) .r11])
      (.block ((List.range 8).flatMap (fun i => [.mov .rax (.mem (at_ .rdi (8 * i))), .store (at_ .rsi (8 * i)) .rax]) ++
        ([.mov .rax (.mem (at_ .rdi 64)), .alu .add .rax (.imm (BitVec.ofNat 32 (0x1f0000 + (m - 1)))), .store (at_ .rsi 64) .rax,
          .movImm64 .rax 0x8000000000000000, .store (at_ .rsi 128) .rax, .mov .rdx (.reg .r10)] : List Instr))))

/-- `vg_mldsa_masks_ahead4`: with fewer permutations if there is no message. -/
def masksFirst4 (fast : Bool) (sfx : String) : Prog isa :=
  .seq (.block [.alu .test .r9 (.reg .r9)])
    (.ite .ne (masksLanes fast sfx sched4) (.seq (lastSeed 4) (masksLanes fast sfx sched4First)))

/-- The AVX2 functions, by `ℓ`. -/
def aheadAvx2 (ℓ : Nat) : Prog isa :=
  if ℓ = 4 then masksFirst4 false "_avx2" else masksLanes false "_avx2" (schedOf ℓ)

end VG.Impl.MlDsa.X86_64.Sample.Lanes
