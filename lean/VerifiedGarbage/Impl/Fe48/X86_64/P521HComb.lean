module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64

/-!
# P-521 on x86-64 with AVX512_IFMA: multiples of the generator by a signed comb

`[k]G` for a secret `k`, in vectors (`P521.lean`), from Hamburg's signed comb's
table (`VG_P521_HCOMB6`: 44 combs of 6 teeth 2 bits apart, 32 entries each)
for `B = k + (2^528 - 1 - n) / 2`. Digit `j < 44` is comb `j`'s in round 0,
and digit `44 + c` comb `c`'s in round 1: the table of `B`'s bits at `TB` is
followed by its bits from the second on, so that both are read as round 0's.
The first accumulator takes round 0's digits and the second round 1's
(`Comb.lean`, with `D = E = 44`), and the sum is the first and twice the
second (`hsum`). P-521's products carry no factor (`ρ = 1`), so `σ = 1 / ρ`
is the accumulators' one at `RI`. No addition of the comb is of a point to
itself or its negative, nor of `O`, for any `k < n`
(`Proof/P521/HComb6Safe.lean`), so the comb sets no result after it.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.HComb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb
open VG.Impl.Fe48.X86_64.P521.Comb (KC EN KD RI E4 mul8)

/-! ## The working space

Besides the Booth comb's (`P521Comb.lean`): `B` at `KD` (ten words), whose
teeth each digit reads (`digit`). -/

/-- `(2^528 - 1 - n) / 2`. -/
def c0 : Nat := (2 ^ 528 - 1 - Spec.P521.curve.n) / 2

/-! ## The entries -/

/-- Digit `rbx` (`rbx < 88`): comb `c = rbx mod 44` of round `i` (`1` if
`rbx ≥ 44`), whose teeth are the bits `12 c + i + 2 j` (`j < 6`) of `B` at
`KD`: the twelve bits from `12 c + i` (as `booth` reads its window), their
even ones gathered into six (`0x555`, `0x333`, `0xF0F`, `0xFF`). The entry,
from 1, into `rax`: the low teeth `l + 1` if the top tooth is set, else
`32 - l`; and `r9` all ones if it is clear (the entry is negated). -/
def digit : List Instr :=
  [.mov .rax (.reg .rbx), .alu .sub .rax (.imm 44), .alu .sbb .rcx (.reg .rcx), .mov .rdx (.reg .rcx),
    .alu .add .rdx (.imm 1), .alu .and .rcx (.imm 44), .alu .add .rax (.reg .rcx),
    .mov .rcx (.reg .rax), .shift .shl .rcx 1, .alu .add .rcx (.reg .rax), .shift .shl .rcx 2, .alu .add .rcx (.reg .rdx),
    .mov .rdx (.reg .rcx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx KD)),
    .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 0x555),
    .mov .rdx (.reg .rax), .shift .shr .rdx 1, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x333),
    .mov .rdx (.reg .rax), .shift .shr .rdx 2, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0xF0F),
    .mov .rdx (.reg .rax), .shift .shr .rdx 4, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0xFF),
    .mov .rdx (.reg .rax), .shift .shr .rdx 5, .alu .sub .rdx (.imm 1), .mov .r9 (.reg .rdx),
    .alu .and .rdx (.imm 31), .alu .and .rax (.imm 31), .alu .xor .rax (.reg .rdx), .alu .add .rax (.imm 1)]

/-- `rdx` at the table of comb `rbx mod 44` (`rbx < 88`). -/
def table : List Instr :=
  [.mov .rax (.reg .rbx), .alu .sub .rax (.imm 44), .alu .sbb .rcx (.reg .rcx), .alu .and .rcx (.imm 44),
    .alu .add .rax (.reg .rcx), .mov32 .rcx (.imm 4608), .mul .rcx, .leaSym .rdx "VG_P521_HCOMB6",
    .alu .add .rdx (.reg .rax)]

/-- The four entries that the high bits choose to `E4`, then the one that the low bits do to `EN`. -/
def select : Prog isa :=
  .seq (rowsN 5 2 9 E4) <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E4))] : List Instr) ++
    ([0, 64, 80].flatMap fun c => tree 144 10 2 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr)) ++ ([.vop .vzeroupper] : List Instr))

/-- The point of digit `rbx`, as `(x, y, 0, 0)`: `r9` all ones if its top tooth is clear (it is negated). -/
def point : Prog isa := .call "vg_p521_hcomb_point_ifma" <|
  .seq (.block (digit ++ index ++ table)) <| .seq select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ gEnt ++ signE)

/-! ## The loop -/

/-- The first points: comb 0's in each round. -/
def first : Prog isa := .seq (pairF 11 SLOTS 44 ST point) (.block [.alu .add .rbx (.imm 1)])

/-- The accumulators, and the points after the first. -/
def set : Prog isa := .seq (pair 11 SLOTS 44 point) (.block (start1 11 SLOTS ++ rhoZ 11 RI ++ start2 11 SLOTS))

/-- `B`, and the constants. -/
def init : List Instr :=
  WinCfg.addConst 9 KS KD c0 ++ setConst 11 RI 1 ++ setConst 34 KC knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `[k]G` into `R`, twice its coordinates in Montgomery's form, for the `k` at `KS`, below the order. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <| .seq first <| .seq set <| .seq (.loop (stepE 11 SLOTS 44 44 point mul8) .ne) <|
  .seq (hsum 11 SLOTS mul4 SLOTS RI RI) (toW M)

end VG.Impl.Fe48.X86_64.P521.HComb
