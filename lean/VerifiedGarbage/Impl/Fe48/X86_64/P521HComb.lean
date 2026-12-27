module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb

/-!
# P-521 on x86-64 with AVX512_IFMA: multiples of the generator by a signed comb

`[k]G` for a secret `k`, in vectors (`P521.lean`), from Hamburg's signed comb's
table (`VG_P521_HCOMB6`: 44 combs of 6 teeth 2 bits apart, 32 entries each)
for `B = k + (2^528 - 1 - n) / 2`. Digit `j < 44` is comb `j`'s in round 0,
and digit `44 + c` comb `c`'s in round 1, both read from the words of `B` at
`KD` (`digit`). The first accumulator takes round 0's digits and the second
round 1's (`Comb.lean`, with `D = E = 44`), and the sum is the first and twice
the second (`hsum`). P-521's products carry no factor (`ρ = 1`), so `σ = 1 / ρ`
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

Besides `P521Comb.lean`'s: `B` at `KD` (ten words), whose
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

/-! ## The parts without table reads

Functions of their own, which the comb for public scalars (`combPub`) calls too: inlined (`Code.inline`), each is the
block it calls, so the comb's code inlined is what it was. -/

/-- A call of the function `n` whose code is the block `l`. -/
def part (n : String) (l : List Instr) : Prog isa := .call ("vg_p521_hcomb_" ++ n ++ "_ifma") (.block l)

/-- `madd 11 SLOTS true mul8`, its blocks called. -/
def maddC : Prog isa :=
  .seq (part "madd1" (madd1 11 SLOTS true)) <| .seq mul8 <| .seq (part "madd2" (madd2 11 SLOTS true)) <| .seq mul8 <|
  .seq (part "madd3" (madd3 11 SLOTS true)) <| .seq mul8 (part "madd4" (madd4 11 SLOTS true))

/-- `stepE 11 SLOTS 44 44 ent mul8`, its addition's blocks called (`maddC`). -/
def stepC (ent : Prog isa) : Prog isa :=
  .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 44))] : List Instr))) <|
  .seq (.ite .e (.block []) (pair 11 SLOTS 44 ent)) <| .seq maddC (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 44))])

/-- `hsum 11 SLOTS mul4 SLOTS RI RI`, its blocks called. -/
def hsumC : Prog isa :=
  .seq (part "hsum0" (part2 11 SLOTS SLOTS ++ rhoV 11 RI)) <|
  .seq (.seq (part "dw0" (dw0 11 SLOTS)) <| .seq mul4 <| .seq (part "dw1" (dw1 11 SLOTS)) <| .seq mul4 <|
    .seq (part "dw2" (dw2 11 SLOTS)) <| .seq mul4 <| .seq (part "dw3" (dw3 11 SLOTS)) <| .seq mul4 (part "dw4" (dw4 11 SLOTS))) <|
  .seq (part "sum0" ([] ++ sum0 11 SLOTS)) <| .seq mul4 <| .seq (part "sum1" (sum1 11 SLOTS)) <| .seq mul4 <|
  .seq (part "sum2" (rhoV 11 RI ++ sum2 11 SLOTS)) <| .seq mul4 <| .seq (part "sum3" (sum3 11 SLOTS)) <| .seq mul4 <|
  .seq (part "sum4" (sum4 11 SLOTS)) mul4

/-- The accumulators from the first points and the next ones. -/
def start : Prog isa := part "start" (start1 11 SLOTS ++ rhoZ 11 RI ++ start2 11 SLOTS)

/-! ## The loop -/

/-- The first points: comb 0's in each round. -/
def first : Prog isa := .seq (pairF 11 SLOTS 44 ST point) (.block [.alu .add .rbx (.imm 1)])

/-- The accumulators, and the points after the first. -/
def set : Prog isa := .seq (pair 11 SLOTS 44 point) start

/-- `B`, and the constants. -/
def init : List Instr :=
  WinCfg.addConst 9 KS KD c0 ++ setConst 11 RI 1 ++ setConst 34 KC knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `[k]G` into `R`, twice its coordinates in Montgomery's form, for the `k` at `KS`, below the order. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <| .seq first <| .seq set <| .seq (.loop (stepC point) .ne) <| .seq hsumC (toW M)

/-! ## For public scalars

Signature verification's scalar is public, so its comb (`combPub`) reads each entry where it is instead of scanning
its comb's 32. The constant-time analysis sees what it reads public only where it reads it at known places from
public data: `B` is made from the scalar's words loaded and `c0`'s as immediates (`addC0`), and each digit reads
the two words of `B` its bits are in by `cmov` from all of them (`digitPub`). -/

/-- Word `i` of `c0`. -/
def c0w (i : Nat) : BitVec 64 := BitVec.ofNat 64 (c0 / 2 ^ (64 * i))

/-- `B = k + c0` at `KD`, ten words, from the nine of `k` at `KS`, through `r8` and `r9`. -/
def addC0 : List Instr :=
  ((List.range 9).flatMap fun i =>
    [.mov .r8 (.mem (at_ .rdi (KS + 8 * i))), .movImm64 .r9 (c0w i), .alu (if i = 0 then .add else .adc) .r8 (.reg .r9),
      .store (at_ .rdi (KD + 8 * i)) .r8]) ++
  [.mov32 .r8 (.imm 0), .alu .adc .r8 (.imm 0), .store (at_ .rdi (KD + 72)) .r8]

/-- `B`, and the constants. -/
def initPub : List Instr :=
  addC0 ++ setConst 11 RI 1 ++ setConst 34 KC knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `digit`, reading the bits from `o = 12 c + i` from the words `o / 64` and `o / 64 + 1` of `B`, which `cmov`
picks from all of them by `o / 64` in `r11`. -/
def digitPub : List Instr :=
  [.alu32 .xor .rcx (.reg .rcx), .mov .rax (.reg .rbx), .alu .sub .rax (.imm 44), .alu .sbb .rcx (.reg .rcx), .mov .rdx (.reg .rcx),
    .alu .add .rdx (.imm 1), .alu .and .rcx (.imm 44), .alu .add .rax (.reg .rcx),
    .mov .rcx (.reg .rax), .shift .shl .rcx 1, .alu .add .rcx (.reg .rax), .shift .shl .rcx 2, .alu .add .rcx (.reg .rdx),
    .mov .r11 (.reg .rcx), .shift .shr .r11 6, .alu .and .rcx (.imm 63),
    .mov .rax (.mem (at_ .rdi KD)), .mov .r9 (.mem (at_ .rdi (KD + 8)))] ++
  ((List.range 8).flatMap fun k => [.mov .rdx (.mem (at_ .rdi (KD + 8 * (k + 1)))), .alu .cmp .r11 (.imm (BitVec.ofNat 32 (k + 1))),
    .cmov .e .rax (.reg .rdx), .mov .rdx (.mem (at_ .rdi (KD + 8 * (k + 2)))), .cmov .e .r9 (.reg .rdx)]) ++
  [.shiftCl .shr .rax, .alu .xor .rcx (.imm 63), .shift .shl .r9 1, .shiftCl .shl .r9, .alu .or .rax (.reg .r9)] ++ digit.drop 18

/-- The entry `r8` at `rdx` (`table`) to `EN`. -/
def copyE : List Instr :=
  [.imul3 .rax .r8 144, .alu .add .rdx (.reg .rax),
    .vmovdqu32Load .xmm0 (at_ .rdx 0), .vmovdqu32Store (sc EN) .xmm0,
    .vmovdqu32Load .xmm0 (at_ .rdx 64), .vmovdqu32Store (sc (EN + 64)) .xmm0,
    .vmovdqu32Load .xmm0 (at_ .rdx 80), .vmovdqu32Store (sc (EN + 80)) .xmm0, .vop .vzeroupper]

/-- `point`, for a public scalar. -/
def pointPub : Prog isa := .call "vg_p521_hcomb_point_pub_ifma" <|
  .seq (.block (digitPub ++ index ++ table ++ copyE)) <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ gEnt ++ signE)

/-- `[k]G` as `comb`, for a public `k`. -/
def combPub (M : Mod) : Prog isa :=
  .seq (.block initPub) <| .seq (.seq (pairF 11 SLOTS 44 ST pointPub) (.block [.alu .add .rbx (.imm 1)])) <|
  .seq (.seq (pair 11 SLOTS 44 pointPub) start) <| .seq (.loop (stepC pointPub) .ne) <| .seq hsumC (toW M)

end VG.Impl.Fe48.X86_64.P521.HComb
