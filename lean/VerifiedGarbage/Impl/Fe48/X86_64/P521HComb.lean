module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window

/-!
# P-521 on x86-64 with AVX512_IFMA: Hamburg's signed comb, its incomplete part

`[k]G` for a secret `k < n`, from the signed comb's tables (`VG_P521_HCOMB`,
`Impl/P521/HCombTable.lean`: 38 combs of 7 teeth 2 bits apart, over
`P = [(n + 1) / 2]G`), from the bits of `B = k + c₀` (`c₀ = (2^532 - 1 - n) / 2`,
`Proof/Weierstrass/Hamburg.lean`). Each of the two rounds has an accumulator of
its own, in a half of the `zmm` registers: round `r`'s takes the entries of
combs `0` to `36`, from the lowest, comb `c`'s for the teeth at bits
`14 c + r + 2 j` (`j < 7`). Every sum of a round's entries below comb `c` has a
signed bit at every other bit below `14 c + r`, so it is odd, below
`2^(14 c + r)` and, for `c ≤ 36`, below `n`: never the point at infinity, nor
the next entry or its negative. The additions are then those of Booth's comb
(`Comb.madd`), which do not hold for those. Comb `37` and the sum of the two
rounds are left to complete additions (`Impl/Ecdsa/X86_64/HambTail.lean`).

The digit of comb `c` in round `r` is `rbx = c + 37 r`: its teeth are read from
`B` (after a word of zeros at `KD`) by a shift and a compaction of every other
bit, as the entry's number from 1 and the sign of its `y` (`hbooth`), which the
selection of Booth's comb takes (`Comb.index`, `select`, `gEnt`, `signE`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.HComb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb
open VG.Impl.Fe48.X86_64.P521.Comb (KC EN KD RI E4 select)

/-- The offset of the scalar whose bits the comb reads: `(2^532 - 1 - n) / 2`. -/
def c0 : Nat := (2 ^ 532 - 1 - Spec.P521.curve.n) / 2

/-- `rcx` the round of digit `rbx` (`1` from `37`), and `rax` its comb, `rbx - 37 rcx`. -/
def round : List Instr :=
  [.mov32 .rcx (.imm 36), .alu .sub .rcx (.reg .rbx), .shift .shr .rcx 63, .alu32 .xor .rax (.reg .rax), .alu .sub .rax (.reg .rcx),
    .alu .and .rax (.imm 37), .alu .sub .rax (.reg .rbx), .alu32 .xor .rdx (.reg .rdx), .alu .sub .rdx (.reg .rax), .mov .rax (.reg .rdx)]

/-- The teeth of digit `rbx`, the bits `14 c + r + 2 j` (`j < 7`) of the number after a word of zeros at `d`, as the
low 7 bits of `rax`: the 64 bits from byte `(14 c + r) / 8`, shifted by `(14 c + r) % 8`, of which every other bit is
gathered. -/
def teeth (d : Nat) : List Instr :=
  round ++ [.mov .rdx (.reg .rax), .shift .shl .rdx 4, .shift .shl .rax 1, .alu .sub .rdx (.reg .rax), .alu .add .rdx (.reg .rcx),
    .mov .rcx (.reg .rdx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx (d + 8))), .alu .and .rcx (.imm 7),
    .shiftCl .shr .rax,
    .alu .and .rax (.imm 0x1555), .mov .rdx (.reg .rax), .shift .shr .rdx 1, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x1333),
    .mov .rdx (.reg .rax), .shift .shr .rdx 2, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x0F0F),
    .mov .rdx (.reg .rax), .shift .shr .rdx 4, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x7F)]

/-- Digit `rbx`'s entry, from 1, in `rax`, and `r9` all ones if its `y` is negated: with the low six teeth `l` and the
top one `t`, the entry `l + 1` if `t` is set, else `64 - l`, negated. -/
def hbooth (d : Nat) : List Instr :=
  teeth d ++ [.mov .rdx (.reg .rax), .shift .shr .rdx 6, .alu .sub .rdx (.imm 1), .mov .r9 (.reg .rdx), .alu .xor .rax (.reg .r9),
    .alu .and .rax (.imm 63), .alu .add .rax (.imm 1)]

/-- `rdx` at the table of digit `rbx`'s comb. -/
def table : List Instr :=
  round ++ [.mov32 .rcx (.imm 9216), .mul .rcx, .leaSym .rdx "VG_P521_HCOMB", .alu .add .rdx (.reg .rax)]

/-- The point of digit `rbx`, as `(x, y, 0, 0)`. -/
def point : Prog isa := .call "vg_p521_hcomb_point_ifma" <|
  .seq (.block (hbooth KD ++ index ++ table)) <| .seq select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ gEnt ++ signE)

/-- The points of digits `rbx` and `rbx + 37`, comb `rbx` of both rounds, into the halves of slot `f`. -/
def pairF (f : Nat) : Prog isa := pair 11 SLOTS 37 point f

/-- The entries of comb `rbx` added, and the next comb's selected, below comb 37. -/
def step : Prog isa := stepD 11 SLOTS 36 point Comb.mul8 37

/-- `B = k + c₀` after a word of zeros at `KD`, from `k` at `KS`; `1` and the constants. -/
def init : List Instr :=
  ([.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax] : List Instr) ++ WinCfg.addConst 9 KS (KD + 8) c0 ++
    setConst 11 RI 1 ++ setConst 34 KC knum ++ ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- Round 1's sum, in slot `SB` of 32 bytes (`part2`), also in slot `SE`, which the conversion of round 0's
(`toW`) does not write. -/
def keep1 : List Instr := copy 44 (SLOTS + 352 * SE) (SLOTS + 352 * SB)

/-- The sum in slot `f` of 32 bytes in projective coordinates: `[X, Y, ZZ, _]` by `[ZZZ, ZZ, ZZZ, _]`, for `mul4`. -/
def proj (f : Nat) : List Instr := limbs 11 [] fun i => let t := (22 + ·)
  [lds 11 SLOTS (t 0) f i, prm i (t 0) 3 2 0 0, prm (11 + i) (t 0) 1 0 1 1]

/-- `[k]G`'s incomplete part: round 0's sum of combs 0 to 36 as twice its projective coordinates in Montgomery's form at
`u`, `u + 72` and `u + 144`, and round 1's at `RX`, `RY` and `RZ`. The accumulators go to slots of 32 bytes of their own
(`part2`), round 1's also to where the conversion of round 0's does not write (`keep1`); `r10` is at the constants
again before the second conversion, whose products the first's clobbered. -/
def comb (M : Mod) (u : Nat) : Prog isa :=
  .seq (.block init) <|
  .seq (.seq (pairF ST) (.block [.alu .add .rbx (.imm 1)])) <|
  .seq (.seq (pairF SE) (.block (start1 11 SLOTS ++ rhoZ 11 RI ++ start2 11 SLOTS))) <|
  .seq (.loop step .ne) <|
  .seq (.block (part2 11 SLOTS SLOTS ++ keep1 ++ proj SA)) <| .seq mul4 <| .seq (toW M) <|
  .seq (.block (copy 9 u RX ++ copy 9 (u + 72) RY ++ copy 9 (u + 144) RZ ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC))] : List Instr) ++ proj SE)) <| .seq mul4 (toW M)

end VG.Impl.Fe48.X86_64.P521.HComb
