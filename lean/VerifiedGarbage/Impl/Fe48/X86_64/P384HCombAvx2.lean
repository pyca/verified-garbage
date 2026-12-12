module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384CombAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TComb

/-!
# P-384 on x86-64 with AVX2: multiples of the generator by a signed comb

`[k]G` for a secret `k`, with elements of eight limbs of 48 bits, from Hamburg's signed comb's table (`VG_P384_HCOMB6`: 32
combs of 6 teeth 2 bits apart, 32 entries each, in Montgomery's form) for `B = k + (2^384 - 1 - n) / 2`. The table of
`B`'s bits is that of `P384HComb.lean`, whose digit `j` is round 0's of comb `j` and digit `32 + c` round 1's of comb `c`.

Two accumulators, one for each round's sum (`[ZZ, ZZZ, Y, X]`, with `ZZ` and `ZZZ` times `ρ`), take each comb's two
entries in one step of the loop, their additions' products interleaved four to a vector. After the loop, the second
accumulator is doubled and added to the first, as with AVX512_IFMA (`Comb.lean`'s `hsum`), with the instructions of
AVX2. No addition is of a point to itself or its negative but the last, for `k₁` and `n - k₁` only
(`P384HComb.lean`), whose results the code that calls the comb sets.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Avx2.HComb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.CombAvx2 (y t)
open VG.Impl.Fe48.X86_64.P384.Comb (RX RY RZ DX KS)
open VG.Impl.Fe48.X86_64.P384.HComb (K6 TB c0 sgV table)

/-! ## The working space

That of `P384CombAvx2.lean`, with `B` at `KD` (seven words) and the table of its bits at `TB` (768 bytes), as in
`P384HComb.lean`. -/

def KC : Nat := 3296
def EN : Nat := 3648
def KD : Nat := 3776

/-! ## The entries -/

/-- The point of digit `63 - rbx` into slot `SE`, as `(x, y, 0, 0)`, negated if its top tooth is clear. -/
def pointCode : List Instr :=
  ([.alu .xor .rbx (.imm 63)] : List Instr) ++ K6.hsignMask 2 0 ++ ([.mov .r9 (.reg .rcx)] : List Instr) ++ K6.hdigit 2 0 ++
    CombAvx2.index ++ table ++ selPassY EN 32 96 3 (qY 6) ++
    ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ limbsV .avx2 ++ saveE .avx2 ++
    ([.alu .xor .rbx (.imm 63)] : List Instr)

def point : Prog isa := .call "vg_p384_hcomb_point_avx2" (.block pointCode)

/-! ## The doubling

Of `[ZZ, ZZZ, Y, X]` in slot `SB`, with `ZZ` and `ZZZ` times `ρ`, and `σ = 1 / ρ` in the second factors' slots: with
`U = 2 Y`, `V = U²`, `W = U V`, `S = X V` and `M = 3 (X - Z²) (X + Z²)`, it is `X' = M² - 2 S`, `Y' = M (S - X') - W Y`,
`ZZ' = V ZZ` and `ZZZ' = W ZZZ`, of `Z' = 2 Y Z` (`Comb.lean`'s `dw0` to `dw4`). -/

section
variable (n base : Nat)

/-- A limb of the second factors, where products take it. -/
def ysl (i : Nat) : MemOp := at_ .rdi (YS n + 32 * i)

/-- `[ZZ, U, Y, X]` by `[σ, U, σ, σ]`. -/
def dw0 : List Instr := Vec.avx2.limbsY n [(31, 2)] fun bl i =>
  [Vec.avx2.lds n base i SB i, Vec.avx2.pad (t n 0) i i, Vec.avx2.prm (t n 0) (t n 0) 2 2 2 2, bl i (t n 0) 31,
    Vec.avx2.ldm (y n) (ysl n i), bl (y n) (t n 0) 31]

/-- After `[Z², V, _, _]`: `[X - Z², X, U, V]` by `[X + Z², V, V, ZZ]`. -/
def dw1 : List Instr := Vec.avx2.limbsY n [(29, 1), (30, 4), (31, 8)] fun bl i =>
  [Vec.avx2.lds n base (t n 0) SB i, Vec.avx2.prm (t n 1) i 0 0 0 0, Vec.avx2.prm (y n) i 1 1 1 1, Vec.avx2.prm i (t n 0) 3 3 3 3,
    Vec.avx2.psb (t n 2) i (t n 1), Vec.avx2.pad (t n 1) i (t n 1), Vec.avx2.pad (t n 3) (t n 0) (t n 0), Vec.avx2.prm (t n 4) (t n 0) 0 0 0 0,
    bl i (t n 2) 29, bl i (t n 3) 30, bl i (y n) 31, bl (y n) (t n 1) 29, bl (y n) (t n 4) 31]

/-- After `[M / 3, S, W, ZZ']`, which go to slot `ST`, and `M` to slot `SE`: `[M, W, W, W]` by `[M, ZZZ, Y, M]`. -/
def dw2 : List Instr := Vec.avx2.limbsY n [(29, 1), (30, 6)] fun bl i =>
  [Vec.avx2.sts n base ST i i, Vec.avx2.lds n base (t n 0) SB i, Vec.avx2.pad (t n 1) i i, Vec.avx2.pad (t n 1) (t n 1) i,
    Vec.avx2.prm (t n 1) (t n 1) 0 0 0 0, Vec.avx2.sts n base SE i (t n 1), Vec.avx2.prm i i 2 2 2 2, bl i (t n 1) 29,
    Vec.avx2.mov (y n) (t n 1), bl (y n) (t n 0) 30]

/-- After `[M², ZZZ', W Y, _]`: `[ZZ', ZZZ', W Y, X']` to slot `SB`, and `M` by `S - X'`. -/
def dw3 : List Instr := Vec.avx2.limbsY n [(29, 1), (30, 8)] fun bl i =>
  [Vec.avx2.lds n base (t n 0) ST i, Vec.avx2.prm (t n 4) (t n 0) 3 3 3 3, Vec.avx2.prm (t n 0) (t n 0) 1 1 1 1, Vec.avx2.prm (t n 1) i 0 0 0 0,
    Vec.avx2.pad (t n 2) (t n 0) (t n 0), Vec.avx2.psb (t n 2) (t n 1) (t n 2), Vec.avx2.psb (t n 3) (t n 0) (t n 2), bl i (t n 2) 30,
    bl i (t n 4) 29, Vec.avx2.sts n base SB i i, Vec.avx2.lds n base i SE i, Vec.avx2.prm i i 0 0 0 0, Vec.avx2.mov (y n) (t n 3)]

/-- After `M (S - X')`: `Y'` into slot `SB`. -/
def dw4 : List Instr := Vec.avx2.limbs n [(31, 4)] fun bl _ i =>
  [Vec.avx2.lds n base (t n 0) SB i, Vec.avx2.prm (t n 1) i 0 0 0 0, Vec.avx2.psb (t n 1) (t n 1) (t n 0), bl (t n 0) (t n 1) 31,
    Vec.avx2.sts n base SB i (t n 0)]

end

/-- `σ` as the second factors, through `RI`. -/
def sgY : List Instr := setConst 8 P384.RI (limbWords sgV) ++ riY .avx2

/-- The doubling of slot `SB`, with the products of `mul4`. -/
def dblB (mul4 : Prog isa) : Prog isa :=
  .seq (.block (dw0 8 SLOTS)) <| .seq mul4 <| .seq (.block (dw1 8 SLOTS)) <| .seq mul4 <| .seq (.block (dw2 8 SLOTS)) <| .seq mul4 <|
  .seq (.block (dw3 8 SLOTS)) <| .seq mul4 (.block (dw4 8 SLOTS))

/-! ## The loop

Two accumulators, for the two rounds: chain 0's, round 0's sum, in slot `SA`, and chain 1's, round 1's, in slot `SB`,
each `[ZZ, ZZZ, Y, X]` with `ZZ` and `ZZZ` times `ρ`. A step adds comb `j`'s entry of each, in five products of four:
chain 1's addition in its first four, and chain 0's from its second to its fifth, whose last two products are the
next entry's `U₂` and `S₂`. The step takes chain 1's entry before its first product and chain 0's next one before its
fourth. Elements a later block needs are in slots `ST`, and in slots `U0` to `U2` from `UB`. -/

def UB : Nat := 4096

section

/-- After the products `[U₂', S₂', Y P³, R (X P² - X')]` of chain 0's addition and its next: that addition's `Y'` into slot `SA`, and `[_, _, P', R']` of the next to slot `ST`. -/
def l0a : List Instr := Vec.avx2.limbs 8 [(20, 4)] fun bl _ i =>
  [Vec.avx2.lds 8 SLOTS (t 8 0) SA i, Vec.avx2.prm (t 8 1) i 3 3 3 3, Vec.avx2.psb (t 8 1) (t 8 1) i, bl (t 8 0) (t 8 1) 20,
    Vec.avx2.sts 8 SLOTS SA i (t 8 0), Vec.avx2.prm (t 8 2) i 0 0 0 1, Vec.avx2.prm (t 8 3) (t 8 0) 3 3 3 2,
    Vec.avx2.psb (t 8 2) (t 8 2) (t 8 3), Vec.avx2.sts 8 SLOTS ST i (t 8 2)]

/-- Chain 1's `[ZZ x, ZZZ y, P'², R'²]` by its entry `(x, y)` in slot `SE`: `[ZZ, ZZZ, P', R']` by `[x, y, P', R']`. -/
def l0b : List Instr := Vec.avx2.limbsY 8 [(28, 12)] fun bl i =>
  [Vec.avx2.lds 8 SLOTS i SB i, Vec.avx2.lds 8 SLOTS (t 8 0) ST i, bl i (t 8 0) 28, Vec.avx2.lds 8 SLOTS (y 8) SE i, bl (y 8) (t 8 0) 28]

/-- After `[U₂, S₂, P'², R'²]`: products to slot `U1`; `[P, R, P', X']` (to slot `U0`) by `[P, R, P'², P'²]`. -/
def l1 : List Instr := Vec.avx2.limbsY 8 [(19, 3), (24, 8)] fun bl i =>
  [Vec.avx2.sts 8 UB 1 i i, Vec.avx2.lds 8 SLOTS (t 8 0) SB i, Vec.avx2.prm (t 8 1) (t 8 0) 3 2 3 2, Vec.avx2.psb (t 8 1) i (t 8 1),
    Vec.avx2.lds 8 SLOTS (t 8 2) ST i, Vec.avx2.lds 8 SLOTS (t 8 3) SA i, bl (t 8 2) (t 8 3) 24, bl (t 8 2) (t 8 1) 19,
    Vec.avx2.sts 8 UB 0 i (t 8 2), Vec.avx2.prm (y 8) i 2 2 2 2, bl (y 8) (t 8 1) 19, Vec.avx2.mov i (t 8 2)]

/-- After `[P², R², P'³, X' P'²]`: products to slot `U2`; `[ZZ, X, P, ZZ']` by `[P², P², P², P'²]`. -/
def l2 : List Instr := Vec.avx2.limbsY 8 [(20, 4), (24, 8)] fun bl i =>
  [Vec.avx2.sts 8 UB 2 i i, Vec.avx2.lds 8 SLOTS (t 8 1) SB i, Vec.avx2.prm (t 8 1) (t 8 1) 0 3 0 0, bcq 8 UB (t 8 2) 0 i 0,
    bl (t 8 1) (t 8 2) 20, bcq 8 SLOTS (t 8 3) SA i 0, bl (t 8 1) (t 8 3) 24, Vec.avx2.prm (y 8) i 0 0 0 0, bcq 8 UB (t 8 4) 1 i 2,
    bl (y 8) (t 8 4) 24, Vec.avx2.mov i (t 8 1)]

/-- After `[ZZ P², X P², P³, ZZ' P'²]`: chain 1's `ZZ` and `X` into slot `SB`, chain 0's `ZZ` into slot `SA`, and the second factors `[X P² - X₁, P³, P³, P'³]`. -/
def l3a : List Instr := Vec.avx2.limbsY 8 [(17, 1), (24, 8)] fun bl i =>
  [bcq 8 UB (t 8 0) 2 i 1, Vec.avx2.prm (t 8 1) i 2 2 2 2, Vec.avx2.prm (t 8 2) i 1 1 1 1, Vec.avx2.psb (t 8 0) (t 8 0) (t 8 1),
    Vec.avx2.psb (t 8 0) (t 8 0) (t 8 2), Vec.avx2.psb (t 8 0) (t 8 0) (t 8 2), Vec.avx2.psb (t 8 3) (t 8 2) (t 8 0),
    Vec.avx2.lds 8 SLOTS (t 8 4) SB i, bl (t 8 4) i 17, bl (t 8 4) (t 8 0) 24, Vec.avx2.sts 8 SLOTS SB i (t 8 4),
    Vec.avx2.lds 8 SLOTS (t 8 5) SA i, Vec.avx2.prm (t 8 2) i 3 3 3 3, bl (t 8 5) (t 8 2) 17, Vec.avx2.sts 8 SLOTS SA i (t 8 5),
    Vec.avx2.prm (y 8) i 2 2 2 2, bl (y 8) (t 8 3) 17, bcq 8 UB (t 8 2) 2 i 2, bl (y 8) (t 8 2) 24]

/-- The first factors `[R, ZZZ, Y, ZZZ']`, whose second ones are in place. -/
def l3b : List Instr := Vec.avx2.limbs 8 [(17, 1), (24, 8)] fun bl _ i =>
  [Vec.avx2.lds 8 SLOTS i SB i, bcq 8 UB (t 8 0) 0 i 1, bl i (t 8 0) 17, bcq 8 SLOTS (t 8 1) SA i 1, bl i (t 8 1) 24]

/-- After `[R (X P² - X₁), ZZZ P³, Y P³, ZZZ' P'³]`: chain 1's `ZZZ` and `Y` into slot `SB`, chain 0's `ZZZ` and `X` into slot `SA`; `[ZZ', ZZZ', Y', R']` by `[x', y', P'³, X' P'² - X'₁]` for the next entry `(x', y')` of chain 0 in slot `SE`. -/
def l4 : List Instr := Vec.avx2.limbsY 8 [(18, 2), (20, 4), (24, 8)] fun bl i =>
  [Vec.avx2.prm (t 8 0) i 0 0 0 0, Vec.avx2.psb (t 8 0) (t 8 0) i, Vec.avx2.lds 8 SLOTS (t 8 1) SB i, bl (t 8 1) i 18,
    bl (t 8 1) (t 8 0) 20, Vec.avx2.sts 8 SLOTS SB i (t 8 1), Vec.avx2.lds 8 UB (t 8 2) 2 i, bcq 8 UB (t 8 3) 1 i 3,
    Vec.avx2.prm (t 8 4) (t 8 2) 2 2 2 2, Vec.avx2.psb (t 8 3) (t 8 3) (t 8 4), Vec.avx2.prm (t 8 5) (t 8 2) 3 3 3 3,
    Vec.avx2.psb (t 8 3) (t 8 3) (t 8 5), Vec.avx2.psb (t 8 3) (t 8 3) (t 8 5), Vec.avx2.lds 8 SLOTS (t 8 0) SA i,
    Vec.avx2.prm (t 8 1) i 3 3 3 3, bl (t 8 0) (t 8 1) 18, bl (t 8 0) (t 8 3) 24, Vec.avx2.sts 8 SLOTS SA i (t 8 0),
    Vec.avx2.lds 8 SLOTS (t 8 1) ST i, bl (t 8 0) (t 8 1) 24, Vec.avx2.lds 8 SLOTS (y 8) SE i, Vec.avx2.psb (t 8 5) (t 8 5) (t 8 3),
    bl (y 8) (t 8 2) 20, bl (y 8) (t 8 5) 24, Vec.avx2.mov i (t 8 0)]

/-- Chain 1's first entry, from slot `SE` to slot `U0`. -/
def c1 : List Instr := Vec.avx2.limbs 8 [] fun _ _ i =>
  [Vec.avx2.lds 8 SLOTS (t 8 0) SE i, Vec.avx2.sts 8 UB 0 i (t 8 0)]

/-- Chain 0's first entry `(x₀, y₀, 0, 1)`, from slot `SE` to slot `U1`, and `[1, x₁, y₁, x₀]` for chain 1's `(x₁, y₁)` in slot `U0`. -/
def c2 : List Instr := Vec.avx2.limbs 8 [(22, 6)] fun bl _ i =>
  [Vec.avx2.lds 8 SLOTS (t 8 0) SE i, Vec.avx2.sts 8 UB 1 i (t 8 0), Vec.avx2.prm i (t 8 0) 3 3 3 0, Vec.avx2.lds 8 UB (t 8 1) 0 i,
    Vec.avx2.prm (t 8 1) (t 8 1) 0 0 1 0, bl i (t 8 1) 22]

/-- After `[ρ, X₁, Y₁, X₀]`: chain 1's accumulator `[ρ, ρ, Y₁, X₁]` into slot `SB`, and chain 0's `[ρ, ρ, _, X₀]` into slot `SA`. -/
def c3 : List Instr := Vec.avx2.limbs 8 [] fun _ _ i =>
  [Vec.avx2.prm (t 8 0) i 0 0 2 1, Vec.avx2.sts 8 SLOTS SB i (t 8 0), Vec.avx2.prm (t 8 1) i 0 0 0 3, Vec.avx2.sts 8 SLOTS SA i (t 8 1)]

/-- `[x, y, 0, y₀]` for chain 0's next entry `(x, y)` in slot `SE`. -/
def c4 : List Instr := Vec.avx2.limbs 8 [(19, 3), (24, 8)] fun bl pn i =>
  [Vec.avx2.lds 8 SLOTS (t 8 0) SE i, pn i (t 8 0) 19, bcq 8 UB (t 8 1) 1 i 1, bl i (t 8 1) 24]

/-- After the last products: chain 0's last `Y'` into slot `SA`. -/
def l0f : List Instr := Vec.avx2.limbs 8 [(20, 4)] fun bl _ i =>
  [Vec.avx2.lds 8 SLOTS (t 8 0) SA i, Vec.avx2.prm (t 8 1) i 3 3 3 3, Vec.avx2.psb (t 8 1) (t 8 1) i, bl (t 8 0) (t 8 1) 20,
    Vec.avx2.sts 8 SLOTS SA i (t 8 0)]

end

/-- `1` in lane `3` of slot `SE`. -/
def one1 : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ ((List.range 7).map fun i => .store (sc (la SE 3 (i + 1))) .rax) ++
    ([.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] : List Instr)

/-- `1 / R` at `P384.RI` again. -/
def rhoU : List Instr := setConst 8 P384.RI (limbWords rInv)

/-- The first entries of the chains (digits `32` and `0`), and chain 0's second's `U₂` and `S₂` (digit `1`). -/
def start : Prog isa :=
  .seq (.block ([.alu .add .rbx (.imm 31)] : List Instr)) <| .seq point <| .seq (.block c1) <|
  .seq (.block ([.alu .add .rbx (.imm 32)] : List Instr)) <| .seq point <| .seq (.block one1) <| .seq (.block c2) <|
  .seq (.block (riY .avx2)) <| .seq (.seq (mul4 .avx2) (.block c3)) <|
  .seq (.block ([.alu .sub .rbx (.imm 1)] : List Instr)) <| .seq point <| .seq (.block c4) <| .seq (.block (riY .avx2)) (mul4 .avx2)

/-- Step `j`, with `rbx` at `63 - j`: comb `j`'s entries added, and comb `j + 1`'s of chain 0 selected if `j < 31`. -/
def step : Prog isa :=
  .seq (.block l0a) <| .seq (.block ([.alu .sub .rbx (.imm 32)] : List Instr)) <| .seq point <|
  .seq (.block ([.alu .add .rbx (.imm 32)] : List Instr)) <|
  .seq (.seq (.block l0b) <| .seq (mul4 .avx2) <| .seq (.block l1) <| .seq (mul4 .avx2) <| .seq (.block l2) <| .seq (mul4 .avx2) (.block l3a)) <|
  .seq (.block ([.alu .sub .rbx (.imm 1), .alu .cmp .rbx (.imm 31)] : List Instr)) <| .seq (.ite .e (.block []) point) <|
  .seq (.seq (.block l3b) <| .seq (mul4 .avx2) <| .seq (.block l4) (mul4 .avx2)) (.block [.alu .cmp .rbx (.imm 31)])

/-! ## The sum

Of the first accumulator and twice the second, as with AVX512_IFMA (`Comb.lean`'s `hsum`): the doubling of slot `SB`,
then the sum, with the instructions of AVX2 and `ρ` as the second factors before its third product. -/

section
variable (n base : Nat)

/-- `[X₁, Y₁, X₂, Y₂]` by `[ZZ₂, ZZZ₂, ZZ₁, ZZZ₁]`. -/
def sum0 : List Instr := Vec.avx2.limbsY n [(31, 12)] fun bl i =>
  [Vec.avx2.lds n base i SA i, Vec.avx2.lds n base (t n 0) SB i, Vec.avx2.prm (y n) (t n 0) 0 1 0 1, Vec.avx2.prm (t n 1) i 0 1 0 1, bl (y n) (t n 1) 31, Vec.avx2.prm i i 3 2 3 2,
    Vec.avx2.prm (t n 0) (t n 0) 3 2 3 2, bl i (t n 0) 31]

/-- After `[U₁, S₁, U₂, S₂]`: `[P, R, ZZ₁, ZZZ₁]` by `[P, R, ZZ₂, ZZZ₂]`. -/
def sum1 : List Instr := Vec.avx2.limbsY n [(31, 12)] fun bl i =>
  [Vec.avx2.sts n base ST i i, Vec.avx2.prm (t n 0) i 2 3 2 3, Vec.avx2.psb i (t n 0) i, Vec.avx2.sts n base SE i i, Vec.avx2.lds n base (t n 0) SA i, Vec.avx2.prm (t n 0) (t n 0) 0 1 0 1,
    Vec.avx2.lds n base (t n 1) SB i, Vec.avx2.prm (t n 1) (t n 1) 0 1 0 1, Vec.avx2.mov (y n) i, bl (y n) (t n 1) 31, bl i (t n 0) 31]

/-- After `[P², R², ZZ₁ ZZ₂, ZZZ₁ ZZZ₂]`: `[P, R², U₁, ZZ₁ ZZ₂]` by `[P², ρ, P², P²]`, for `ρ` in lane `1` of the second factors. -/
def sum2 : List Instr := Vec.avx2.limbsY n [(29, 1), (30, 2), (31, 4)] fun bl i =>
  [Vec.avx2.sts n base SA i i, Vec.avx2.prm (t n 0) i 0 0 0 0, Vec.avx2.lds n (YS n) (y n) 0 i, bl (t n 0) (y n) 30, Vec.avx2.mov (y n) (t n 0), Vec.avx2.prm i i 1 1 1 2,
    Vec.avx2.lds n base (t n 0) SE i, bl i (t n 0) 29, Vec.avx2.lds n base (t n 1) ST i, Vec.avx2.prm (t n 1) (t n 1) 0 0 0 0, bl i (t n 1) 31]

/-- After `[P³, ρ R², U₁ P², ZZ]`: `[R, S₁, ZZZ₁ ZZZ₂, _]` by `[U₁ P² - X, P³, P³, _]`. -/
def sum3 : List Instr := Vec.avx2.limbsY n [(29, 1), (30, 2), (31, 4)] fun bl i =>
  [Vec.avx2.prm (t n 0) i 1 1 1 1, Vec.avx2.prm (t n 1) i 2 2 2 2, Vec.avx2.prm (y n) i 0 0 0 0, Vec.avx2.psb (t n 0) (t n 0) (y n), Vec.avx2.psb (t n 0) (t n 0) (t n 1),
    Vec.avx2.psb (t n 0) (t n 0) (t n 1), Vec.avx2.psb (t n 1) (t n 1) (t n 0), bl (y n) (t n 1) 29, bl i (t n 0) 29, Vec.avx2.sts n base SB i i, Vec.avx2.lds n base i SE i,
    Vec.avx2.prm i i 1 1 1 1, Vec.avx2.lds n base (t n 0) ST i, bl i (t n 0) 30, Vec.avx2.lds n base (t n 1) SA i, Vec.avx2.prm (t n 1) (t n 1) 3 3 3 3, bl i (t n 1) 31]

/-- After `[R (U₁ P² - X), S₁ P³, ZZZ, _]`: projective coordinates, `[X, Y, ZZ, _]` by `[ZZZ, ZZ, ZZZ, _]`. -/
def sum4 : List Instr := Vec.avx2.limbsY n [(29, 1), (30, 2)] fun bl i =>
  [Vec.avx2.prm (t n 0) i 0 0 0 0, Vec.avx2.psb (t n 0) (t n 0) i, Vec.avx2.prm (y n) i 2 2 2 2, Vec.avx2.lds n base (t n 1) SB i, Vec.avx2.prm i (t n 1) 3 3 3 3, bl (y n) i 30,
    bl i (t n 1) 29, bl i (t n 0) 30]

end

/-- The sum of the accumulators, with the products of `mul4`. -/
def sum (mul4 : Prog isa) : Prog isa :=
  .seq (.seq (.block (sum0 8 SLOTS)) <| .seq mul4 <| .seq (.block (sum1 8 SLOTS)) mul4) <| .seq (.block (riY .avx2)) <|
  .seq (.block (sum2 8 SLOTS)) <| .seq mul4 <| .seq (.block (sum3 8 SLOTS)) <| .seq mul4 <| .seq (.block (sum4 8 SLOTS)) mul4

/-- `B` and the table of its bits, and the constants. -/
def init : Prog isa :=
  .seq (.block (WinCfg.addConst 6 KS KD c0)) <| .seq (bits KD TB 56) <|
  .block (copy 1 (TB + 760) (TB + 377) ++ copy 47 (TB + 384) (TB + 1) ++ setConst 8 P384.RI (limbWords rInv) ++
    setConst 28 KC (knum .avx2) ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr))

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero, but `k₁` and
`n - k₁` (`P384HComb.lean`). -/
def comb (M : Mod) : Prog isa :=
  .seq init <| .seq start <| .seq (.loop step .ne) <| .seq (.block (l0f ++ sgY)) <| .seq (dblB (mul4 .avx2)) <|
  .seq (.block rhoU) <| .seq (sum (mul4 .avx2)) (Avx2.Comb.toR M)

end VG.Impl.Fe48.X86_64.P384.Avx2.HComb
