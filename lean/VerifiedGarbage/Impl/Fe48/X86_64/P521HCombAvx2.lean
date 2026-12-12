module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521CombAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HCombAvx2

/-!
# P-521 on x86-64 with AVX2: multiples of the generator by a signed comb

`[k]G` for a secret `k`, with elements of nine limbs of 58 bits (`P521Avx2.lean`), from Hamburg's signed comb's table
(`VG_P521_HCOMB6`: 44 combs of 6 teeth 2 bits apart, 32 entries each) for `B = k + (2^528 - 1 - n) / 2`. Digit `j` is that of
`P521HComb.lean` (comb `j mod 44` of round `j / 44`, read from the words of `B` at `KD`).

Two accumulators, one for each round's sum, as `P384HCombAvx2.lean`'s for nine limbs: step `j` of the loop adds comb `j`'s
entry of round 0 to the first and of round 1 to the second, and the sum is the first plus twice the second. P-521's products
carry no factor, so its second factors `ρ` and `σ` are one (`sg1`). No addition of the comb is of a point to itself or its
negative, nor of `O`, for any `0 < k < n` (`Proof/P521/HComb6Safe.lean`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Avx2.HComb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P521.Avx2.Comb (KC EN KD)
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb (dw0 dw1 dw2 dw3 dw4)
open VG.Impl.Fe48.X86_64.CombAvx2 (y t)

/-! ## The entries -/

/-- `rbx` to `87 - rbx`, through `rax`. -/
def rev : List Instr := [.mov32 .rax (.imm 87), .alu .sub .rax (.reg .rbx), .mov .rbx (.reg .rax)]

/-- The point of digit `87 - rbx` into slot `SE`, as `(x, y, 0, 0)`, negated if its top tooth is clear. -/
def pointCode : List Instr :=
  rev ++ P521.HComb.digit ++ CombAvx2.index ++ P521.HComb.table ++ selPassY EN 32 144 5 (qY 9) ++
    ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ gEnt ++ saveE ++ rev

def point : Prog isa := .call "vg_p521_hcomb_point_avx2" (.block pointCode)

/-! ## The doubling (`P384HCombAvx2.lean`) -/

/-- One, `σ`, as the second factors. -/
def sg1 : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++
    ((List.range 32).map fun j => .store (at_ .rdi (YS 9 + 32 + 8 * j)) .rax) ++
    ([.mov32 .rax (.imm 1)] : List Instr) ++ ((List.range 4).map fun k => .store (at_ .rdi (YS 9 + 8 * k)) .rax)

/-- The doubling of slot `SB`, with the products of `mul4`. -/
def dblB : Prog isa :=
  .seq (.block (dw0 9 SLOTS)) <| .seq mul4 <| .seq (.block (dw1 9 SLOTS)) <| .seq mul4 <| .seq (.block (dw2 9 SLOTS)) <| .seq mul4 <|
  .seq (.block (dw3 9 SLOTS)) <| .seq mul4 (.block (dw4 9 SLOTS))

/-! ## The loop

Two accumulators, for the two rounds: chain 0's, round 0's sum, in slot `SA`, and chain 1's, round 1's, in slot `SB`,
each `[ZZ, ZZZ, Y, X]`. A step adds comb `j`'s entry of each, in five products of four, as `P384HCombAvx2.lean`'s. -/

def UB : Nat := 5888

section

/-- After the products `[U₂', S₂', Y P³, R (X P² - X')]` of chain 0's addition and its next: that addition's `Y'` into slot `SA`, and `[_, _, P', R']` of the next to slot `ST`. -/
def l0a : List Instr := Vec.avx2.limbs 9 [(20, 4)] fun bl _ i =>
  [Vec.avx2.lds 9 SLOTS (t 9 0) SA i, Vec.avx2.prm (t 9 1) i 3 3 3 3, Vec.avx2.psb (t 9 1) (t 9 1) i, bl (t 9 0) (t 9 1) 20,
    Vec.avx2.sts 9 SLOTS SA i (t 9 0), Vec.avx2.prm (t 9 2) i 0 0 0 1, Vec.avx2.prm (t 9 3) (t 9 0) 3 3 3 2,
    Vec.avx2.psb (t 9 2) (t 9 2) (t 9 3), Vec.avx2.sts 9 SLOTS ST i (t 9 2)]

/-- Chain 1's `[ZZ x, ZZZ y, P'², R'²]` by its entry `(x, y)` in slot `SE`: `[ZZ, ZZZ, P', R']` by `[x, y, P', R']`. -/
def l0b : List Instr := Vec.avx2.limbsY 9 [(28, 12)] fun bl i =>
  [Vec.avx2.lds 9 SLOTS i SB i, Vec.avx2.lds 9 SLOTS (t 9 0) ST i, bl i (t 9 0) 28, Vec.avx2.lds 9 SLOTS (y 9) SE i, bl (y 9) (t 9 0) 28]

/-- After `[U₂, S₂, P'², R'²]`: products to slot `U1`; `[P, R, P', X']` (to slot `U0`) by `[P, R, P'², P'²]`. -/
def l1 : List Instr := Vec.avx2.limbsY 9 [(19, 3), (24, 8)] fun bl i =>
  [Vec.avx2.sts 9 UB 1 i i, Vec.avx2.lds 9 SLOTS (t 9 0) SB i, Vec.avx2.prm (t 9 1) (t 9 0) 3 2 3 2, Vec.avx2.psb (t 9 1) i (t 9 1),
    Vec.avx2.lds 9 SLOTS (t 9 2) ST i, Vec.avx2.lds 9 SLOTS (t 9 3) SA i, bl (t 9 2) (t 9 3) 24, bl (t 9 2) (t 9 1) 19,
    Vec.avx2.sts 9 UB 0 i (t 9 2), Vec.avx2.prm (y 9) i 2 2 2 2, bl (y 9) (t 9 1) 19, Vec.avx2.mov i (t 9 2)]

/-- After `[P², R², P'³, X' P'²]`: products to slot `U2`; `[ZZ, X, P, ZZ']` by `[P², P², P², P'²]`. -/
def l2 : List Instr := Vec.avx2.limbsY 9 [(20, 4), (24, 8)] fun bl i =>
  [Vec.avx2.sts 9 UB 2 i i, Vec.avx2.lds 9 SLOTS (t 9 1) SB i, Vec.avx2.prm (t 9 1) (t 9 1) 0 3 0 0, bcq 9 UB (t 9 2) 0 i 0,
    bl (t 9 1) (t 9 2) 20, bcq 9 SLOTS (t 9 3) SA i 0, bl (t 9 1) (t 9 3) 24, Vec.avx2.prm (y 9) i 0 0 0 0, bcq 9 UB (t 9 4) 1 i 2,
    bl (y 9) (t 9 4) 24, Vec.avx2.mov i (t 9 1)]

/-- After `[ZZ P², X P², P³, ZZ' P'²]`: chain 1's `ZZ` and `X` into slot `SB`, chain 0's `ZZ` into slot `SA`, and the second factors `[X P² - X₁, P³, P³, P'³]`. -/
def l3a : List Instr := Vec.avx2.limbsY 9 [(17, 1), (24, 8)] fun bl i =>
  [bcq 9 UB (t 9 0) 2 i 1, Vec.avx2.prm (t 9 1) i 2 2 2 2, Vec.avx2.prm (t 9 2) i 1 1 1 1, Vec.avx2.psb (t 9 0) (t 9 0) (t 9 1),
    Vec.avx2.psb (t 9 0) (t 9 0) (t 9 2), Vec.avx2.psb (t 9 0) (t 9 0) (t 9 2), Vec.avx2.psb (t 9 3) (t 9 2) (t 9 0),
    Vec.avx2.lds 9 SLOTS (t 9 4) SB i, bl (t 9 4) i 17, bl (t 9 4) (t 9 0) 24, Vec.avx2.sts 9 SLOTS SB i (t 9 4),
    Vec.avx2.lds 9 SLOTS (t 9 5) SA i, Vec.avx2.prm (t 9 2) i 3 3 3 3, bl (t 9 5) (t 9 2) 17, Vec.avx2.sts 9 SLOTS SA i (t 9 5),
    Vec.avx2.prm (y 9) i 2 2 2 2, bl (y 9) (t 9 3) 17, bcq 9 UB (t 9 2) 2 i 2, bl (y 9) (t 9 2) 24]

/-- The first factors `[R, ZZZ, Y, ZZZ']`, whose second ones are in place. -/
def l3b : List Instr := Vec.avx2.limbs 9 [(17, 1), (24, 8)] fun bl _ i =>
  [Vec.avx2.lds 9 SLOTS i SB i, bcq 9 UB (t 9 0) 0 i 1, bl i (t 9 0) 17, bcq 9 SLOTS (t 9 1) SA i 1, bl i (t 9 1) 24]

/-- After `[R (X P² - X₁), ZZZ P³, Y P³, ZZZ' P'³]`: chain 1's `ZZZ` and `Y` into slot `SB`, chain 0's `ZZZ` and `X` into slot `SA`; `[ZZ', ZZZ', Y', R']` by `[x', y', P'³, X' P'² - X'₁]` for the next entry `(x', y')` of chain 0 in slot `SE`. -/
def l4 : List Instr := Vec.avx2.limbsY 9 [(18, 2), (20, 4), (24, 8)] fun bl i =>
  [Vec.avx2.prm (t 9 0) i 0 0 0 0, Vec.avx2.psb (t 9 0) (t 9 0) i, Vec.avx2.lds 9 SLOTS (t 9 1) SB i, bl (t 9 1) i 18,
    bl (t 9 1) (t 9 0) 20, Vec.avx2.sts 9 SLOTS SB i (t 9 1), Vec.avx2.lds 9 UB (t 9 2) 2 i, bcq 9 UB (t 9 3) 1 i 3,
    Vec.avx2.prm (t 9 4) (t 9 2) 2 2 2 2, Vec.avx2.psb (t 9 3) (t 9 3) (t 9 4), Vec.avx2.prm (t 9 5) (t 9 2) 3 3 3 3,
    Vec.avx2.psb (t 9 3) (t 9 3) (t 9 5), Vec.avx2.psb (t 9 3) (t 9 3) (t 9 5), Vec.avx2.lds 9 SLOTS (t 9 0) SA i,
    Vec.avx2.prm (t 9 1) i 3 3 3 3, bl (t 9 0) (t 9 1) 18, bl (t 9 0) (t 9 3) 24, Vec.avx2.sts 9 SLOTS SA i (t 9 0),
    Vec.avx2.lds 9 SLOTS (t 9 1) ST i, bl (t 9 0) (t 9 1) 24, Vec.avx2.lds 9 SLOTS (y 9) SE i, Vec.avx2.psb (t 9 5) (t 9 5) (t 9 3),
    bl (y 9) (t 9 2) 20, bl (y 9) (t 9 5) 24, Vec.avx2.mov i (t 9 0)]

/-- Chain 1's first entry, from slot `SE` to slot `U0`. -/
def c1 : List Instr := Vec.avx2.limbs 9 [] fun _ _ i =>
  [Vec.avx2.lds 9 SLOTS (t 9 0) SE i, Vec.avx2.sts 9 UB 0 i (t 9 0)]

/-- Chain 0's first entry `(x₀, y₀, 0, 1)`, from slot `SE` to slot `U1`, and `[1, x₁, y₁, x₀]` for chain 1's `(x₁, y₁)` in slot `U0`. -/
def c2 : List Instr := Vec.avx2.limbs 9 [(22, 6)] fun bl _ i =>
  [Vec.avx2.lds 9 SLOTS (t 9 0) SE i, Vec.avx2.sts 9 UB 1 i (t 9 0), Vec.avx2.prm i (t 9 0) 3 3 3 0, Vec.avx2.lds 9 UB (t 9 1) 0 i,
    Vec.avx2.prm (t 9 1) (t 9 1) 0 0 1 0, bl i (t 9 1) 22]

/-- After `[ρ, X₁, Y₁, X₀]`: chain 1's accumulator `[ρ, ρ, Y₁, X₁]` into slot `SB`, and chain 0's `[ρ, ρ, _, X₀]` into slot `SA`. -/
def c3 : List Instr := Vec.avx2.limbs 9 [] fun _ _ i =>
  [Vec.avx2.prm (t 9 0) i 0 0 2 1, Vec.avx2.sts 9 SLOTS SB i (t 9 0), Vec.avx2.prm (t 9 1) i 0 0 0 3, Vec.avx2.sts 9 SLOTS SA i (t 9 1)]

/-- `[x, y, 0, y₀]` for chain 0's next entry `(x, y)` in slot `SE`. -/
def c4 : List Instr := Vec.avx2.limbs 9 [(19, 3), (24, 8)] fun bl pn i =>
  [Vec.avx2.lds 9 SLOTS (t 9 0) SE i, pn i (t 9 0) 19, bcq 9 UB (t 9 1) 1 i 1, bl i (t 9 1) 24]

/-- After the last products: chain 0's last `Y'` into slot `SA`. -/
def l0f : List Instr := Vec.avx2.limbs 9 [(20, 4)] fun bl _ i =>
  [Vec.avx2.lds 9 SLOTS (t 9 0) SA i, Vec.avx2.prm (t 9 1) i 3 3 3 3, Vec.avx2.psb (t 9 1) (t 9 1) i, bl (t 9 0) (t 9 1) 20,
    Vec.avx2.sts 9 SLOTS SA i (t 9 0)]

end

/-- `1` in lane `3` of slot `SE`. -/
def one1 : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ ((List.range 8).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax) ++
    ([.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax] : List Instr)

/-- The first entries of the chains (digits `44` and `0`), and chain 0's second's `U₂` and `S₂` (digit `1`). -/
def start : Prog isa :=
  .seq (.block ([.alu .add .rbx (.imm 43)] : List Instr)) <| .seq point <| .seq (.block c1) <|
  .seq (.block ([.alu .add .rbx (.imm 44)] : List Instr)) <| .seq point <| .seq (.block one1) <| .seq (.block c2) <|
  .seq (.block (sg1)) <| .seq (.seq (mul4) (.block c3)) <|
  .seq (.block ([.alu .sub .rbx (.imm 1)] : List Instr)) <| .seq point <| .seq (.block c4) <| .seq (.block (sg1)) (mul4)

/-- Step `j`, with `rbx` at `87 - j`: comb `j`'s entries added, and comb `j + 1`'s of chain 0 selected if `j < 43`. -/
def step : Prog isa :=
  .seq (.block l0a) <| .seq (.block ([.alu .sub .rbx (.imm 44)] : List Instr)) <| .seq point <|
  .seq (.block ([.alu .add .rbx (.imm 44)] : List Instr)) <|
  .seq (.seq (.block l0b) <| .seq (mul4) <| .seq (.block l1) <| .seq (mul4) <| .seq (.block l2) <| .seq (mul4) (.block l3a)) <|
  .seq (.block ([.alu .sub .rbx (.imm 1), .alu .cmp .rbx (.imm 43)] : List Instr)) <| .seq (.ite .e (.block []) point) <|
  .seq (.seq (.block l3b) <| .seq (mul4) <| .seq (.block l4) (mul4)) (.block [.alu .cmp .rbx (.imm 43)])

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
  .seq (.seq (.block (sum0 9 SLOTS)) <| .seq mul4 <| .seq (.block (sum1 9 SLOTS)) mul4) <| .seq (.block (sg1)) <|
  .seq (.block (sum2 9 SLOTS)) <| .seq mul4 <| .seq (.block (sum3 9 SLOTS)) <| .seq mul4 <| .seq (.block (sum4 9 SLOTS)) mul4

/-- `B`, and the constants. -/
def init : List Instr :=
  WinCfg.addConst 9 KS KD P521.HComb.c0 ++ setConst 24 KC knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `[k]G` into `R`, twice its coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <| .seq start <| .seq (.loop step .ne) <| .seq (.block (l0f ++ sg1)) <| .seq dblB <|
  .seq (sum mul4) (toW M)

end VG.Impl.Fe48.X86_64.P521.Avx2.HComb
