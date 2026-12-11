module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384CombAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TComb

/-!
# P-384 on x86-64 with AVX2: multiples of the generator by a signed comb

`[k]G` for a secret `k`, with elements of eight limbs of 48 bits, from Hamburg's signed comb's table (`VG_P384_HCOMB6`: 32
combs of 6 teeth 2 bits apart, 32 entries each, in Montgomery's form) for `B = k + (2^384 - 1 - n) / 2`, in the order of
the comb without vectors (`Impl/Weierstrass/X86_64/TCombHJ.lean`): round 1's combs from the last down, a doubling, then
round 0's. The table of `B`'s bits is that of `P384HComb.lean`, whose digit `j` is round 0's of comb `j` and digit
`32 + c` round 1's of comb `c`: step `m` of the loop takes digit `63 - m`.

The accumulator and its additions are those of `P384CombAvx2.lean` (`CombAvx2.lean`). The doubling is that of
AVX512_IFMA's sum (`Comb.lean`'s `dw0` to `dw4`), with the instructions of AVX2: it doubles the accumulator in slot `SB`,
with `σ = R mod p` as second factors. No addition is of a point to itself or its negative but the last, for `k = 717`
and `n - 717` only, which the code that calls the comb sets (as for the comb without vectors).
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

/-- Slot `f` to slot `g`. -/
def mvS (f g : Nat) : List Instr := (List.range n).flatMap fun i => [Vec.avx2.lds n base i f i, Vec.avx2.sts n base g i i]

end

/-- `σ` as the second factors, through `RI`. -/
def sgY : List Instr := setConst 8 P384.RI (limbWords sgV) ++ riY .avx2

/-- The doubling of slot `SB`, with the products of `mul4`. -/
def dblB (mul4 : Prog isa) : Prog isa :=
  .seq (.block (dw0 8 SLOTS)) <| .seq mul4 <| .seq (.block (dw1 8 SLOTS)) <| .seq mul4 <| .seq (.block (dw2 8 SLOTS)) <| .seq mul4 <|
  .seq (.block (dw3 8 SLOTS)) <| .seq mul4 (.block (dw4 8 SLOTS))

/-- The accumulator in slot `SA` doubled, through slot `SB`. -/
def dbl (mul4 : Prog isa) : Prog isa :=
  .seq (.block (mvS 8 SLOTS SA SB ++ sgY)) <| .seq (dblB mul4) (.block (mvS 8 SLOTS SB SA))

/-! ## The loop -/

/-- The steps until digit `d`. -/
def step (d : Nat) : Prog isa := CombAvx2.step 8 SLOTS 224 (BitVec.ofNat 32 d) point (mul4 .avx2)

/-- `B` and the table of its bits, and the constants. -/
def init : Prog isa :=
  .seq (.block (WinCfg.addConst 6 KS KD c0)) <| .seq (bits KD TB 56) <|
  .block (copy 1 (TB + 760) (TB + 377) ++ copy 47 (TB + 384) (TB + 1) ++ setConst 8 P384.RI (limbWords rInv) ++
    setConst 28 KC (knum .avx2) ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr))

/-- The mask that keeps the accumulator, for an addition that only makes `R` and `P` for the next point. -/
def ones : List Instr := [.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)]

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero, but `717` and
`n - 717`. -/
def comb (M : Mod) : Prog isa :=
  .seq init <| .seq point <| .seq Avx2.Comb.set <| .seq (.loop (step 32) .ne) <| .seq (dbl (mul4 .avx2)) <|
  .seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ ones)) <| .seq (.loop (step 64) .ne) <| .seq (.block (CombAvx2.out 8 SLOTS)) <|
  .seq (mul4 .avx2) (Avx2.Comb.toR M)

end VG.Impl.Fe48.X86_64.P384.Avx2.HComb
