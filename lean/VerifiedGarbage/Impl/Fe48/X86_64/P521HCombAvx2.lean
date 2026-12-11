module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521CombAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HCombAvx2

/-!
# P-521 on x86-64 with AVX2: multiples of the generator by a signed comb

`[k]G` for a secret `k`, with elements of nine limbs of 58 bits (`P521Avx2.lean`), from Hamburg's signed comb's table
(`VG_P521_HCOMB6`: 44 combs of 6 teeth 2 bits apart, 32 entries each) for `B = k + (2^528 - 1 - n) / 2`, in the order of
the comb without vectors (`Impl/Weierstrass/X86_64/TCombHJ.lean`): round 1's combs from the last down, a doubling, then
round 0's. Digit `j` is that of `P521HComb.lean` (comb `j mod 44` of round `j / 44`, read from the words of `B` at `KD`):
step `m` of the loop takes digit `87 - m`.

The accumulator and its additions are those of `P521CombAvx2.lean` (`CombAvx2.lean`). The doubling is that of
`P384HCombAvx2.lean`, for nine limbs: P-521's products carry no factor, so its second factors `σ` are one. No addition
of the comb is of a point to itself or its negative, nor of `O`, for any `k < n` (`Proof/P521/HComb6Safe.lean`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Avx2.HComb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P521.Avx2.Comb (KC EN KD)
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb (dw0 dw1 dw2 dw3 dw4 mvS)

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

/-- The accumulator in slot `SA` doubled, through slot `SB`. -/
def dbl : Prog isa :=
  .seq (.block (mvS 9 SLOTS SA SB ++ sg1)) <| .seq dblB (.block (mvS 9 SLOTS SB SA))

/-! ## The loop -/

/-- The steps until digit `d`. -/
def step (d : Nat) : Prog isa := CombAvx2.step 9 SLOTS 160 (BitVec.ofNat 32 d) point mul4

/-- `B`, and the constants. -/
def init : List Instr :=
  WinCfg.addConst 9 KS KD P521.HComb.c0 ++ setConst 24 KC knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- The mask that keeps the accumulator, for an addition that only makes `R` and `P` for the next point. -/
def ones : List Instr := [.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)]

/-- `[k]G` into `R`, twice its coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <| .seq point <| .seq (.block Avx2.Comb.set) <| .seq (.loop (step 44) .ne) <| .seq dbl <|
  .seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ ones)) <| .seq (.loop (step 88) .ne) <| .seq (.block Avx2.Comb.out) <|
  .seq mul4 (toW M)

end VG.Impl.Fe48.X86_64.P521.Avx2.HComb
