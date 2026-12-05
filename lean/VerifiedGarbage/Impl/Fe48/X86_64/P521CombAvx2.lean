module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521JointAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.CombAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb

/-!
# P-521 on x86-64 with AVX2: multiples of the generator

`[k]G` for a secret `k`, with elements of nine limbs of 58 bits (`P521Avx2.lean`), from the comb's table
(`VG_P521_COMB`), by its 75 Booth digits of the odd one of `k` and `n - k`, one at a time: no addition is then of a point
to itself or to its negative.

The accumulator is `(X, Y)` with `ZZ = Z²` and `ZZZ = Z³`, in slot `SA` as `[ZZ, ZZZ, Y, X]`. An addition of `(x, y)` is
12 products, in three vectors, as with AVX512_IFMA (`Comb.lean`): its first two, `ZZ x` and `ZZZ y`, are done with the
addition before, which leaves `[_, _, R, P]` for `P = ZZ x - X` and `R = ZZZ y - Y` in slot `SB`. The second factors of
products are in the product's slots (`Vec.avx2`), and the mask that keeps the accumulator for a digit of zero is applied
as `a + ((b - a) & mask)`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Avx2.Comb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-! ## The working space

The constants (`knum`) and the mask that keeps the accumulator at `KC + 160`; the entry selected; the odd scalar after a
word of zeros, so that Booth's digit `j` is the byte at bit `7 j + 63`. -/

def KC : Nat := 2560
def EN : Nat := 2880
def KD : Nat := 3024

/-! ## The addition (`CombAvx2.lean`) -/

def madd1 : List Instr := CombAvx2.madd1 9 SLOTS
def madd2 : List Instr := CombAvx2.madd2 9 SLOTS
def madd3 : List Instr := CombAvx2.madd3 9 SLOTS
def madd4 : List Instr := CombAvx2.madd4 9 SLOTS 160
def madd : Prog isa := CombAvx2.madd 9 SLOTS 160 mul4
def out : List Instr := CombAvx2.out 9 SLOTS

/-! ## The entries -/

def index : List Instr := CombAvx2.index

/-- The point of digit `rbx` into slot `SE`, as `(x, y, 0, 0)`: its entry selected to `EN` (zeros for a digit of zero), and
its limbs. -/
def pointCode : List Instr :=
  Fe48.X86_64.Comb.booth KD ++ index ++ P521.Comb.table ++ selPassY EN 64 144 5 (qY 9) ++
    ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ gEnt ++ saveE

def point : Prog isa := .call "vg_p521_comb_point_avx2" (.block pointCode)

/-! ## The loop -/

/-- The accumulator `(x, y)`, with `ZZ = ZZZ = 1`, from slot `SE`, and the mask that keeps it, for an addition that only
makes `R` and `P` for the next point. -/
def set : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ ((List.range 8).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax) ++
    ([.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax] : List Instr) ++
    ((List.range 9).flatMap fun i => [Vec.avx2.lds 9 SLOTS i SE i, Vec.avx2.prm i i 3 3 1 0, Vec.avx2.sts 9 SLOTS SA i i,
      Vec.avx2.sts 9 SLOTS SB i i]) ++
    ([.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)] : List Instr)

def putKeep : List Instr := CombAvx2.putKeep 160

/-- The point of digit `rbx` added, and the next one selected, if there is one. -/
def step : Prog isa := CombAvx2.step 9 SLOTS 160 75 point mul4

/-- The odd scalar, the constants and the first digit. -/
def init : List Instr :=
  ([.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax] : List Instr) ++ copy 9 (KD + 8) KS ++ oddScalar 9 Spec.P521.curve.n (KD + 8) S1 ++
    setConst 24 KC knum ++ ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <|
  .seq point <| .seq (.block set) <| .seq (.loop step .ne) <| .seq (.block out) <| .seq mul4 <| .seq (toW M) <|
  .block (Mont.X86_64.sub M S1 280 RY ++ Fe48.X86_64.Comb.parity KS ++ sel 9 RY RY S1)

end VG.Impl.Fe48.X86_64.P521.Avx2.Comb
