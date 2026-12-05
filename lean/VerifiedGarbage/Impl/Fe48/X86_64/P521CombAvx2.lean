module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521JointAvx2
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

/-! ## The addition -/

/-- A limb of the second factor, and the registers a block has for a while. -/
def y : Nat := 9
def t (k : Nat) : Nat := 10 + k

/-- `a`, with the bits of the mask `m` of `x - a` added: `x` where the mask is all ones, else `a`. -/
def keepIn (a x : Nat) : List Instr :=
  [Vec.avx2.psb (t 2) x a, .vop (.vbin .vpand .l256 (yr (t 2)) (yr (t 2)) (yr 13)), Vec.avx2.pad a a (t 2)]

/-- `[ZZ, ZZZ, R, P]` by `[x', y', R, P]`, for the next entry `(x', y')` in slot `SE`. -/
def madd1 : List Instr := Vec.avx2.limbsY 9 [(29, 12)] fun bl i =>
  [Vec.avx2.lds 9 SLOTS i SA i, Vec.avx2.lds 9 SLOTS (t 0) SB i, Vec.avx2.lds 9 SLOTS y SE i, bl i (t 0) 29, bl y (t 0) 29]

/-- After `[ZZ x', ZZZ y', R², P²]`: `[ZZ x', ZZ, X, P]` by `P²`. -/
def madd2 : List Instr := Vec.avx2.limbsY 9 [(31, 1), (30, 8)] fun bl i =>
  [Vec.avx2.sts 9 SLOTS SE i i, Vec.avx2.prm y i 3 3 3 3, Vec.avx2.lds 9 SLOTS (t 0) SA i, Vec.avx2.prm (t 0) (t 0) 0 0 3 0,
    Vec.avx2.lds 9 SLOTS (t 1) SB i, bl (t 0) (t 1) 30, bl (t 0) i 31, Vec.avx2.mov i (t 0)]

/-- After `[ZZ' x', ZZ', X P², P³]`: `[ZZZ, ZZZ y', R, Y]` by `[P³, P³, X P² - X', P³]`. -/
def madd3 : List Instr := Vec.avx2.limbsY 9 [(29, 2), (30, 4)] fun bl i =>
  [Vec.avx2.prm y i 3 3 3 3, Vec.avx2.pad (t 0) i i, Vec.avx2.pad (t 0) (t 0) y, Vec.avx2.lds 9 SLOTS (t 1) SE i,
    Vec.avx2.psb (t 0) (t 1) (t 0), Vec.avx2.psb (t 2) i (t 0), bl y (t 2) 30, bl i (t 0) 30, Vec.avx2.sts 9 SLOTS ST i i,
    Vec.avx2.lds 9 SLOTS (t 0) SA i, Vec.avx2.prm (t 0) (t 0) 1 1 1 2, bl (t 0) (t 1) 29, Vec.avx2.lds 9 SLOTS (t 2) SB i,
    bl (t 0) (t 2) 30, Vec.avx2.mov i (t 0)]

/-- After `[ZZZ', ZZZ' y', R (X P² - X'), Y P³]`: the sum, or the accumulator before by the mask at `KC + 160`, and its
`[_, _, R', P']` for `(x', y')`. -/
def madd4 : List Instr := .vmovdquLoad .l256 (yr 13) (at_ .r10 160) :: Vec.avx2.limbs 9 [(27, 2), (28, 4), (29, 1)] fun bl _ i =>
  [Vec.avx2.lds 9 SLOTS (t 0) ST i, Vec.avx2.mov (t 1) (t 0), bl (t 1) i 29, Vec.avx2.prm (t 1) (t 1) 1 0 2 2,
    Vec.avx2.prm (t 2) i 3 3 3 3, Vec.avx2.psb (t 2) i (t 2), bl (t 1) (t 2) 28, Vec.avx2.lds 9 SLOTS (t 2) SA i] ++
  keepIn (t 1) (t 2) ++ [Vec.avx2.sts 9 SLOTS SA i (t 1), bl (t 0) i 27, Vec.avx2.lds 9 SLOTS (t 2) SE i] ++ keepIn (t 0) (t 2) ++
  [Vec.avx2.prm (t 0) (t 0) 1 1 1 0, Vec.avx2.psb (t 0) (t 0) (t 1), Vec.avx2.sts 9 SLOTS SB i (t 0)]

def madd : Prog isa :=
  .seq (.block madd1) <| .seq mul4 <| .seq (.block madd2) <| .seq mul4 <| .seq (.block madd3) <| .seq mul4 (.block madd4)

/-- `[X, Y, ZZ, _]` by `[ZZZ, ZZ, ZZZ, _]`: projective coordinates. -/
def out : List Instr := Vec.avx2.limbsY 9 [] fun _ i =>
  [Vec.avx2.lds 9 SLOTS i SA i, Vec.avx2.prm y i 1 0 1 1, Vec.avx2.prm i i 3 2 0 0]

/-! ## The entries -/

/-- The magnitude in `r8`, and `r12` all ones if it is zero. -/
def index : List Instr := [.mov .r8 (.reg .rax), .alu .cmp .r8 (.imm 1), .alu .sbb .r12 (.reg .r12)]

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

/-- The mask for the next addition from `r12`. -/
def putKeep : List Instr := (List.range 4).map fun i => .store (at_ .r10 (160 + 8 * i)) .r12

/-- The point of digit `rbx` added, and the next one selected, if there is one. -/
def step : Prog isa :=
  .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 75)] : List Instr))) <|
  .seq (.ite .e (.block []) point) <| .seq madd (.block [.alu .cmp .rbx (.imm 75)])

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
