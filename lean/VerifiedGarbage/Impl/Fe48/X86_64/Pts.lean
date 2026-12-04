module

public import VerifiedGarbage.Impl.P256.X86_64.Ifma.Vec

/-!
# Points in vectors of four field elements, on x86-64 with AVX512_IFMA

What P-384 (`P384.lean`) and P-521 (`P521.lean`) share, whose elements have
`n` limbs: everything between the products. A vector of four elements is `n`
`ymm` registers, or a slot of the working space, each with a limb of each, and
the blocks here are additions, subtractions and choices of lanes, a limb at a
time.

The accumulator `(X, Y, Z)` in Jacobian coordinates is in two slots (`SA` and
`SB`) as `[·, ·, -X, Z²]` and `[6 (X² - Z⁴), 2 Y, X², 2 Y + Z]`. A doubling is
three squares of four elements, which gives `(4 X', 8 Y', 2 Z')` of the double
`(X', Y', Z')`, and the addition of a point in affine coordinates four
products.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

/-- The operations of a block, and the values it leaves. -/
def blk (f : B (List Nat)) : List Op × List Nat := let r := f.run ⟨0, []⟩; (r.2.ops.reverse, r.1)

/-- Where a program has its vectors: slots `SA`, `SB`, `ST` (for what it needs for a while) and `SE` (an entry), from
`base` of the working space. -/
def SA : Nat := 1
def SB : Nat := 2
def ST : Nat := 3
def SE : Nat := 0

/-- The quadwords in which the masks of lanes are. -/
def maskWords : List Nat := [1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0].map fun b => if b = 1 then 2 ^ 64 - 1 else 0

/-- Where in them the mask of the lanes `m` is. -/
def maskAt (m : Nat) : Nat := match m with
  | 1 => 1 | 2 => 7 | 4 => 10 | 8 => 2 | 3 => 0 | 12 => 3 | 6 => 4 | _ => 5

abbrev v (r : Nat) : VReg := vreg r
def pad (d a b : Nat) : Instr := .eop (.bin .vpaddq (v d) (v a) (v b))
def psb (d a b : Nat) : Instr := .eop (.bin .vpsubq (v d) (v a) (v b))
def pan (d a b : Nat) : Instr := .eop (.bin .vpandq (v d) (v a) (v b))
def pxr (d : Nat) : Instr := .eop (.bin .vpxorq (v d) (v d) (v d))
def psl (d a n : Nat) : Instr := .eop (.shift .vpsllq (v d) (v a) (BitVec.ofNat 8 n))
def prm (d a i0 i1 i2 i3 : Nat) : Instr := .eop (.vpermq (v d) (v a) (BitVec.ofNat 8 (i0 + 4 * i1 + 16 * i2 + 64 * i3)))
/-- `d`, with the lanes of the mask in `m` from `a`. -/
def bl (d a m : Nat) : Instr := .eop (.vpternlogq (v d) (v a) (v m) 0xD8)
def mov (d a : Nat) : Instr := .eop (.vmovdqa64 (v d) (v a))
/-- The mask of the lanes `m` into `ymm r`. -/
def mk (r m : Nat) : Instr := .evLoad (v r) (at_ .r10 (128 + 8 * maskAt m))

/-- A block: what `f` is for each of the `n` limbs, after `pre`. -/
def limbs (n : Nat) (pre : List Instr) (f : Nat → List Instr) : List Instr := pre ++ (List.range n).flatMap f

section
variable (n base : Nat)

def sl (f i : Nat) : MemOp := at_ .rdi (base + (32 * n * f + 32 * i))
def lds (d f i : Nat) : Instr := .evLoad (v d) (sl n base f i)
def sts (f i r : Nat) : Instr := .evStore (sl n base f i) (v r)

/-- `[6 (X² - Z⁴), 2 Y, 2 Y, 2 Y + Z]` into the registers, for a doubling. -/
def load : List Instr := limbs n [] fun i => [lds n base i SB i, prm i i 0 1 1 3]

/-- After a doubling's first squares. -/
def dbl1 : List Instr := limbs n [mk 30 8, mk 31 12] fun i => let t := (n + ·)
  [prm (t 0) i 1 1 1 1, lds n base (t 1) SA i, sts n base ST i i, pan (t 0) (t 0) 30, pan (t 1) (t 1) 31, psb i i (t 0),
    psb i i (t 1), sts n base SA i i]

/-- After its second. -/
def dbl2 : List Instr := limbs n [mk 29 1, mk 30 8, mk 31 3] fun i => let t := (n + ·)
  [lds n base (t 6) SB i, prm (t 2) i 1 1 1 1, lds n base (t 3) ST i, psb (t 0) i (t 6), prm (t 3) (t 3) 0 0 0 0,
    prm (t 0) (t 0) 2 2 2 2, lds n base (t 4) SA i, psl (t 5) (t 2) 3, psb (t 0) (t 0) (t 2), pan (t 4) (t 4) 30,
    pad (t 5) (t 5) (t 3), pad (t 1) (t 0) (t 0), psb (t 5) (t 5) (t 4), pad (t 0) (t 1) (t 1), sts n base ST i (t 5),
    pan (t 1) (t 1) 31, psb (t 0) (t 0) (t 3), pan (t 6) (t 6) 29, pad (t 0) (t 0) (t 1), pad (t 0) (t 0) (t 6),
    bl (t 0) i 30, mov i (t 0), sts n base SA i (t 0)]

/-- After its third. -/
def dbl3 : List Instr := limbs n [mk 29 1, mk 30 11] fun i => let t := (n + ·)
  [prm (t 0) i 2 0 0 0, prm (t 1) i 3 1 1 1, lds n base (t 2) ST i, psb (t 0) (t 0) (t 1), psb (t 3) (t 0) (t 2),
    pad (t 2) (t 0) (t 0), pad (t 0) (t 2) (t 2), pad (t 2) (t 2) (t 0), bl (t 3) (t 2) 29, bl i (t 3) 30, sts n base SB i i,
    mov i (t 3)]

/-- The factors of an addition's first products. -/
def add1 : List Instr := limbs n [mk 29 1] fun i => let t := (2 * n + ·)
  [lds n base (t 0) SB i, prm (t 1) (t 0) 1 3 1 3, lds n base (t 2) SA i, psb i (t 1) (t 0), prm (t 2) (t 2) 3 3 3 3,
    lds n base (n + i) SE i, bl i (t 2) 29, sts n base ST i i]

/-- Those of its second. -/
def add2 : List Instr := limbs n [mk 29 1, mk 30 4] fun i => let t := (2 * n + ·)
  [lds n base (t 0) SA i, prm (t 0) (t 0) 2 2 2 2, prm (t 1) i 0 0 0 0, pad (t 0) (t 0) (t 1), lds n base (t 2) ST i,
    sts n base ST i (t 0), pad (t 1) (t 0) (t 0), prm (t 3) i 1 1 1 1, prm (t 4) (t 2) 1 1 1 1, mov (n + i) (t 1),
    bl (n + i) (t 2) 29, mov i (t 1), bl i (t 3) 29, bl i (t 4) 30]

/-- Those of its third. -/
def add3 : List Instr := limbs n [mk 29 1, mk 30 4, mk 31 8] fun i => let t := (2 * n + ·)
  [pad (t 0) i i, lds n base (t 1) SB i, prm (t 1) (t 1) 1 1 1 1, psb (t 0) (t 0) (t 1), prm (t 2) i 2 2 2 2,
    prm (n + i) i 1 1 1 1, bl (t 2) (t 0) 29, lds n base (t 4) SA i, pxr (t 5), lds n base i ST i, psb (t 4) (t 5) (t 4),
    sts n base ST i (t 2), bl i (t 0) 29, bl i (t 4) 30, bl i (t 2) 31, bl (n + i) (t 0) 29, bl (n + i) (t 2) 31]

/-- Those of its fourth. -/
def add4 : List Instr := limbs n [mk 28 2, mk 29 1, mk 30 4, mk 31 8] fun i => let t := (2 * n + ·)
  [prm (t 0) i 1 1 1 1, psb (t 1) i (t 0), prm (t 2) i 2 2 2 2, pad (t 3) (t 2) (t 2), psb (t 1) (t 1) (t 3),
    prm (t 1) (t 1) 0 0 0 0, prm (t 4) i 3 3 3 3, pxr (t 3), psb (t 3) (t 3) (t 1), bl (t 3) (t 4) 31, sts n base SA i (t 3),
    psb (t 3) (t 2) (t 1), psb i (t 1) (t 4), pad (n + i) (t 1) (t 4), bl (n + i) (t 0) 28, bl (n + i) (t 3) 29,
    bl (n + i) (t 1) 31, lds n base (t 2) SB i, lds n base (t 4) ST i, bl i (t 4) 29, bl i (t 2) 28, bl i (t 1) 31]

/-- After its fourth. -/
def add5 : List Instr := limbs n [mk 29 1, mk 30 4, mk 31 8] fun i => let t := (2 * n + ·)
  [prm (t 0) i 3 3 3 3, prm (t 1) i 1 1 1 1, psb (t 1) i (t 1), prm (t 1) (t 1) 0 0 0 0, pad (t 1) (t 1) (t 1),
    lds n base (t 2) ST i, pan (t 2) (t 2) 31, pad (t 1) (t 1) (t 2), prm (t 3) i 2 2 2 2, pad (t 4) (t 3) (t 3),
    pad (t 3) (t 3) (t 4), pad (t 3) (t 3) (t 3), bl (t 1) (t 3) 29, mov i (t 1), bl (t 1) (t 0) 30, sts n base SB i (t 1)]

/-! The table of odd multiples of `P = (x, y)`, from `(x, y, 0, 1)` in slot `SE`: `2 P` and `P` with one `Z`, then
`2 P` added to the multiple before by co-Z additions. Between them the points are `(X₁, Y₁, Z)`, which is `2 P`, and
`(X₁ - u, Y₁ - v, Z)`, with the factors of the next addition's first products `[v², X₁ u², u u², Z u]` in registers,
`[v, X₁, u, Z]` in slot `SA` and `Y₁` in slot `SB`. -/

/-- After the square of `(x, y, 0, 1)`: the factors of `[x y², y⁴, M²]`, for `M = 3 (x² - 1)`. -/
def tdbl1 : List Instr := limbs n [mk 29 1, mk 30 4] fun i => let t := (2 * n + ·)
  [lds n base (t 0) SE i, prm (t 1) i 0 0 0 0, prm (t 2) (t 0) 3 3 3 3, psb (t 1) (t 1) (t 2), pad (t 2) (t 1) (t 1),
    pad (t 1) (t 1) (t 2), prm (t 3) i 1 1 1 1, mov (n + i) (t 3), bl (n + i) (t 1) 30, bl (t 3) (t 0) 29, bl (t 3) (t 1) 30,
    mov i (t 3), sts n base ST i (t 1)]

/-- Those of `[M u, u²]`: `2 P` has `X₁ = M² - 8 x y²`, and `P` has `4 x y²`. -/
def tdbl2 : List Instr := limbs n [mk 29 1, mk 30 2, mk 31 4] fun i => let t := (2 * n + ·)
  [prm (t 0) i 0 0 0 0, psl (t 1) (t 0) 2, prm (t 2) i 2 2 2 2, psb (t 2) (t 2) (t 1), psb (t 2) (t 2) (t 1),
    psb (t 3) (t 2) (t 1), prm (t 4) i 1 1 1 1, mov (n + i) (t 3), lds n base (t 5) ST i, bl (t 3) (t 5) 29, mov i (t 3),
    psl (t 4) (t 4) 3, bl (t 4) (t 2) 30, bl (t 4) (n + i) 31, sts n base SA i (t 4)]

/-- The first addition's factors. -/
def tdbl3 : List Instr := limbs n [mk 28 8, mk 29 1, mk 30 2, mk 31 6] fun i => let t := (2 * n + ·)
  [lds n base (t 0) SA i, prm (t 1) i 0 0 0 0, prm (t 2) (t 0) 0 0 0 0, pad (t 3) (t 1) (t 2), pxr (n + i),
    psb (t 3) (n + i) (t 3), psb (n + i) (t 3) (t 2), sts n base SB i (t 3), lds n base (t 4) SE i, prm (t 4) (t 4) 1 1 1 1,
    pad (t 4) (t 4) (t 4), prm (t 1) i 1 1 1 1, prm (t 2) (t 0) 2 2 2 2, bl (t 0) (n + i) 29, bl (t 0) (t 4) 28,
    sts n base SA i (t 0), mov i (t 0), bl (n + i) (t 1) 31, bl (n + i) (t 2) 28]

/-- After an addition's first products: the factors of `[Y₁ u³, v u', u'²]`. The sum's `X` and `u` are in slot `ST`. -/
def tadd1 : List Instr := limbs n [mk 29 1, mk 30 4] fun i => let t := (2 * n + ·)
  [prm (t 0) i 1 1 1 1, prm (t 1) i 2 2 2 2, prm (t 2) i 0 0 0 0, psb (t 2) (t 2) (t 0), psb (t 2) (t 2) (t 0),
    pad (t 2) (t 2) (t 1), psb (n + i) (t 0) (t 2), bl i (n + i) 30, lds n base (t 3) SA i, sts n base SA i i,
    prm i (t 3) 0 0 0 0, lds n base (t 4) SB i, bl i (t 4) 29, bl i (n + i) 30, bl (n + i) (t 1) 29, bl (t 3) (t 2) 29,
    sts n base ST i (t 3)]

/-- After its second: the next addition's factors, and the sum as `[X, Y, u, _]` in slot `ST`. -/
def tadd2 : List Instr := limbs n [mk 28 8, mk 29 1, mk 30 2] fun i => let t := (2 * n + ·)
  [prm (t 0) i 0 0 0 0, prm (t 1) i 1 1 1 1, prm (n + i) i 2 2 2 2, psb (t 1) (t 1) (t 0), psb (t 2) (t 0) (t 1),
    lds n base (t 3) ST i, bl (t 3) (t 1) 30, sts n base ST i (t 3), lds n base i SA i, bl i (t 2) 29, sts n base SA i i,
    prm (t 3) i 2 2 2 2, bl (n + i) (t 2) 29, bl (n + i) (t 3) 28, sts n base SB i (t 0)]

/-- The last sum's `Z`. -/
def tz : List Instr := limbs n [] fun i => [lds n base i SA i, prm i i 3 3 3 3]

/-- The factors of `[w², Y w, u w]`, for a point `[X, Y, u, _]` in slot `ST` and the inverse `w` of its `Z` in lane 0 of `SE`. -/
def tback1 : List Instr := limbs n [mk 29 1] fun i =>
  [lds n base i SE i, prm i i 0 0 0 0, lds n base (n + i) ST i, bl (n + i) i 29]

/-- Those of `[X w², Y w³]`. The inverse of the `Z` before is left in slot `SE`. -/
def tback2 : List Instr := limbs n [mk 29 1] fun i => let t := (2 * n + ·)
  [prm (t 0) i 2 2 2 2, sts n base SE i (t 0), lds n base (t 1) ST i, prm (n + i) i 0 0 0 0, bl i (t 1) 29]

/-- After the square of the first entry `(x, y, 0, 1)`: the accumulator. -/
def set1 : List Instr := limbs n [mk 28 2, mk 30 4, mk 31 8] fun i => let t := (2 * n + ·)
  [lds n base (t 0) SE i, prm (t 1) (t 0) 0 0 0 0, pxr (t 2), psb (t 1) (t 2) (t 1), prm (t 3) (t 0) 3 3 3 3,
    bl (t 1) (t 3) 31, sts n base SA i (t 1), prm (t 4) i 0 0 0 0, psb (t 2) (t 4) (t 3), pad (t 1) (t 2) (t 2),
    pad (t 2) (t 2) (t 1), pad (t 2) (t 2) (t 2), prm (t 1) (t 0) 1 1 1 1, pad (t 1) (t 1) (t 1), pad (t 0) (t 1) (t 3),
    bl (t 2) (t 1) 28, bl (t 2) (t 4) 30, bl (t 2) (t 0) 31, sts n base SB i (t 2)]

/-- `(2 X, 4 Y, Z, Z)`. -/
def out1 : List Instr := limbs n [mk 29 1, mk 30 2] fun i => let t := (2 * n + ·)
  [lds n base (t 0) SA i, prm (t 0) (t 0) 2 2 2 2, pxr (t 1), psb (t 1) (t 1) (t 0), pad (t 1) (t 1) (t 1),
    lds n base (t 2) SB i, prm (t 3) (t 2) 3 3 3 3, prm (t 4) (t 2) 1 1 1 1, psb i (t 3) (t 4), pad (t 4) (t 4) (t 4),
    bl i (t 1) 29, bl i (t 4) 30]

end

/-- The magnitude of the digit in `r8`, of `w` bits, and `r9` all ones if it is below zero, else zero. -/
def signMag (w : Nat) : List Instr :=
  [.mov .rax (.reg .r8), .shift .shr .rax (w - 1), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rax),
    .alu .xor .r8 (.reg .r9), .alu .sub .r8 (.reg .r9), .alu .and .r8 (.imm (BitVec.ofNat 32 (2 ^ w - 1)))]

end VG.Impl.Fe48.X86_64
