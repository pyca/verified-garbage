module

public import VerifiedGarbage.Impl.P256.X86_64.Ifma.Vec

/-!
# P-384 on x86-64 with AVX512_IFMA: points in vectors of four field elements

A vector of four field elements is eight `ymm` registers or slots, each with
a limb of each: `x = Σ 2^(48 i) x_i`, with signed limbs of up to 62 bits. A
product first carries its operands (`car`: the limbs are then below `2^48 +
2^16`), adds the low and the high 52 bits of the limbs' products in columns,
and takes off a multiple of `p = 2^384 - 2^128 - 2^96 + 2^32 - 1` by shifts
and additions (`red`), which leaves limbs below `2^57`. Between the products
are only additions, subtractions and choices of lanes, a limb at a time.

The accumulator `(X, Y, Z)` in Jacobian coordinates is in two slots (`SA` and
`SB`) of the working space as `[·, ·, -X, Z²]` and `[6 (X² - Z⁴), 2 Y, X²,
2 Y + Z]`. A doubling is three squares of four elements (`dbl`), which gives
`(4 X', 8 Y', 2 Z')` of the double `(X', Y', Z')`, and the addition of a point
in affine coordinates four products (`add`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

section
variable {m : Type → Type} [Monad m] {α : Type}

/-- What is added to limb `i` before a carry: zero modulo `p` in all, and more than any limb is below zero. -/
def bias (i : Nat) : Nat :=
  if i = 0 then 2 ^ 62 - 2 ^ 14 + 2 ^ 46 else if i = 2 then 2 ^ 62 - 2 ^ 15 - 2 ^ 46 else 2 ^ 62 - 2 ^ 14

def M48 : K4 := K4.all (2 ^ 48 - 1)

/-- The limbs' carries, each into the next limb, the last's into limbs 0 and 2 (`2^384 = 2^128 + 2^96 - 2^32 + 1`). -/
def car (o : Ops m α) (x : List α) : m (List α) := do
  let some d := x.head? | pure []
  let x ← x.zipIdx.mapM fun (v, i) => o.addc v (K4.all (bias i))
  let g := fun (l : List α) i => l.getD i d
  let q ← o.srl (g x 7) 48
  let q32 ← o.sll q 32
  let x7 ← o.andc (g x 7) M48
  let x0 ← o.add (← o.sub (g x 0) q32) q
  let x2 ← o.add (← o.add (g x 2) q32) q
  let y := [x0, g x 1, x2, g x 3, g x 4, g x 5, g x 6]
  let lo ← y.mapM fun v => o.andc v M48
  let hi ← y.mapM fun v => o.srl v 48
  let r ← (List.range 7).mapM fun i => o.add (if i = 6 then x7 else g lo (i + 1)) (g hi i)
  pure (g lo 0 :: r)

/-- Column `k`: the low halves, and the high halves of the column before, which are 16 times as much. -/
def column (o : Ops m α) (L H : List (Option α)) (k : Nat) : m (List (Option α)) := do
  match (if k = 0 then none else H.getD (k - 1) none), L.getD k none with
  | some h, some l => pure (L.set k (some (← o.add l (← o.sll h 4))))
  | some h, none => pure (L.set k (some (← o.sll h 4)))
  | _, _ => pure L

/-- The columns of a square. -/
def sqrCols (o : Ops m α) (a : List α) : m (List α) := do
  let some d := a.head? | pure []
  let n := a.length
  let mut L : List (Option α) := List.replicate (2 * n) none
  let mut H : List (Option α) := List.replicate (2 * n) none
  for i in List.range n do
    let ai := a.getD i d
    L := L.set (2 * i) (some (← o.madd false (L.getD (2 * i) none) ai ai))
    H := H.set (2 * i) (some (← o.madd true (H.getD (2 * i) none) ai ai))
    if i + 1 < n then
      let a2 ← o.add ai ai
      for j in List.range n do
        if i < j then
          L := L.set (i + j) (some (← o.madd false (L.getD (i + j) none) a2 (a.getD j d)))
          H := H.set (i + j) (some (← o.madd true (H.getD (i + j) none) a2 (a.getD j d)))
    for k in [2 * i, 2 * i + 1] do L ← column o L H k
  pure (L.map fun x => x.getD d)

/-- The columns of a product. -/
def mulCols (o : Ops m α) (a b : List α) : m (List α) := do
  let some d := a.head? | pure []
  let n := a.length
  let mut L : List (Option α) := List.replicate (2 * n) none
  let mut H : List (Option α) := List.replicate (2 * n) none
  for i in List.range n do
    for j in List.range n do
      L := L.set (i + j) (some (← o.madd false (L.getD (i + j) none) (a.getD i d) (b.getD j d)))
      H := H.set (i + j) (some (← o.madd true (H.getD (i + j) none) (a.getD i d) (b.getD j d)))
    for k in (if i + 1 = n then (List.range (n + 1)).map (i + ·) else [i]) do L ← column o L H k
  pure (L.map fun x => x.getD d)

/-- The columns `c`, modulo `p`: the eight above `2^384` times `2^128 + 2^96 - 2^32 + 1`, and what that leaves above
`2^384` again. -/
def red (o : Ops m α) (c : List α) : m (List α) := do
  let some d := c.head? | pure []
  let g := fun (l : List α) i => l.getD i d
  let h := c.drop 8
  let mut t := []
  for i in List.range 9 do
    let ti ← if i < 8 then do
        let x ← o.andc (← o.sll (g h i) 32) M48
        if i = 0 then pure x else o.add x (← o.srl (g h (i - 1)) 16)
      else o.srl (g h 7) 16
    t := t ++ [ti]
  let u ← (List.range 8).mapM fun i => do o.add (g h i) (g t i)
  let g0 ← o.sub (g u 6) (g t 8)
  let g1 := g u 7
  let g2 := g t 8
  let mut r := []
  for i in List.range 8 do
    let x ← o.add (g c i) (← o.sub (g h i) (g t i))
    let x ← if i ≥ 2 then o.add x (g u (i - 2)) else pure x
    r := r ++ [x]
  let a0 ← o.andc (← o.sll g0 32) M48
  let a1 ← o.add (← o.andc (← o.sll g1 32) M48) (← o.sra g0 16)
  let a2 ← o.add (← o.andc (← o.sll g2 32) M48) (← o.srl g1 16)
  let a3 ← o.srl g2 16
  let x0 ← o.add (g r 0) (← o.sub g0 a0)
  let x1 ← o.add (g r 1) (← o.sub g1 a1)
  let x2 ← o.add (← o.add (g r 2) (← o.sub g2 a2)) (← o.add g0 a0)
  let x3 ← o.add (← o.sub (g r 3) a3) (← o.add g1 a1)
  let x4 ← o.add (g r 4) (← o.add g2 a2)
  let x5 ← o.add (g r 5) a3
  pure [x0, x1, x2, x3, x4, x5, g r 6, g r 7]

end

/-! ## The blocks with products -/

/-- The operations of a block, and the values it leaves. -/
def blk (f : B (List Nat)) : List Op × List Nat := let r := f.run ⟨0, []⟩; (r.2.ops.reverse, r.1)

def inp (o : Nat) : B (List Nat) := (List.range 8).mapM fun i => emit (.reg (o + i))

/-- The blocks' constants. -/
def pool : List K4 := [K4.all (bias 0), K4.all (bias 1), K4.all (bias 2), M48]

/-- The constants are at `r10`, and the slot of a value with no register at `3264` of the working space. -/
def cfg : Cfg := ⟨.r10, pool, 3264⟩

/-- `ymm0`–`ymm7`, carried. -/
def carBlk : List Op × List Nat := blk do car ssa (← inp 0)
/-- `ymm0`–`ymm15`, two vectors, carried. -/
def car2Blk : List Op × List Nat := blk do let a ← car ssa (← inp 0); let b ← car ssa (← inp 8); pure (a ++ b)
/-- The square of `ymm0`–`ymm7`, carried limbs. -/
def sqrBlk : List Op × List Nat := blk do red ssa (← sqrCols ssa (← inp 0))
/-- The product of `ymm0`–`ymm7` and `ymm8`–`ymm15`, carried limbs. -/
def mulBlk : List Op × List Nat := blk do red ssa (← mulCols ssa (← inp 0) (← inp 8))

def blkCode (b : List Op × List Nat) : List Instr := alloc cfg b.1 b.2.zipIdx

/-! ## The blocks between them -/

/-- Where a program has its vectors: slots `SA`, `SB`, `ST` (for what it needs for a while) and `SE` (an entry), each
256 bytes, from `base` of the working space. -/
def SA : Nat := 1
def SB : Nat := 2
def ST : Nat := 3
def SE : Nat := 0

/-- The quadwords in which the masks of lanes are. -/
def maskWords : List Nat := [1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0].map fun b => if b = 1 then 2 ^ 64 - 1 else 0

/-- Where in them the mask of the lanes `m` is. -/
def maskAt (m : Nat) : Nat := match m with
  | 1 => 1 | 2 => 7 | 4 => 10 | 8 => 2 | 3 => 0 | 12 => 3 | 6 => 4 | _ => 5

/-- All the constants at `r10`. -/
def kwords : List Nat := (pool.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]) ++ maskWords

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

section
variable (base : Nat)

def sl (f i : Nat) : MemOp := at_ .rdi (base + (256 * f + 32 * i))
def lds (d f i : Nat) : Instr := .evLoad (v d) (sl base f i)
def sts (f i r : Nat) : Instr := .evStore (sl base f i) (v r)

/-- A block: what `f` is for each limb, after `pre`. -/
def limbs (pre : List Instr) (f : Nat → List Instr) : List Instr := pre ++ (List.range 8).flatMap f

/-- `[6 (X² - Z⁴), 2 Y, 2 Y, 2 Y + Z]` into `ymm0`–`ymm7`, for a doubling. -/
def load : List Instr := limbs [] fun i => [lds base i SB i, prm i i 0 1 1 3]

/-- After a doubling's first squares. -/
def dbl1 : List Instr := limbs [mk 30 8, mk 31 12] fun i =>
  [prm 10 i 1 1 1 1, lds base 11 SA i, sts base ST i i, pan 10 10 30, pan 11 11 31, psb i i 10, psb i i 11, sts base SA i i]

/-- After its second. -/
def dbl2 : List Instr := limbs [mk 29 1, mk 30 8, mk 31 3] fun i =>
  [lds base 16 SB i, prm 12 i 1 1 1 1, lds base 13 ST i, psb 10 i 16, prm 13 13 0 0 0 0, prm 10 10 2 2 2 2, lds base 14 SA i, psl 15 12 3,
   psb 10 10 12, pan 14 14 30, pad 15 15 13, pad 11 10 10, psb 15 15 14, pad 10 11 11, sts base ST i 15, pan 11 11 31, psb 10 10 13,
   pan 16 16 29, pad 10 10 11, pad 10 10 16, bl 10 i 30, mov i 10, sts base SA i 10]

/-- After its third. -/
def dbl3 : List Instr := limbs [mk 29 1, mk 30 11] fun i =>
  [prm 10 i 2 0 0 0, prm 11 i 3 1 1 1, lds base 12 ST i, psb 10 10 11, psb 13 10 12, pad 12 10 10, pad 10 12 12, pad 12 12 10,
   bl 13 12 29, bl i 13 30, sts base SB i i, mov i 13]

/-- The factors of an addition's first products. -/
def add1 : List Instr := limbs [mk 29 1] fun i =>
  [lds base 16 SB i, prm 17 16 1 3 1 3, lds base 18 SA i, psb i 17 16, prm 18 18 3 3 3 3, lds base (8 + i) SE i, bl i 18 29, sts base ST i i]

/-- Those of its second. -/
def add2 : List Instr := limbs [mk 29 1, mk 30 4] fun i =>
  [lds base 16 SA i, prm 16 16 2 2 2 2, prm 17 i 0 0 0 0, pad 16 16 17, lds base 18 ST i, sts base ST i 16, pad 17 16 16, prm 19 i 1 1 1 1,
   prm 20 18 1 1 1 1, mov (8 + i) 17, bl (8 + i) 18 29, mov i 17, bl i 19 29, bl i 20 30]

/-- Those of its third. -/
def add3 : List Instr := limbs [mk 29 1, mk 30 4, mk 31 8] fun i =>
  [pad 16 i i, lds base 17 SB i, prm 17 17 1 1 1 1, psb 16 16 17, prm 18 i 2 2 2 2, prm 19 i 1 1 1 1, bl 18 16 29,
   lds base 20 SA i, pxr 21, lds base 22 ST i, psb 20 21 20, sts base ST i 18, bl 22 16 29, bl 22 20 30, bl 22 18 31, bl 19 16 29, bl 19 18 31,
   mov i 22, mov (8 + i) 19]

/-- Those of its fourth. -/
def add4 : List Instr := limbs [mk 28 2, mk 29 1, mk 30 4, mk 31 8] fun i =>
  [prm 16 i 1 1 1 1, psb 17 i 16, prm 18 i 2 2 2 2, pad 19 18 18, psb 17 17 19, prm 17 17 0 0 0 0, prm 20 i 3 3 3 3,
   pxr 21, psb 21 21 17, bl 21 20 31, sts base SA i 21, psb 21 18 17, psb 22 17 20, pad 23 17 20, bl 23 16 28, bl 23 21 29, bl 23 17 31,
   mov (8 + i) 23, lds base 24 SB i, lds base 25 ST i, bl 22 25 29, bl 22 24 28, bl 22 17 31, mov i 22]

/-- After its fourth. -/
def add5 : List Instr := limbs [mk 29 1, mk 30 4, mk 31 8] fun i =>
  [prm 16 i 3 3 3 3, prm 17 i 1 1 1 1, psb 17 i 17, prm 17 17 0 0 0 0, pad 17 17 17, lds base 18 ST i, pan 18 18 31, pad 17 17 18,
   prm 19 i 2 2 2 2, pad 20 19 19, pad 19 19 20, pad 19 19 19, bl 17 19 29, mov i 17, bl 17 16 30, sts base SB i 17]

/-! The table of odd multiples of `P = (x, y)`, from `(x, y, 0, 1)` in slot `SE`: `2 P` and `P` with one `Z`, then
`2 P` added to the multiple before by co-Z additions. Between them the points are `(X₁, Y₁, Z)`, which is `2 P`, and
`(X₁ - u, Y₁ - v, Z)`, with the factors of the next addition's first products `[v², X₁ u², u u², Z u]` in registers,
`[v, X₁, u, Z]` in slot `SA` and `Y₁` in slot `SB`. -/

/-- After the square of `(x, y, 0, 1)`: the factors of `[x y², y⁴, M²]`, for `M = 3 (x² - 1)`. -/
def tdbl1 : List Instr := limbs [mk 29 1, mk 30 4] fun i =>
  [lds base 16 SE i, prm 17 i 0 0 0 0, prm 18 16 3 3 3 3, psb 17 17 18, pad 18 17 17, pad 17 17 18, prm 19 i 1 1 1 1,
   mov (8 + i) 19, bl (8 + i) 17 30, bl 19 16 29, bl 19 17 30, mov i 19, sts base ST i 17]

/-- Those of `[M u, u²]`: `2 P` has `X₁ = M² - 8 x y²`, and `P` has `4 x y²`. -/
def tdbl2 : List Instr := limbs [mk 29 1, mk 30 2, mk 31 4] fun i =>
  [prm 16 i 0 0 0 0, psl 17 16 2, prm 18 i 2 2 2 2, psb 18 18 17, psb 18 18 17, psb 19 18 17, prm 20 i 1 1 1 1,
   mov (8 + i) 19, lds base 21 ST i, bl 19 21 29, mov i 19, psl 20 20 3, bl 20 18 30, bl 20 (8 + i) 31, sts base SA i 20]

/-- The first addition's factors. -/
def tdbl3 : List Instr := limbs [mk 28 8, mk 29 1, mk 30 2, mk 31 6] fun i =>
  [lds base 16 SA i, prm 17 i 0 0 0 0, prm 18 16 0 0 0 0, pad 19 17 18, pxr 20, psb 19 20 19, psb 20 19 18,
   sts base SB i 19, lds base 21 SE i, prm 21 21 1 1 1 1, pad 21 21 21, prm 22 i 1 1 1 1, prm 23 16 2 2 2 2,
   bl 16 20 29, bl 16 21 28, sts base SA i 16, mov i 16, bl 20 22 31, bl 20 23 28, mov (8 + i) 20]

/-- After an addition's first products: the factors of `[Y₁ u³, v u', u'²]`. The sum's `X` and `u` are in slot `ST`. -/
def tadd1 : List Instr := limbs [mk 29 1, mk 30 4] fun i =>
  [prm 16 i 1 1 1 1, prm 17 i 2 2 2 2, prm 18 i 0 0 0 0, psb 18 18 16, psb 18 18 16, pad 18 18 17, psb 20 16 18,
   lds base 21 SA i, prm 22 21 0 0 0 0, lds base 23 SB i, mov (8 + i) 20, bl (8 + i) 17 29, bl 22 23 29, bl 22 20 30,
   bl 21 18 29, sts base ST i 21, bl i 20 30, sts base SA i i, mov i 22]

/-- After its second: the next addition's factors, and the sum as `[X, Y, u, _]` in slot `ST`. -/
def tadd2 : List Instr := limbs [mk 28 8, mk 29 1, mk 30 2] fun i =>
  [prm 16 i 0 0 0 0, prm 17 i 1 1 1 1, prm 18 i 2 2 2 2, psb 19 17 16, psb 20 16 19, lds base 21 ST i, bl 21 19 30, sts base ST i 21,
   lds base 22 SA i, bl 22 20 29, sts base SA i 22, prm 24 22 2 2 2 2, bl 18 20 29, bl 18 24 28, mov (8 + i) 18, sts base SB i 16, mov i 22]

/-- The last sum's `Z`. -/
def tz : List Instr := limbs [] fun i => [lds base i SA i, prm i i 3 3 3 3]

/-- The factors of `[w², Y w, u w]`, for a point `[X, Y, u, _]` in slot `ST` and the inverse `w` of its `Z` in lane 0 of `SE`. -/
def tback1 : List Instr := limbs [mk 29 1] fun i =>
  [lds base i SE i, prm i i 0 0 0 0, lds base (8 + i) ST i, bl (8 + i) i 29]

/-- Those of `[X w², Y w³]`. The inverse of the `Z` before is left in slot `SE`. -/
def tback2 : List Instr := limbs [mk 29 1] fun i =>
  [prm 16 i 2 2 2 2, sts base SE i 16, lds base 17 ST i, prm (8 + i) i 0 0 0 0, bl i 17 29]

end

end VG.Impl.Fe48.X86_64.P384
