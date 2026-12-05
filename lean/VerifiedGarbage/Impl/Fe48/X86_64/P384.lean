module

public import VerifiedGarbage.Impl.Fe48.X86_64.Pts

/-!
# P-384 on x86-64 with AVX512_IFMA: products of four field elements

A vector of four field elements is eight `ymm` registers or slots, each with
a limb of each: `x = Σ 2^(48 i) x_i`, with signed limbs of up to 62 bits. A
product first carries its operands (`car`: the limbs are then below `2^48 +
2^16`), adds the low and the high 52 bits of the limbs' products in columns,
and takes off a multiple of `p = 2^384 - 2^128 - 2^96 + 2^32 - 1` by shifts
and additions (`red`), which leaves limbs below `2^57`. What is between
the products is in `Pts.lean`.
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

def inp (o : Nat) : B (List Nat) := (List.range 8).mapM fun i => emit (.reg (o + i))

/-- The blocks' constants. -/
def pool : List K4 := [K4.all (bias 0), K4.all (bias 1), K4.all (bias 2), M48]

/-- The constants are at `r10`, and the slot of a value with no register at `3264` of the working space. -/
def cfg : Cfg := ⟨.r10, pool, 3264, false⟩

/-- `ymm0`–`ymm7`, carried. -/
def carBlk : List Op × List Nat := blk do car ssa (← inp 0)
/-- `ymm0`–`ymm15`, two vectors, carried. -/
def car2Blk : List Op × List Nat := blk do let a ← car ssa (← inp 0); let b ← car ssa (← inp 8); pure (a ++ b)
/-- The square of `ymm0`–`ymm7`, carried limbs. -/
def sqrBlk : List Op × List Nat := blk do red ssa (← sqrCols ssa (← inp 0))
/-- The product of `ymm0`–`ymm7` and `ymm8`–`ymm15`, carried limbs. -/
def mulBlk : List Op × List Nat := blk do red ssa (← mulCols ssa (← inp 0) (← inp 8))

def blkCode (b : List Op × List Nat) : List Instr := alloc cfg b.1 b.2.zipIdx
/-- On `zmm` registers, whose halves each have the block's vectors; the slots are then of 64 bytes, from `6208`. -/
def blkCodeZ (b : List Op × List Nat) : List Instr := alloc { cfg with sbase := 6208, z := true } b.1 b.2.zipIdx

/-- All the constants at `r10`. -/
def kwords : List Nat := (pool.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]) ++ maskWords

end VG.Impl.Fe48.X86_64.P384
