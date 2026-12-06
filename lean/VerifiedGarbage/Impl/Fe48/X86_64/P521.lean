module

public import VerifiedGarbage.Impl.Fe48.X86_64.Pts

/-!
# P-521 on x86-64 with AVX512_IFMA: products of four field elements

A vector of four field elements is eleven `ymm` registers or slots, each with
a limb of each: `x = Σ 2^(e i) x_i` for `e i = ⌈521 i / 11⌉`, so that limbs are
of 47 or 48 bits and `2^(e 11) = 2^521 = 1`: the limbs' products are in eleven
columns, with a factor of two where the rounding asks for it (`dbl`), and
need no reduction. A product first carries its operands (`car`), which leaves
limbs little above their 47 or 48 bits. What is between the products is in
`Pts.lean`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

/-- The first bit of limb `i`, and its bits. -/
def e (i : Nat) : Nat := (521 * i + 10) / 11
def w (i : Nat) : Nat := e (i + 1) - e i

/-- Whether the product of the limbs `i` and `j` is twice a limb `i + j`. -/
def two (i j : Nat) : Bool := e i + e j ≠ (if i + j < 11 then e (i + j) else 521 + e (i + j - 11))

/-- What is added to limb `i` before a carry: zero modulo `p` in all, and more than any limb is below zero. -/
def bias (i : Nat) : Nat := 2 ^ 62 - 2 ^ (62 - w ((i + 10) % 11))

section
variable {m : Type → Type} [Monad m] {α : Type}

/-- The limbs' carries, each into the next limb, the last's into the first. -/
def car (o : Ops m α) (x : List α) : m (List α) := do
  let some d := x.head? | pure []
  let y ← x.zipIdx.mapM fun (v, i) => o.addc v (K4.all (bias i))
  let lo ← y.zipIdx.mapM fun (v, i) => o.andc v (K4.all (2 ^ w i - 1))
  let hi ← y.zipIdx.mapM fun (v, i) => o.srl v (w i)
  (List.range 11).mapM fun i => o.add (lo.getD i d) (hi.getD ((i + 10) % 11) d)

/-- The columns from the low halves, and the high halves of the column before. -/
def sums (o : Ops m α) (L H : List α) : m (List α) := do
  let some d := L.head? | pure []
  (List.range 11).mapM fun k => do
    let j := (k + 10) % 11
    o.add (L.getD k d) (← o.sll (H.getD j d) (52 - w j))

/-- The product, its columns `g` at a time: a product of each in turn, so that `2 g` sums are under way at once, whose
multiply-adds do not wait for each other. A limb of `a` is doubled where a product with it is twice a limb, as it is
used, so that no doubled copy of `b` takes registers. -/
def mul (o : Ops m α) (a b : List α) (g : Nat := 1) : m (List α) := do
  let some d := a.head? | pure []
  let mut L : List (Option α) := List.replicate 11 none
  let mut H : List (Option α) := List.replicate 11 none
  for c in (List.range 11).filter (· % g = 0) do
    for i in List.range 11 do
      let ks := ((List.range g).map (c + ·)).filter (· < 11)
      let x := a.getD i d
      let x2 ← if ks.any fun k => two i ((k + 11 - i) % 11) then o.add x x else pure x
      for k in ks do
        let j := (k + 11 - i) % 11
        let y := if two i j then x2 else x
        L := L.set k (some (← o.madd false (L.getD k none) y (b.getD j d)))
        H := H.set k (some (← o.madd true (H.getD k none) y (b.getD j d)))
  sums o (L.map (·.getD d)) (H.map (·.getD d))

/-- The square, its columns `g` at a time, as `mul`'s. -/
def sqr (o : Ops m α) (a : List α) (g : Nat := 1) : m (List α) := do
  let some d := a.head? | pure []
  let a2 ← a.mapM fun x => o.add x x
  let mut L : List (Option α) := List.replicate 11 none
  let mut H : List (Option α) := List.replicate 11 none
  for c in (List.range 11).filter (· % g = 0) do
    for i in List.range 11 do
      for k in ((List.range g).map (c + ·)).filter (· < 11) do
        let j := (k + 11 - i) % 11
        if i ≤ j then
          let x := if two i j || i < j then a2.getD i d else a.getD i d
          let y := if two i j && i < j then a2.getD j d else a.getD j d
          L := L.set k (some (← o.madd false (L.getD k none) x y))
          H := H.set k (some (← o.madd true (H.getD k none) x y))
  sums o (L.map (·.getD d)) (H.map (·.getD d))

end

/-! ## The blocks with products -/

def inp (o : Nat) : B (List Nat) := (List.range 11).mapM fun i => emit (.reg (o + i))

/-- The blocks' constants. -/
def pool : List K4 := [K4.all (bias 0), K4.all (bias 1), K4.all (2 ^ 47 - 1), K4.all (2 ^ 48 - 1)]

/-- The constants are at `r10`, and the slots of values with no register from `4736` of the working space. -/
def cfg : Cfg := ⟨.r10, pool, 4736, false, none⟩

/-- `ymm0`–`ymm10`, carried. -/
def carBlk : List Op × List Nat := blk do car ssa (← inp 0)
/-- `ymm0`–`ymm21`, two vectors, carried. -/
def car2Blk : List Op × List Nat := blk do let a ← car ssa (← inp 0); let b ← car ssa (← inp 11); pure (a ++ b)
/-- The square of `ymm0`–`ymm10`, carried limbs, its columns four at a time. -/
def sqrBlk : List Op × List Nat := blk do sqr ssa (← inp 0) 4
/-- The product of `ymm0`–`ymm10` and `ymm11`–`ymm21`, carried limbs, its columns six at a time. -/
def mulBlk : List Op × List Nat := blk do mul ssa (← inp 0) (← inp 11) 6

def blkCode (b : List Op × List Nat) : List Instr := alloc cfg b.1 b.2.zipIdx
/-- On `zmm` registers, whose halves each have the block's vectors; the slots are then of 64 bytes, from `6144`. -/
def blkCodeZ (b : List Op × List Nat) : List Instr := alloc { cfg with sbase := 6144, z := true } b.1 b.2.zipIdx

/-- All the constants at `r10`. -/
def kwords : List Nat := (pool.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]) ++ maskWords ++ [0, 0, 0, 0]

end VG.Impl.Fe48.X86_64.P521
