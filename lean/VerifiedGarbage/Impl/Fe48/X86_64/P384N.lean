module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX512_IFMA: products of four field elements with no carries first

`mulN` multiplies two vectors of four field elements whose limbs are any
numbers in `[0, 2^52)`, with no carries first (`P384.mul` carries both), and
`sqrN` squares one whose limbs are in `[0, 2^51)`: the low and the high 52
bits of the limbs' products are added in columns, each high half 16 times
the next column's (`c_k = L_k + 16 H_(k-1)`), from constants (`mulH`,
`sqrH`, and `mulL0`, `sqrL0` for the first column) that are zero modulo `p`
in all and keep each sum from below zero where it is shifted; a constant
below zero is taken off at the end of its column instead. The columns from
`2^384` on are folded with `2^384 = 2^128 + 2^96 - 2^32 + 1`, and one carry
leaves limbs below `2^49`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384N

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma

/-- What the high halves of the products' columns start from, divided by 16 (column `k + 1`'s), and the first
column's. -/
def mulH : List Int := [21474770420889, 15045402493565, 13086696144269, 21805481853209, 22011640283685, 30532855398847, 13198367392419, 56589733177851924, 42236030053515280, -76005884188098528, -61651957726576614, -94870330010501079, -75730104608620512, -104163402288463872, -80238102282502144]
def mulL0 : Nat := 32567663272289
def sqrH : List Int := [21865611658278, 13692489367708, 13176892030050, 21947215773754, 22003050348679, 30678884286573, 13164007653551, 15212860061777930, 10991147996676104, -20556164181196784, -16334383396945907, -25627434200072172, -19997956140695536, -28165107036979200, -21128254094049280]
def sqrL0 : Nat := 60742648727681

/-- The first values of the columns of the 512-bit products' halves (`P384Z.lean`), each half's column `k` from
`2^(48 k)` (with the high half's four columns higher): each column of the whole product starts from what `mulN`'s
does, but for the four top ones, which add `zTop` in the fold. -/
def zSeed : List Int := [32567663272289, 343596326734224, 240726439897040, 209387138308304, 316320046379055,
  8589917804736, 247799246484512, 1786739970400, 905119410799251729, 675767890938439744, -1216341946256060960,
  -986433110365196224]
def zTop : List Int := [-2423044690967268993, -1887449564676367936, -450272490359360992, -297376526154838080]

/-- The constants of `zSeed` and `zTop` that are not `mulN`'s, as sizes. -/
def zPool : List K4 := ((zSeed.drop 1 ++ zTop).map fun x => if x < 0 then (-x).toNat else x.toNat).map K4.all

/-- Their words. -/
def zWords : List Nat := zPool.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]

section
variable {m : Type → Type} [Monad m] {α : Type}

/-- A column's first value, if any. -/
def seedOf (o : Ops m α) (w : Nat) : m (Option α) := if w = 0 then pure none else some <$> o.const (K4.all w)

/-- The fold of the sixteen columns `c` from `2^384` on, with `2^384 = 2^128 + 2^96 - 2^32 + 1`, and one carry. -/
def foldN (o : Ops m α) (d : α) (c : List α) : m (List α) := do
  let g := fun (l : List α) i => l.getD i d
  let h := c.drop 8
  let h0 ← o.add (← o.maddc false (some (g h 0)) (g h 6) (K4.all (2 ^ 32))) (g h 6)
  let h1 ← o.add (← o.add (← o.maddc false (some (g h 1)) (g h 7) (K4.all (2 ^ 32))) (g h 7)) (← o.sll (← o.sra (g h 6) 20) 4)
  let h2 ← o.add (g h 2) (← o.sll (← o.sra (g h 7) 20) 4)
  let s7 ← o.add (← o.add (g c 7) (g h 7)) (g h 5)
  let v7 ← o.add (← o.sra s7 32) (← o.sub (g h 5) (g h 7))
  let h0 ← o.add h0 (← o.srl v7 16)
  let h := [h0, h1, h2] ++ h.drop 3
  let mut s : List α := []
  let mut v : List α := []
  for j in List.range 7 do
    let x ← o.add (g c j) (g h j)
    let x ← if j ≥ 2 then o.add x (g h (j - 2)) else pure x
    let y ← if j ≥ 2 then do o.add (← o.sra x 32) (← o.sub (g h (j - 2)) (g h j)) else do o.sub (← o.sra x 32) (g h j)
    s := s ++ [x]; v := v ++ [y]
  s := s ++ [s7]; v := v ++ [v7]
  let mut r : List α := []
  for j in List.range 8 do
    let l ← o.add (← o.andc (g s j) (K4.all (2 ^ 32 - 1))) (← o.slr (g v j) 48 16)
    let l ← if j > 0 then do o.add l (← o.srl (g v (j - 1)) 16) else pure l
    r := r ++ [l]
  pure r

/-- The product whose columns have the factors `f`: columns `c_k = L_k + 16 H_(k-1)` from the constants `hs` and `l0`, then
the fold and one carry. -/
def prodN (o : Ops m α) (d : α) (f : Nat → List (α × α)) (hs : List Int) (l0 : Nat) : m (List α) := do
  let g := fun (l : List α) i => l.getD i d
  let mut H : List α := []
  for k in List.range 15 do
    let sd := hs.getD k 0
    let mut acc ← seedOf o sd.toNat
    for (a, b) in f k do
      acc := some (← o.madd true acc a b)
    if sd < 0 then acc := some (← o.sub (acc.getD d) (← o.const (K4.all (-sd).toNat)))
    H := H ++ [acc.getD d]
  let mut c : List α := []
  for k in List.range 16 do
    let mut acc ← if k = 0 then seedOf o l0 else pure none
    if k < 15 then
      for (a, b) in f k do
        acc := some (← o.madd false acc a b)
    let hk ← if k = 0 then pure none else some <$> o.sll (g H (k - 1)) 4
    let ck ← match acc, hk with
      | some x, some y => o.add x y
      | some x, none => pure x
      | none, some y => pure y
      | none, none => pure d
    c := c ++ [ck]
  foldN o d c

/-- The square of `a`, whose limbs are below `2^51`. -/
def sqrN (o : Ops m α) (a : List α) : m (List α) := do
  let some d := a.head? | pure []
  let a2 ← (a.take 7).mapM fun x => o.add x x
  prodN o d (P384.sqrFac a a2 d) sqrH sqrL0

/-- The product of `a` and `b`, whose limbs are below `2^52`. -/
def mulN (o : Ops m α) (a b : List α) : m (List α) := do
  let some d := a.head? | pure []
  prodN o d (P384.mulFac a b d) mulH mulL0

end

/-! ## The blocks -/

/-- The blocks' constants: the columns' first values (the size of those below zero), then the fold's. -/
def poolN : List K4 := (((mulH ++ sqrH).map fun x => if x < 0 then (-x).toNat else x.toNat) ++
  [mulL0, sqrL0, 2 ^ 32, 2 ^ 32 - 1]).map K4.all

/-- The constants are at `r10`, and the slot of a value with no register at `3264` of the working space. -/
def cfgN : Cfg := ⟨.r10, poolN, 3264, false, some (32 * poolN.length)⟩

/-- The product of `ymm0`–`ymm7` and `ymm8`–`ymm15`. -/
def mulNBlk : List Op × List Nat := blk do mulN ssa (← P384.inp 0) (← P384.inp 8)
/-- The square of `ymm0`–`ymm7`. -/
def sqrNBlk : List Op × List Nat := blk do sqrN ssa (← P384.inp 0)

def blkCodeN (b : List Op × List Nat) : List Instr := alloc cfgN b.1 b.2.zipIdx

/-- All the constants at `r10`. -/
def kwordsN : List Nat := (poolN.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]) ++
  [0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080]

end VG.Impl.Fe48.X86_64.P384N
