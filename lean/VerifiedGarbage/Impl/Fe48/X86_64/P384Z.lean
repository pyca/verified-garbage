module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384EcdhWin

/-!
# P-384 on x86-64 with AVX512_IFMA: products of four field elements in 512-bit registers

`mulN`'s product (`P384N.lean`) with its limb products in `zmm` registers, for Zen 5, which runs a 512-bit
multiplication as fast as a 256-bit one: each `zmm` register of the first factor holds a limb in both halves
(`insZ`), and those of the second factor its limbs `j` and `j + 4` (`ymm j` and `ymm (j + 4)` of the 256-bit
product's factor), so that both halves run one program (`colsZ`): the product of the first factor and four limbs of
the second, in twelve columns. The high half's columns are those from `2^192` of the whole product, so after
`extZ` takes them out, `foldZ` adds the halves' columns, the top four constants `zTop` (each half's columns start
from `zSeed`, which leaves the whole product's columns as `mulN`'s but for those four), and folds them as `mulN`
does (`foldN`).

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Z

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P384N
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)

section
variable {m : Type → Type} [Monad m] {α : Type}

/-- The factors of column `k` of the product of `a` and four limbs `b`. -/
def facZ (a b : List α) (d : α) (k : Nat) : List (α × α) :=
  (List.range 8).reverse.filterMap fun i => if k < i ∨ 4 ≤ k - i then none else some (a.getD i d, b.getD (k - i) d)

/-- The twelve columns of the product of `a` and four limbs `b`, each `c_k = L_k + 16 H_(k-1)` from `zSeed`. -/
def colsZ (o : Ops m α) (d : α) (a b : List α) : m (List α) := do
  let g := fun (l : List α) i => l.getD i d
  let mut H : List α := []
  for k in List.range 11 do
    let mut acc : Option α := none
    for (x, y) in facZ a b d k do
      acc := some (← o.madd true acc x y)
    H := H ++ [acc.getD d]
  let mut c : List α := []
  for k in List.range 12 do
    let sd := zSeed.getD k 0
    let mut acc ← seedOf o sd.toNat
    if k < 11 then
      for (x, y) in facZ a b d k do
        acc := some (← o.madd false acc x y)
    let hk ← if k = 0 then pure none else some <$> o.sll (g H (k - 1)) 4
    let ck ← match acc, hk with
      | some x, some y => o.add x y
      | some x, none => pure x
      | none, some y => pure y
      | none, none => pure d
    let ck ← if sd < 0 then o.sub ck (← o.const (K4.all (-sd).toNat)) else pure ck
    c := c ++ [ck]
  pure c

/-- The sixteen columns of the whole product from the halves' columns `z` and `h` (from `2^192`), with `zTop` added to
the top four, folded. -/
def foldZ (o : Ops m α) (d : α) (z h : List α) : m (List α) := do
  let g := fun (l : List α) i => l.getD i d
  let mut c : List α := []
  for k in List.range 16 do
    let x ← if k < 4 then pure (g z k) else if k < 12 then o.add (g z k) (g h (k - 4)) else pure (g h (k - 4))
    let t := if k < 12 then 0 else zTop.getD (k - 12) 0
    let x ← if t < 0 then o.sub x (← o.const (K4.all (-t).toNat)) else pure x
    c := c ++ [x]
  foldN o d c

end

/-! ## The blocks -/

/-- The words at `r10` (`P384EcdhWin.constsWords`). -/
def wordsZ : List Nat := P384EcdhWin.constsWords.map BitVec.toNat

/-- They, four at a time. -/
def poolZ : List K4 := (List.range (wordsZ.length / 4)).map fun i =>
  ⟨wordsZ.getD (4 * i) 0, wordsZ.getD (4 * i + 1) 0, wordsZ.getD (4 * i + 2) 0, wordsZ.getD (4 * i + 3) 0⟩

/-- The halves' code: on `zmm` registers, constants in both halves; the fold's: on `ymm` registers. -/
def cfgZ : Cfg := ⟨.r10, poolZ, 3264, true, some (32 * poolN.length)⟩
def cfgF : Cfg := ⟨.r10, poolZ, 3264, false, some (32 * poolN.length)⟩

/-- The halves' columns of `ymm0`–`ymm7` times `ymm8`–`ymm11`, into `ymm16`–`ymm27`. -/
def colsZBlk : List Op × List Nat := blk do
  let a ← P384.inp 0
  let b ← (List.range 4).mapM fun i => emit (.reg (8 + i))
  colsZ ssa (a.getD 0 0) a b

/-- The product of the columns of `ymm16`–`ymm27` and `ymm0`–`ymm11` (from `2^192`), folded, into `ymm0`–`ymm7`. -/
def foldZBlk : List Op × List Nat := blk do
  let z ← (List.range 12).mapM fun i => emit (.reg (16 + i))
  let h ← (List.range 12).mapM fun i => emit (.reg i)
  foldZ ssa (z.getD 0 0) z h

/-- Each register of the first factor in both halves, and limbs `j` and `j + 4` of the second in `zmm (8 + j)`. -/
def insZ : List Instr :=
  (List.range 8).map (fun i => .e5op (.vinserti64x4 (vreg i) (vreg i) (vreg i) 1)) ++
  (List.range 4).map fun j => .e5op (.vinserti64x4 (vreg (8 + j)) (vreg (8 + j)) (vreg (12 + j)) 1)

/-- The high halves of `zmm16`–`zmm27` into `ymm0`–`ymm11`. -/
def extZ : List Instr := (List.range 12).map fun k => .e5op (.vextracti64x4 (vreg k) (vreg (16 + k)) 1)

/-- The product of `ymm0`–`ymm7` and `ymm8`–`ymm15`, whose limbs are below `2^52`, into `ymm0`–`ymm7`. -/
def mulZCode : List Instr :=
  insZ ++ alloc cfgZ colsZBlk.1 (colsZBlk.2.zipIdx.map fun (v, i) => (v, 16 + i)) ++ extZ ++
    alloc cfgF foldZBlk.1 foldZBlk.2.zipIdx

end VG.Impl.Fe48.X86_64.P384Z
