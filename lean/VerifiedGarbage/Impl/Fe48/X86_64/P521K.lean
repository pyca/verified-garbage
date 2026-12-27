module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521
public import VerifiedGarbage.Impl.Fe48.X86_64.AllocR

/-!
# P-521 on x86-64 with AVX512_IFMA: products by two levels of Karatsuba

The limbs, taken in the order `k ↦ 8 k mod 11` of their bits (`ring`), are the
coefficients of an element of `Z[t]/(t^11 - 2)`, with `t = 2^379` modulo `p`
(`e (8 k mod 11)` is `379 k mod 521`). Row `i` of a product `a b` is then
`Σ_j w(i - j) b_j` with `w i = a_i`, or `2 a_(11+i)` below zero: a Toeplitz
matrix of `a` times `b`, cut twice in halves of three limbs (a twelfth row
and limb of `b` being zero), so that nine products of blocks of three limbs
by three make the rows (75 products of limbs instead of 121).

The sums of limbs of `a` stay below `2^52` for limbs of 48 bits and a little
more. The differences of limbs of `b` are kept from below zero by adding a
multiple of `p` to `b` (`zb`, with small numbers of units in each limb), and
the rows, where blocks are taken from each other, by constants (`seeds`) that
are a multiple of `p` in all. The rows' columns are carried once.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521K

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P521 (e w)

/-- The limb (in the order of bits) of coefficient `k`, its width, and the coefficient of the limb below. -/
def ring (k : Nat) : Nat := 8 * k % 11
def rw (k : Nat) : Nat := w (ring k)
def below (k : Nat) : Nat := (k + 4) % 11

/-- The multiple of `p` added to `b`, coefficient by coefficient. -/
def zb : List Nat := [3377699720527867, 2533274790395903, 1407374883553275, 844424930131962, 703687441776639,
  140737488355327, 703687441776639, 844424930131956, 140737488355319, 140737488355323, 140737488355325]

/-- What the rows start from: those of `f` (rows 0–2), `e` (rows 6–8, taken from `f`'s), the last two rows (taken from
both), and what rows 3–5 get added. -/
def seedF : Nat := 555631604026832970
def seedE : Nat := 833447406040248468
def seedL : Nat := 1111263208053663966
def seedR3 : List Nat := [555631604026832970, 277815802013415498, 277815802013415498]

section
variable {m : Type → Type} [Monad m] {α : Type}

/-- Values already made, by a key: `[l, i]` the left factor of level `l` (`w`, `w3`, `w6`, `w9`) at `i`, `[4, j, d]`
`b_j - b_(j+d)`, `[5, j]` `g`'s right factor. -/
abbrev Memo (α : Type) := List (List Int × α)

/-- `f` once: what it made before, if anything has the key. -/
def once (key : List Int) (f : StateT (Memo α) m α) : StateT (Memo α) m α := do
  match (← get).find? (·.1 == key) with
  | some (_, x) => pure x
  | none => let x ← f; modify (((key, x)) :: ·); pure x

/-- The left factors: `w` of level `l` at `i` (at most `fuel` deep). -/
def left (o : Ops m α) (a : List α) (d : α) : Nat → Nat → Int → StateT (Memo α) m α
  | 0, _, _ => pure d
  | fuel + 1, l, i =>
    if l = 0 ∧ 0 ≤ i then pure (a.getD i.toNat d) else
    once [l, i] do
      if i < 0 ∧ l ≠ 1 then
        let x ← left o a d fuel l (i + 11)
        liftM (o.add x x)
      else
        -- w3 i = w i + w (i-3), w6 i = w i + w (i-6), w9 i = w6 i + w6 (i-3)
        let (l', s) : Nat × Int := if l = 1 then (0, 3) else if l = 2 then (0, 6) else (2, 3)
        let x ← left o a d fuel l' i
        let y ← left o a d fuel l' (i - s)
        liftM (o.add x y)

/-- A row's sums of low and of high halves. -/
abbrev Row (α : Type) := Option α × Option α

/-- `acc + x y`, both halves. -/
def term (o : Ops m α) (r : Row α) (x y : α) : StateT (Memo α) m (Row α) := do
  let lo ← liftM (o.madd false r.1 x y)
  let hi ← liftM (o.madd true r.2 x y)
  pure (some lo, some hi)

/-- `r - s`, both halves (a missing sum is zero). -/
def minus (o : Ops m α) (d : α) (r s : Row α) : StateT (Memo α) m (Row α) := do
  let z : Option α → StateT (Memo α) m α := fun x => match x with | some x => pure x | none => liftM o.zero
  let lo ← liftM (o.sub (← z r.1) (s.1.getD d))
  let hi ← liftM (o.sub (← z r.2) (s.2.getD d))
  pure (some lo, some hi)

/-- Blocks side by side, diagonal by diagonal in the orders given: each is its rows, its left factors' level and
offset, its right factors, and the order of its diagonals. -/
def side (o : Ops m α) (left : Nat → Int → StateT (Memo α) m α)
    (bs : List (List (Row α) × Nat × Int × (Nat → StateT (Memo α) m α) × List Int)) :
    StateT (Memo α) m (List (List (Row α))) := do
  let mut rows := bs.map (·.1)
  for n in List.range 5 do
    for (blk, q) in bs.zipIdx do
      let (_, l, off, right, ord) := blk
      let dg := ord.getD n 0
      let mut rs := rows.getD q []
      for i in List.range rs.length do
        let j : Int := i - dg
        if 0 ≤ j ∧ j < 3 then
          let x ← left l (off + dg)
          let y ← right j.toNat
          rs := rs.set i (← term o (rs.getD i (none, none)) x y)
      rows := rows.set q rs
  pure rows

/-- The product's carried limbs, in the order of `ring`. -/
def mulKS (o : Ops m α) (a b₀ : List α) (d : α) : StateT (Memo α) m (List α) := do
  let b ← (List.range 11).mapM fun k => liftM (o.addc (b₀.getD k d) (K4.all (zb.getD k 0)))
  let L := left o a d 8
  let less : Nat → Nat → StateT (Memo α) m α := fun j dd =>
    if j + dd < 11 then once [4, j, dd] (liftM (o.sub (b.getD j d) (b.getD (j + dd) d))) else pure (b.getD j d)
  let seed : Nat → StateT (Memo α) m (Row α) := fun s => do pure (some (← liftM (o.const (K4.all s))), none)
  let f0 ← (List.range 3).mapM fun _ => seed seedF
  let e0 ← (List.range 3).mapM fun _ => seed seedE
  let r1 ← side o L [(f0, 1, 0, fun j => less (3 + j) 6, [-1, 1, 0, -2, 2]), (e0, 2, 6, fun j => less j 3, [2, 1, 0, -1, -2])]
  let f := r1.getD 0 []; let e := r1.getD 1 []
  let gr : Nat → StateT (Memo α) m α := fun j => once [5, j] do
    let x ← less j 6; let y ← less (3 + j) 6; liftM (o.sub x y)
  let fg := (← side o L [(f, 0, 0, gr, [-2, -1, 0, 1, 2])]).getD 0 []
  let mut rows : List (Row α) := List.replicate 11 (none, none)
  for i in List.range 3 do
    rows := rows.set (6 + i) (← minus o d (e.getD i (none, none)) (fg.getD i (none, none)))
  let r2 ← side o L [(fg, 2, 0, fun j => less (6 + j) 3, [-2, -1, 0, 1, 2]), (f, 1, 3, fun j => less j 6, [0, 1, -1, 2, -2])]
  let fgo := r2.getD 0 []; let fz := r2.getD 1 []
  for i in List.range 3 do rows := rows.set i (fgo.getD i (none, none))
  let last ← (List.range 2).mapM fun _ => seed seedL
  for r in [5, 1, 8, 4, 0, 7, 3, 10, 6, 2, 9] do
    if 3 ≤ r ∧ r ≤ 5 then
      let x ← minus o d (fz.getD (r - 3) (none, none)) (fgo.getD (r - 3) (none, none))
      let lo ← liftM (o.addc (x.1.getD d) (K4.all (seedR3.getD (r - 3) 0)))
      rows := rows.set r (some lo, x.2)
    if r = 7 then
      rows := rows.set 10 (← minus o d (← minus o d (last.getD 1 (none, none)) (fz.getD 1 (none, none))) (rows.getD 7 (none, none)))
    if r = 6 then
      rows := rows.set 9 (← minus o d (← minus o d (last.getD 0 (none, none)) (fz.getD 0 (none, none))) (rows.getD 6 (none, none)))
    let frm := [9, 6, 3, 0].getD (r / 3) 0
    for j in (List.range 3).map (frm + ·) do
      if j < 11 then
        let x ← L 3 ((r : Int) - (j - frm : Nat))
        rows := rows.set r (← term o (rows.getD r (none, none)) x (b.getD j d))
  let cols ← (List.range 11).mapM fun k => do
    let jb := below k
    let hi ← liftM (o.sll (((rows.getD jb (none, none)).2).getD d) (52 - rw jb))
    liftM (o.add (((rows.getD k (none, none)).1).getD d) hi)
  (List.range 11).mapM fun k => do
    let jb := below k
    let lo ← liftM (o.andc (cols.getD k d) (K4.all (2 ^ rw k - 1)))
    let hi ← liftM (o.srl (cols.getD jb d) (rw jb))
    liftM (o.add lo hi)

/-- `mulKS` on limbs in the order of bits: the product's limbs in the order of bits. -/
def mulK (o : Ops m α) (a b : List α) : m (List α) := do
  let some d := a.head? | pure []
  let perm := fun (x : List α) => (List.range 11).map fun k => x.getD (ring k) d
  let r ← (mulKS o (perm a) (perm b) d).run' []
  pure ((List.range 11).map fun i => r.getD (((List.range 11).find? (ring · = i)).getD 0) d)
end

/-- The constants of `mulK`'s block. -/
def poolK : List K4 := ((zb ++ [seedF, seedE, seedL] ++ seedR3 ++ [2 ^ 47 - 1, 2 ^ 48 - 1]).eraseDups).map K4.all

def cfgK : Cfg := ⟨.r10, poolK, 4736, false, none⟩

/-- The product of `ymm0`–`ymm10` and `ymm11`–`ymm21`, limbs of at most 48 bits and a little more. -/
def mulKBlk : List Op × List Nat := blk do mulK ssa (← P521.inp 0) (← P521.inp 11)

def mulKCode : List Instr := AllocR.alloc cfgK mulKBlk.1 mulKBlk.2.zipIdx

/-- A product's factors from slots, `A` at `r8` into `ymm0`–`ymm10` and `B` at `r9` into `ymm11`–`ymm21`, and its result to the
slot at `rdx`. -/
def ldA11 : List Instr := (List.range 11).map fun j => Instr.evLoad (VG.Impl.Rsa.X86_64.CrtIfma.vreg j) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .r8 (32 * j))
def ldB11 : List Instr :=
  (List.range 11).map fun j => Instr.evLoad (VG.Impl.Rsa.X86_64.CrtIfma.vreg (11 + j)) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .r9 (32 * j))
def stR11 : List Instr := (List.range 11).map fun j => Instr.evStore (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdx (32 * j)) (VG.Impl.Rsa.X86_64.CrtIfma.vreg j)
/-- `ymm11`–`ymm21` to the slot at `rdx`. -/
def stS11 : List Instr :=
  (List.range 11).map fun j => Instr.evStore (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdx (32 * j)) (VG.Impl.Rsa.X86_64.CrtIfma.vreg (11 + j))

/-- The words of `mulK`'s constants, at `r10`. -/
def kwordsK : List Nat := poolK.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]

/-- The byte of the row of constant `v` among `mulK`'s. -/
def kOffK (v : Nat) : Nat := 32 * (poolK.map K4.w0).idxOf v

/-- The carry of the 11 limbs in `ymm(o)`–`ymm(o + 10)`: each limb keeps its own bits and takes the bits above the limb below,
the lowest those above the highest (`2 ^ 521 = 1` modulo `p`); `ymm28`–`ymm31` are its scratch. -/
def carW (o : Nat) : List Instr :=
  let v := VG.Impl.Rsa.X86_64.CrtIfma.vreg
  let t (j : Nat) := v (30 + j % 2)
  let mk (j : Nat) := v (if w j = 48 then 28 else 29)
  [.evLoad (v 28) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .r10 (kOffK (2 ^ 48 - 1))),
    .evLoad (v 29) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .r10 (kOffK (2 ^ 47 - 1))),
    eshift false .vpsrlq (t 0) (v o) (BitVec.ofNat 8 (w 0)), ebin false .vpandq (v o) (v o) (mk 0)] ++
  ((List.range 10).flatMap fun i =>
    [eshift false .vpsrlq (t (i + 1)) (v (o + i + 1)) (BitVec.ofNat 8 (w (i + 1))),
      ebin false .vpandq (v (o + i + 1)) (v (o + i + 1)) (mk (i + 1)),
      ebin false .vpaddq (v (o + i + 1)) (v (o + i + 1)) (t i)]) ++
  [ebin false .vpaddq (v o) (v o) (t 10)]

/-- The carry of the first factor's limbs. -/
def carA : List Instr := carW 0

/-- The carry of the second factor's limbs. -/
def carB : List Instr := carW 11

end VG.Impl.Fe48.X86_64.P521K
