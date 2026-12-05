module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Avx2
public import VerifiedGarbage.Impl.Fe48.X86_64.Pts

/-!
# P-521 on x86-64 with AVX2: products of four field elements

An element is nine limbs of 58 bits, `x = Σ 2^(58 i) x_i`, in `ymm` registers
or slots. `vpmuludq` multiplies numbers of 32 bits: a product first splits its
operands' limbs, which it carries, into 18 halves of 29 bits. The halves'
products are in 18 columns, as `2^522 = 2`: those that wrap around count twice.
A column is below `2^64`, and the columns' carries give the nine limbs.

`x` is in `ymm0`–`ymm8` and `y` in nine of the 44 slots of 32 bytes that a
product has for itself.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Avx2

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Impl.Fe48.X86_64.P384.Avx2 (bin add sub and shl shr mv ld st addM mulM)

/-- The constants, 32 bytes each, at `r10`: the halves' masks, and what is added to the limbs before a carry, which is zero modulo `p` in
all and more than any limb is below zero. -/
def pool : List K4 := [K4.all (2 ^ 29 - 1), K4.all (2 ^ 63 - 32), K4.all (2 ^ 63 - 64), K4.all (2 ^ 61), K4.all (2 ^ 28 - 1)]

def kM29 : MemOp := at_ .r10 0
def kBias (i : Nat) : MemOp := at_ .r10 (if i = 0 then 64 else 32)
def kM28 : MemOp := at_ .r10 128

/-- Where a product's slots are. -/
def PS : Nat := 4480
def sl (j : Nat) : MemOp := at_ .rdi (PS + 32 * j)

/-- The halves of the number whose limb `i` `get` gives the register of, with `ymm15 = 2^29 - 1`: `put` gets each half and the register that
it is in, the first half last. `ymm13`, `ymm14` and what `get` takes are written, `ymm r` and the next two too. -/
def split (r : Nat) (get : Nat → List Instr × Nat) (put : Nat → Nat → List Instr) : List Instr :=
  (List.range 9).flatMap (fun i =>
    let v := (get i).2
    let lo := if i = 0 then 14 else r
    (get i).1 ++ [addM v v (kBias i)] ++ (if i = 0 then [] else [add v v 13]) ++
      [shr 13 v (if i = 8 then 57 else 58), and lo v 15, shr (r + 1) v 29] ++
      (if i = 8 then [ld v kM28, and (r + 1) (r + 1) v] else [and (r + 1) (r + 1) 15]) ++
      (if i = 0 then [] else put (2 * i) lo) ++ put (2 * i + 1) (r + 1)) ++
  add 14 14 13 :: put 0 14

/-- The products of column `k`: of registers and slots, or the square of a slot. -/
def prod (d : Nat) : Option Nat × MemOp → List Instr
  | (some r, m) => [mulM d r m]
  | (none, m) => [ld d m, bin .vpmuludq d d d]

/-- The sum in `ymm d` of twice the products `w` and the products `l`. -/
def col (d t : Nat) (w l : List (Option Nat × MemOp)) : List Instr :=
  let sum (c : Bool) (l : List (Option Nat × MemOp)) := l.zipIdx.flatMap fun (p, n) => if n = 0 ∧ c then prod d p else prod t p ++ [add d d t]
  sum true w ++ (if w.isEmpty then [] else [shl d d 1]) ++ sum w.isEmpty l

/-- Column `k` in `ymm13` into limb `k / 2`, the one before's carry in `ymm15`, with `ymm8 = 2^29 - 1`. -/
def emit (k : Nat) : List Instr :=
  (if k = 0 then [] else [add 13 13 15]) ++ [shr 15 13 (if k = 17 then 28 else 29)] ++
  if k % 2 = 0 then [and (k / 2) 13 8]
  else (if k = 17 then [ld 14 kM28, and 13 13 14] else [and 13 13 8]) ++ [shl 13 13 29, add (k / 2) (k / 2) 13]

/-- The limbs of the 18 columns: `w I f k` and `l I f k` are the products of column `k` of the rows `I`, row `i` in the register `f i`, those that
count twice and the others. The columns of the rows from 4 are in the slots from `o` for a while. -/
def tiles (o : Nat) (w l : List Nat → (Nat → Nat) → Nat → List (Option Nat × MemOp)) : List Instr :=
  let I := (List.range 14).map (· + 4)
  (List.range 18).flatMap (fun k => col 14 15 (w I (· - 4) k) (l I (· - 4) k) ++ [st (sl (o + k)) 14])

/-- The limbs of the columns, whose rows before 4 are in `ymm9`–`ymm12`. -/
def low (o : Nat) (w l : List Nat → (Nat → Nat) → Nat → List (Option Nat × MemOp)) : List Instr :=
  [ld 8 kM29] ++ (List.range 18).flatMap (fun k => col 13 14 (w (List.range 4) (· + 9) k) (l (List.range 4) (· + 9) k) ++
    (if (w (List.range 4) (· + 9) k ++ l (List.range 4) (· + 9) k).isEmpty then [ld 13 (sl (o + k))] else [addM 13 13 (sl (o + k))]) ++ emit k) ++ [add 0 0 15]

/-- `y`'s halves from its limbs, and then `x`'s: the first four and the others, where the columns will be. -/
def mulSplit : List Instr :=
  ld 15 kM29 :: split 10 (fun i => ([ld 9 (sl (18 + i))], 9)) (fun h r => [st (sl h) r]) ++
    split 9 (fun i => ([], i)) (fun h r => [st (sl (if h < 4 then 36 + h else 14 + h)) r])

def mulW (I : List Nat) (f : Nat → Nat) (k : Nat) : List (Option Nat × MemOp) := (I.filter (k < ·)).map fun i => (some (f i), sl (k + 18 - i))
def mulL (I : List Nat) (f : Nat → Nat) (k : Nat) : List (Option Nat × MemOp) := (I.filter (· ≤ k)).map fun i => (some (f i), sl (k - i))

/-- Their product. -/
def mulTiles : List Instr :=
  (List.range 14).map (fun r => ld r (sl (18 + r))) ++ tiles 18 mulW mulL ++ (List.range 4).map (fun i => ld (9 + i) (sl (36 + i))) ++ low 18 mulW mulL

/-- `x`'s halves, and twice those from the tenth. -/
def sqrSplit : List Instr :=
  ld 15 kM29 :: split 9 (fun i => ([], i)) (fun h r => st (sl h) r :: if h < 10 then [] else [shl 11 r 1, st (sl (8 + h)) 11])

/-- The rows are twice the halves. A product of two halves is in the row of the first, and with twice the second if it wraps around. -/
def sqrL (I : List Nat) (f : Nat → Nat) (k : Nat) : List (Option Nat × MemOp) :=
  I.filterMap fun i =>
    let j := (k + 18 - i) % 18
    if i < j then some (some (f i), sl (if i + j < 18 then j else 8 + j))
    else if i = j then some (if 2 * i < 18 then none else some (f i), sl i) else none

/-- Its square. -/
def sqrTiles : List Instr :=
  (List.range 14).flatMap (fun r => [ld r (sl (4 + r)), shl r r 1]) ++ tiles 26 (fun _ _ _ => []) sqrL ++
    (List.range 4).flatMap (fun i => [ld (9 + i) (sl i), shl (9 + i) (9 + i) 1]) ++ low 26 (fun _ _ _ => []) sqrL

end VG.Impl.Fe48.X86_64.P521.Avx2
