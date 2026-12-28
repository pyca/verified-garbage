module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.AArch64Weave

/-!
# P-521's points on AArch64, word products beside AdvSIMD

The products of 64-bit words of a field product are made in general registers, and all else is done in AdvSIMD: while the
words of one product are multiplied, the vector unit finishes the one before it. It sums that product's columns, adds
multiples of other elements, carries, and writes the operands of the product after the next. So no product uses the one just
before it.

An element is nine limbs of 58 bits, as in `P521.lean`, and is kept times 8, so that a product's columns split at a word's
end: the low word shifted right by 6 and the high word are the limbs' parts. Its limbs are in five vectors, `(1, 2)`,
`(4, 5)`, `(7, 8)`, `(0, 3)` and `(6, -)`.

A product is 54 word products: with the limbs of both factors in three groups of three (by index), it is a Toeplitz matrix of
Toeplitz matrices, and 6 products of a 3 by 3 matrix and a vector do for the outer one. The left factor's sums that they need
are stored with it (`lefts`).
-/

@[expose] public section

namespace VG.Impl.Fe58.AArch64.Hyb

open VG VG.AArch64

/-! ## AdvSIMD code before its registers are chosen -/

/-- An operation on named values. A name from 1000 on is a register. -/
inductive Op where
  | ld (d : Nat) (r : Reg) (o : Nat)
  | st (a : Nat) (r : Reg) (o : Nat)
  | add (d a b : Nat)
  | sub (d a b : Nat)
  | zip1 (d a b : Nat)
  | zip2 (d a b : Nat)
  | ext (d a b : Nat)
  | and (d a b : Nat)
  | ushl (d a b : Nat)
  | shl (d a n : Nat)
  | ushr (d a n : Nat)
  /-- `d = a + b / 2^n`, which takes `a`'s register. -/
  | usra (d a b n : Nat)
  /-- The value into a register of the caller's. -/
  | out (r a : Nat)
  deriving Repr

def Op.srcs : Op → List Nat
  | .ld .. => []
  | .st a .. | .shl _ a _ | .ushr _ a _ | .out _ a => [a]
  | .add _ a b | .sub _ a b | .zip1 _ a b | .zip2 _ a b | .ext _ a b | .and _ a b | .ushl _ a b | .usra _ a b _ => [a, b]

def V (n : Nat) : VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17,
  .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31].getD n .v0

/-- The register of a name. -/
def rg (m : List (Nat × Nat)) (a : Nat) : Nat := if 1000 ≤ a then a - 1000 else (m.lookup a).getD 0

def once : List Nat → List Nat
  | [a, b] => if a = b then [a] else [a, b]
  | l => l

def used (a : Nat) (l : List Op) : Bool := l.any fun o => o.srcs.contains a

/-- The operation, for registers of its sources and one for what it makes. -/
def Op.bin (r : Nat → VReg) (d : VReg) : Op → VOp
  | .add _ a b => .add .d2 d (r a) (r b)
  | .sub _ a b => .sub .d2 d (r a) (r b)
  | .zip1 _ a b => .perm .zip1 .d2 d (r a) (r b)
  | .zip2 _ a b => .perm .zip2 .d2 d (r a) (r b)
  | .ext _ a b => .ext d (r a) (r b) 8
  | .and _ a b => .logic .and d (r a) (r b)
  | .ushl _ a b => .ushl .d2 d (r a) (r b)
  | .shl _ a n => .shift .shl .d2 d (r a) n
  | .ushr _ a n => .shift .ushr .d2 d (r a) n
  | _ => .movi0 d

def Op.dst : Op → Nat
  | .add d .. | .sub d .. | .zip1 d .. | .zip2 d .. | .ext d .. | .and d .. | .ushl d .. | .shl d .. | .ushr d .. => d
  | _ => 0

/-- Registers for the names, each free again after its value's last use. -/
def alloc : List Op → List Nat → List (Nat × Nat) → List Instr
  | [], _, _ => []
  | o :: l, free, m =>
    let r := fun a => V (rg m a)
    let dead := ((once o.srcs).filter fun a => a < 1000 && !used a l).map (rg m)
    let fr := free ++ dead
    match o with
    | .ld d n k => match fr with
      | f :: fr => .ldrq (V f) n k :: alloc l fr ((d, f) :: m)
      | [] => []
    | .st a n k => .strq (r a) n k :: alloc l fr m
    | .out q a => .vop (.logic .orr (V q) (r a) (r a)) :: alloc l fr m
    | .usra d a b n =>
      if a < 1000 && !used a l then .vop (.shift .usra .d2 (r a) (r b) n) :: alloc l (fr.filter (· != rg m a)) ((d, rg m a) :: m)
      else match free with
        | f :: _ => .vop (.logic .orr (V f) (r a) (r a)) :: .vop (.shift .usra .d2 (V f) (r b) n) :: alloc l (fr.filter (· != f)) ((d, f) :: m)
        | [] => []
    | o => match fr with
      | f :: fr => .vop (o.bin r (V f)) :: alloc l fr ((o.dst, f) :: m)
      | [] => []

/-- Loads and stores of neighbours in pairs. -/
def join : List Instr → List Instr
  | .ldrq a n o :: .ldrq b n' o' :: l =>
    if n = n' ∧ o' = o + 16 ∧ o ≤ 1008 ∧ a ≠ b then .ldpq a b n o :: join l else .ldrq a n o :: join (.ldrq b n' o' :: l)
  | .strq a n o :: .strq b n' o' :: l =>
    if n = n' ∧ o' = o + 16 ∧ o ≤ 1008 then .stpq a b n o :: join l else .strq a n o :: join (.strq b n' o' :: l)
  | i :: l => i :: join l
  | [] => []

/-- The registers but `v8`–`v15`, whose low halves a caller keeps, and the constants' `v27`–`v31`. -/
def regs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]

def vec (l : List Op) (free : List Nat := regs) : List Instr := join (alloc l free [])

/-! ## Constants -/

/-- Shifts by `(1, 0)`, `(-6, 0)` and `(-57, -58)`, and masks of 58 bits, and of 58 and 57. -/
abbrev c1 : Nat := 1027
abbrev c6 : Nat := 1028
abbrev c57 : Nat := 1029
abbrev cm : Nat := 1030
abbrev cm8 : Nat := 1031

/-! ## Places in the area

`x0` is the area, and `x24`, `x25` and `x26` are 512, 1024 and 1536 bytes on, so that every place below 2048 is in reach of a
pair's offset. An element is 13 vectors: the five of its limbs (`right` factors have only these), and the left factor's sums. -/

/-- The register and the offset for a place. -/
def at_ (o : Nat) : Reg × Nat :=
  if o < 512 then (.x0, o) else if o < 1024 then (.x24, o - 512) else if o < 1536 then (.x25, o - 1024) else (.x26, o - 1536)

def bases : List Instr := [.addImm .x .x24 .x0 512, .addImm .x .x25 .x0 1024, .addImm .x .x26 .x0 1536]

/-- `U`, and then `D`. -/
def pU : Nat := 0
/-- `V`, and then `L`. -/
def pV : Nat := 80
def pG : Nat := 288
def pN : Nat := 368
/-- Two products. -/
def pB : Nat := 496
def pA : Nat := 784
def pX : Nat := 1152
def pZ : Nat := 1360
/-- A square, and `v` and `G`. -/
def pS : Nat := 1568
def pF : Nat := 1728
/-- Multiples of the prime. -/
def pC : Nat := 1808
/-- What only an addition uses. -/
def pE : Nat := 2048

/-! ## Word products -/

/-- The offset of the pair of limbs that a pair of registers loads: `i`, `j`, offset. -/
def pairsR : List (Nat × Nat × Nat) := [(1, 2, 0), (4, 5, 16), (7, 8, 32), (0, 3, 48)]

def pa (i : Nat) : Reg := [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9].getD i .x1
def pt (i : Nat) : Reg := [.x10, .x11, .x12, .x13, .x14].getD i .x10
def pc (i : Nat) : Reg := [.x15, .x16, .x17, .x19, .x20, .x21].getD i .x15

/-- The nine words of a right factor. -/
def ldR (R : Nat → Reg × Nat) : List Instr :=
  pairsR.map (fun (i, j, o) => .ldp (pa i) (pa j) (R o).1 (R o).2) ++ [.ldr .x (pa 6) (R 64).1 (R 64).2]

/-- `h:l = x y`, or `h:l += x y`. -/
def mulTo (sg : Bool) (l h x y : Reg) : List Instr := [.mul .x l x y, if sg then .smulh h x y else .umulh h x y]
def macTo (sg : Bool) (t0 t1 l h x y : Reg) : List Instr := mulTo sg t0 t1 x y ++ [.adds .x l l t0, .adc .x h h t1]

/-- The words of a left factor after its limbs, by index: `t_l = a_l` for `l` from -5 to 5, twice `a_(l + 9)` below 0, and
`w_l = t_(l - 3) + t_l + t_(l + 3)`. Here `(false, l + 5)` is `t_l`, and `(true, l + 5)` is `w_l`. -/
def offL (w : Bool) (l : Nat) : Nat :=
  (if w then [160, 168, 184, 144, 152, 176, 128, 136, 200, 112, 120] else [80, 88, 192, 96, 104, 48, 0, 8, 56, 16, 24]).getD l 0

/-- Loads of the five words, the neighbours in pairs. -/
def ldL (L : Nat → Reg × Nat) (l : List (Nat × Nat)) : List Instr := match l with
  | (o, i) :: (o', j) :: r =>
    if o' = o + 8 then .ldp (pt i) (pt j) (L o).1 (L o).2 :: ldL L r else .ldr .x (pt i) (L o).1 (L o).2 :: ldL L ((o', j) :: r)
  | [(o, i)] => [.ldr .x (pt i) (L o).1 (L o).2]
  | [] => []

def insBy (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: l => if x.1 ≤ y.1 then x :: y :: l else y :: insBy x l
def sortBy (l : List (Nat × Nat)) : List (Nat × Nat) := l.foldr insBy []

/-- One of the six products of a 3 by 3 matrix and a vector: `k` below 3 has the matrix of `t` and a difference of two groups,
and `k` from 3 on that of `w` and a group. The columns' words go to `48 k` in `O`. -/
def blockP (L O : Nat → Reg × Nat) (t0 t1 : Reg) (k : Nat) : List Instr :=
  let s := k % 3
  let g := if k < 3 then [3, 0, 6].getD k 0 else 6 - 3 * s
  let c := fun x => (pc (2 * x), pc (2 * x + 1))
  ldL L (sortBy ((List.range 5).map fun i => (offL (3 ≤ k) (3 * s + i), i))) ++
  ((List.range 3).flatMap fun y => (List.range 3).flatMap fun x =>
    if y = 0 then mulTo (k < 3) (c x).1 (c x).2 (pt (x + 2 - y)) (pa (g + y)) else macTo (k < 3) t0 t1 (c x).1 (c x).2 (pt (x + 2 - y)) (pa (g + y))) ++
  [.stp (pc 2) (pc 4) (O (48 * k)).1 (O (48 * k)).2, .stp (pc 1) (pc 3) (O (48 * k + 16)).1 (O (48 * k + 16)).2,
    .stp (pc 0) (pc 5) (O (48 * k + 32)).1 (O (48 * k + 32)).2]

/-- The product of the left factor `L` and the right factor `R`, unfinished, into `O`. -/
def mulS (L R O : Nat → Reg × Nat) (t0 t1 : Reg) : List Instr :=
  ldR R ++ [3, 4, 5].flatMap (blockP L O t0 t1) ++
  ((List.range 3).flatMap fun i => [.sub .x t0 (pa i) (pa (3 + i)), .sub .x (pa i) (pa (6 + i)) (pa i), .sub .x (pa (3 + i)) (pa (3 + i)) (pa (6 + i)),
    .addImm .x (pa (6 + i)) t0 0]) ++
  [0, 1, 2].flatMap (blockP L O t0 t1)

def pd (i : Nat) : Reg := [.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17].getD i .x10

/-- The limb whose low part is in a lane, lanes 0 to 9 of five vectors. -/
def lane (i : Nat) : Nat := [1, 2, 4, 5, 7, 8, 0, 3, 6].getD i 6

/-- The square of a right factor, unfinished, into `O`: ten vectors, low words and then the high words that belong to the same
limbs. -/
def sqrS (A O : Nat → Reg × Nat) : List Instr :=
  ldR A ++ (List.range 8).map (fun i => .add .x (pd (i + 1)) (pa (i + 1)) (pa (i + 1))) ++
  (List.range 9).flatMap fun k =>
    let ps := ((List.range 9).map fun i => (i, (k + 9 - i) % 9)).filter fun p => p.1 ≤ p.2
    (match ps.map (fun p => (if 9 ≤ p.1 + p.2 then pd p.1 else pa p.1, if p.1 = p.2 then pa p.2 else pd p.2)) with
      | [] => []
      | p :: ps => mulTo false .x19 .x20 p.1 p.2 ++ ps.flatMap fun p => macTo false .x21 .x22 .x19 .x20 p.1 p.2) ++
    ((List.range 9).filter fun i => lane i == k).map (fun i => .str .x .x19 (O (32 * (i / 2) + 8 * (i % 2))).1 (O (32 * (i / 2) + 8 * (i % 2))).2) ++
    ((List.range 9).filter fun i => (lane i + 8) % 9 == k).map fun i =>
      .str .x .x20 (O (32 * (i / 2) + 16 + 8 * (i % 2))).1 (O (32 * (i / 2) + 16 + 8 * (i % 2))).2

/-! ## Finishing, sums and carries

Each names what it makes from `b` on, its five vectors first. -/

def ldA (p : Nat → Reg × Nat) (d o : Nat) : Op := .ld d (p o).1 (p o).2
def stA (p : Nat → Reg × Nat) (a o : Nat) : Op := .st a (p o).1 (p o).2

/-- The columns of a product at `O`. -/
def finM (b : Nat) (O : Nat → Reg × Nat) : List Op :=
  ([0, 1, 2, 3, 4, 5].flatMap fun k => [.ld (b + 10 + k) (O (48 * k)).1 (O (48 * k)).2, .ld (b + 16 + k) (O (48 * k + 16)).1 (O (48 * k + 16)).2,
    .ld (b + 22 + k) (O (48 * k + 32)).1 (O (48 * k + 32)).2, .usra (b + 30 + k) (b + 16 + k) (b + 10 + k) 6, .ushl (b + 36 + k) (b + 22 + k) c6]) ++
  ([(0, 0, 1), (1, 2, 0), (2, 1, 2)].flatMap fun (g, p, q) => [.sub (b + 42 + g) (b + 30 + p) (b + 30 + q), .add (b + g) (b + 42 + g) (b + 33 + g),
    .sub (b + 45 + g) (b + 36 + p) (b + 36 + q), .add (b + 48 + g) (b + 45 + g) (b + 39 + g)]) ++
  [.zip1 (b + 51) (b + 48) (b + 49), .zip2 (b + 52) (b + 50) (b + 48), .ushl (b + 53) (b + 52) c1, .add (b + 3) (b + 51) (b + 53),
    .ext (b + 54) (b + 49) (b + 49), .add (b + 4) (b + 50) (b + 54)]

/-- The columns of a square at `O`. -/
def finS (b : Nat) (O : Nat → Reg × Nat) : List Op :=
  (List.range 5).flatMap fun n =>
    [.ld (b + 10 + n) (O (32 * n)).1 (O (32 * n)).2, .ld (b + 15 + n) (O (32 * n + 16)).1 (O (32 * n + 16)).2] ++
    (if n = 3 then [.ushl (b + 20) (b + 18) c1] else []) ++ ([.usra (b + n) (if n = 3 then b + 20 else b + 15 + n) (b + 10 + n) 6] : List Op)

/-- Five vectors at a place. -/
def opn (p : Nat → Reg × Nat) (b o : Nat) : List Op := (List.range 5).map fun n => ldA p (b + n) (o + 16 * n)
/-- An element's limbs. -/
def lim (p : Nat → Reg × Nat) (b o : Nat) : List Op := (List.range 5).flatMap fun n => [ldA p (b + 5 + n) (o + 16 * n), .ushr (b + n) (b + 5 + n) 3]
def sto5 (p : Nat → Reg × Nat) (v : Nat → Nat) (o : Nat) : List Op := (List.range 5).map fun n => stA p (v n) (o + 16 * n)

/-- `acc ± c x`, bit by bit of `c`. -/
def addMul (neg : Bool) (x d : Nat) : List Nat → Option Nat → Nat → List Op × Nat
  | [], acc, t => ([], acc.getD t)
  | k :: ks, acc, t =>
    let (sh, y) := if k = 0 then ([], x) else ([.shl (d + t) x k], d + t)
    match acc with
    | none => let r := addMul neg x d ks (some y) (t + 2); (sh ++ r.1, r.2)
    | some a =>
      let r := addMul neg x d ks (some (d + t + 1)) (t + 2)
      (sh ++ (if neg then Op.sub (d + t + 1) a y else .add (d + t + 1) a y) :: r.1, r.2)

/-- The powers of two that a factor is the sum of. -/
def bitsOf (c : Nat) : List Nat := (List.range 6).filter fun k => c.testBit k

/-- Vector `n` of a multiple of the prime. -/
def biasV (p : Nat → Reg × Nat) (d j n : Nat) : Op := ldA p d (pC + 80 * j + 16 * n)

/-- The sum of multiples of elements (whether negative, the factor, and the name) and maybe a multiple `j` of the prime: what
makes each of the five vectors, and its name. -/
def lin (p : Nat → Reg × Nat) (b : Nat) (j : Option Nat) (ts : List (Bool × Nat × Nat)) : List Op × (Nat → Nat) :=
  let one := fun n =>
    let d := b + 24 * n
    let s : List Op × Option Nat := match j with | some j => ([biasV p d j n], some d) | none => ([], none)
    let r := (ts.zipIdx).foldl (fun (acc : List Op × Option Nat) (t, i) =>
      let q := addMul t.1 (t.2.2 + n) (d + 1 + 6 * i) (bitsOf t.2.1) acc.2 0
      (acc.1 ++ q.1, some q.2)) s
    (r.1, r.2.getD 0)
  ((List.range 5).flatMap fun n => (one n).1, fun n => (one n).2)

/-- A carry: each limb's bits from 58 up into the next one, and limb 8's from 57 up into limb 0. -/
def car (b : Nat) (v : Nat → Nat) : List Op :=
  [.zip1 (b + 5) (v 3) (v 0), .ext (b + 6) (v 3) (v 1), .zip1 (b + 7) (v 4) (v 2), .zip2 (b + 8) (v 2) (v 0), .ext (b + 9) (v 1) (v 1),
    .ushl (b + 15) (b + 8) c57] ++
  (List.range 5).flatMap fun n => [.and (b + 10 + n) (v n) (if n = 2 then cm8 else cm),
    if n = 3 then .add (b + 3) (b + 13) (b + 15) else .usra (b + n) (b + 10 + n) (b + 5 + n) 58]

/-- Times 8. -/
def sc8 (b : Nat) (v : Nat → Nat) : List Op := (List.range 5).map fun n => .shl (b + n) (v n) 3

/-- The sums of a left factor after its five vectors `a`, to its place `O`. -/
def lefts (b a : Nat) (O : Nat → Reg × Nat) : List Op :=
  let s := fun x o => Op.st x (O o).1 (O o).2
  [.add b (a + 1) (a + 1), s b 80, .add (b + 1) (a + 2) (a + 2), s (b + 1) 96,
    .add (b + 2) a (a + 1), .add (b + 3) (b + 2) (a + 2), s (b + 3) 112, .add (b + 4) (b + 3) (a + 2), s (b + 4) 128,
    .add (b + 5) (b + 4) (a + 1), s (b + 5) 144, .add (b + 6) (b + 5) a, s (b + 6) 160,
    .ext (b + 7) (a + 3) (a + 3), .add (b + 8) (a + 3) (b + 7), .add (b + 9) (b + 8) (a + 4), .add (b + 10) (b + 9) (a + 4),
    .add (b + 12) (b + 10) (b + 7), .zip1 (b + 13) (b + 10) (b + 12), s (b + 13) 176,
    .add (b + 14) (a + 4) (a + 4), .zip1 (b + 15) (b + 14) (b + 9), s (b + 15) 192]

/-- Five vectors times 8 as a right factor, and as an element. -/
def toR (p : Nat → Reg × Nat) (b : Nat) (v : Nat → Nat) (o : Nat) : List Op := sc8 b v ++ sto5 p (b + ·) o
def toE (p : Nat → Reg × Nat) (b : Nat) (v : Nat → Nat) (o : Nat) : List Op := sc8 b v ++ sto5 p (b + ·) o ++ lefts (b + 5) b fun k => p (o + k)

/-! ## A doubling

The accumulator `(X, Y, Z)`, in Jacobian coordinates, is kept as `3 X`, `N = 2 Y` and `Z`, with `N²` as a square not finished,
and `U`, `V` and `F` with `U V - F + N² = 3 (X² - Z⁴)`, the tangent's numerator. A doubling is then 7 products, none of which
uses the one just before it, and changes the sign of the point:

`L = U V - F + g`, `v = 3 X g`, `D = L² - v`, `3 X' = 3 D + v`, `F' = L D`, `Z' = Z N`, `N' = 2 F' + g²`, `U' = D + N'`,
`V' = D + L - N'` and `g' = N'²`, for `g = N²`. -/

/-- A product's code woven with the code that finishes the one before it. -/
def seg (s : List Instr) (n : List Op) : List Instr := AArch64Weave.weave s (vec n)

def pl (o k : Nat) : Reg × Nat := at_ (o + k)

def dblUV : List Instr := seg (mulS (pl pV) (pl pU) (pl pB) .x22 .x23) <|
  finS 0 (pl pS) ++ car 100 (0 + ·) ++ toR at_ 200 (100 + ·) pG
def dblXg : List Instr := seg (mulS (pl pX) (pl pG) (pl pA) .x22 .x23) <|
  let l := lin at_ 200 (some 2) [(false, 1, 0), (true, 1, 100), (false, 1, 110)]
  finM 0 (pl pB) ++ opn at_ 100 pF ++ lim at_ 110 pG ++ l.1 ++ car 400 l.2 ++ toE at_ 500 (400 + ·) pV
def dblLL : List Instr := seg (sqrS (pl pV) (pl pB)) <| finM 0 (pl pA) ++ sto5 at_ (0 + ·) pS
def dblGG : List Instr := seg (sqrS (pl pG) (pl pA)) <|
  let l := lin at_ 200 (some 2) [(false, 1, 0), (true, 1, 100)]
  finS 0 (pl pB) ++ opn at_ 100 pS ++ l.1 ++ car 400 l.2 ++ toR at_ 500 (400 + ·) pU
def dblLD : List Instr := seg (mulS (pl pV) (pl pU) (pl pB) .x22 .x23) <|
  let l := lin at_ 200 (some 0) [(false, 3, 100), (false, 1, 110)]
  finS 0 (pl pA) ++ sto5 at_ (0 + ·) (pS + 80) ++ lim at_ 100 pU ++ opn at_ 110 pS ++ l.1 ++ car 400 l.2 ++ toE at_ 500 (400 + ·) pX
def dblZN : List Instr := seg (mulS (pl pZ) (pl pN) (pl pA) .x22 .x23) <|
  let l := lin at_ 200 (some 0) [(false, 2, 0), (false, 1, 110)]
  finM 0 (pl pB) ++ sto5 at_ (0 + ·) pF ++ opn at_ 110 (pS + 80) ++ l.1 ++ car 400 l.2 ++ toR at_ 500 (400 + ·) pN
def dblNN : List Instr := seg (sqrS (pl pN) (pl pS)) <|
  let z := lin at_ 200 (some 0) [(false, 1, 0)]
  finM 0 (pl pA) ++ z.1 ++ car 400 z.2 ++ toE at_ 500 (400 + ·) pZ ++
  ((List.range 5).flatMap fun n => let e := 100 + 20 * n
    [ldA at_ e (pN + 16 * n), ldA at_ (e + 1) (pU + 16 * n), .add (e + 2) (e + 1) e, stA at_ (e + 2) (pU + 16 * n), biasV at_ (e + 3) 0 n,
      .usra (e + 4) (e + 3) (e + 1) 3, ldA at_ (e + 5) (pV + 16 * n), .usra (e + 6) (e + 4) (e + 5) 3, .ushr (e + 7) e 3, .sub (e + 8) (e + 6) (e + 7)]) ++
  car 410 (108 + 20 * ·) ++ toE at_ 560 (410 + ·) pV

def dblH : List Instr := dblUV ++ dblXg ++ dblLL ++ dblGG ++ dblLD ++ dblZN ++ dblNN
def dblF : Prog isa := .call "vg_p521_double58" (.block dblH)

/-! ## An addition

Of an affine point `(x, y)`, by a function (`mulF`) that makes a product and finishes the one before it, wherever they are. With
`(X, Y, Z)` for the accumulator less its sign: `a = 3 Z²`, `h = x a - 3 X`, `b = 9 Z³`, `c = 3 h²`, `R = 2 y b + 9 N`, `w = 3 X c`,
`Z' = 6 Z h`, `e = c h`, `X' = R² - 4 e - 8 w`, `q = N e` and `N' = 2 R (4 w - X') + 72 q`: 18 times the usual `Z'`. -/

/-- Places from `x0` alone. -/
def p0 (o : Nat) : Reg × Nat := (.x0, o)
def ptr (r : Reg) (k : Nat) : Reg × Nat := (r, k)

/-- The registers of the function that finishes a product, whose addend is in `v0`–`v4`, and its shift in `v26`. -/
def regsF : List Nat := [5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

/-- The product at `x25` times `2^v26`, and the addend, carried, as an element at `x26`. -/
def finF : List Op :=
  finM 0 (ptr .x25) ++ ((List.range 5).flatMap fun n => [.ushl (70 + n) n 1026, .add (80 + n) (70 + n) (1000 + n)]) ++ car 100 (80 + ·) ++
  sc8 200 (100 + ·) ++ ((List.range 5).map fun n => .st (200 + n) .x26 (16 * n)) ++ lefts 205 200 (ptr .x26)

/-- The product of the elements at `x23` and `x22` into `x24`, and `finF`. -/
def mulFc : List Instr := AArch64Weave.weave (mulS (ptr .x23) (ptr .x22) (ptr .x24) .x22 .x27) (vec finF regsF)
def mulF : Prog isa := .call "vg_p521_mulfin58" (.block mulFc)
def finFn : Prog isa := .call "vg_p521_fin58" (.block (vec finF regsF))

/-- The addend: a sum of multiples of elements and a multiple of the prime, and the shift, 0 or 1. -/
def addend (j : Nat) (ts : List (Bool × Nat × Nat)) (sh : Bool) : List Instr :=
  let l := lin p0 200 (some j) (ts.zipIdx.map fun (t, i) => (t.1, t.2.1, 100 + 10 * i))
  vec ((ts.zipIdx.flatMap fun (t, i) => lim p0 (100 + 10 * i) t.2.2) ++ l.1 ++ (List.range 5).map fun n => .out n (l.2 n)) regsF ++
  [if sh then .vop (.perm .zip1 .d2 .v26 .v27 .v27) else .vop (.movi0 .v26)]

def ptrs (l : List (Reg × Nat)) : List Instr := l.map fun (r, o) => .addImm .x r .x0 o

/-- `L R` into `O`, after `c`, and what was at `I` finished into `T`. -/
def mulP (c : List Instr) (L R O I T : Nat) : Prog isa :=
  .seq (.block (c ++ ptrs [(.x23, L), (.x22, R), (.x24, O), (.x25, I), (.x26, T)])) mulF

/-- The entry's `x` and `y`, in slots 13 and 14, carried, as right factors. -/
def entH : List Instr :=
  let e := fun (l : List Nat) n => l.getD n 0
  .addImm .x .x16 .x0 936 :: vec
    ((List.range 5).map (fun i => .ld i .x16 (16 * i)) ++ [.ext 20 0 1, .ext 21 3 4, .ext 22 1 1, .zip1 23 0 22] ++
      car 100 (e [20, 2, 21, 23, 3]) ++ toR p0 200 (100 + ·) (pE + 208) ++
      [.ld 5 .x16 80, .ld 6 .x16 96, .ld 7 .x16 112, .ld 8 .x16 128, .ext 24 4 6, .ext 25 6 7, .ext 26 7 7] ++
      car 300 (e [5, 25, 8, 24, 26]) ++ toR p0 400 (300 + ·) pG)

/-- Factors of the element at `s`, carried, as a right factor at `d`. -/
def scale (c s d : Nat) : List Instr :=
  let l := lin p0 200 none [(false, c, 0)]
  vec (lim p0 0 s ++ l.1 ++ car 400 l.2 ++ toR p0 500 (400 + ·) d)

/-- The element at `s` as it is, a right factor at `d`. -/
def cpR (s d : Nat) : List Instr := vec (opn p0 0 s ++ sto5 p0 (0 + ·) d)

/-- The square of `N`, and from `X` (as a right factor in its place) and `Z²` (in `V`'s place) what a doubling starts from. -/
def startR : List Instr :=
  seg (sqrS (pl pN) (pl pS)) (((List.range 5).flatMap fun n => let e := 100 + 20 * n
    [ldA at_ e (pX + 16 * n), ldA at_ (e + 1) (pV + 16 * n), .add (e + 2) e (e + 1), stA at_ (e + 2) (pU + 16 * n), .shl (e + 3) e 1, .add (e + 4) e (e + 3),
      .ushr (e + 5) (e + 4) 3, biasV at_ (e + 6) 0 n, .add (e + 7) (e + 6) (e + 5), .ushr (e + 8) (e + 1) 3, .shl (e + 9) (e + 8) 1, .add (e + 10) (e + 9) (e + 8),
      .sub (e + 11) (e + 7) (e + 10)]) ++
    car 700 (111 + 20 * ·) ++ toE at_ 800 (700 + ·) pV ++ car 710 (105 + 20 * ·) ++ toE at_ 830 (710 + ·) pX) ++
  vec (finS 0 (pl pS) ++ sto5 at_ (0 + ·) pF)
def startH : List Instr := bases ++ startR
def startF : Prog isa := .call "vg_p521_start58" (.block startH)

/-- Elements of an addition. -/
def e1 : Nat := pV
def e2 : Nat := pS
def e3 : Nat := pE
def e4 : Nat := pE + 208

/-- Programs in a row. -/
def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [c] => c
  | c :: l => .seq c (seqs l)

/-- The addend's multiple of the prime alone. -/
def add0 (sh : Bool := false) : List Instr := addend 0 [] sh

/-- The affine point in slots 13 and 14 added to the accumulator less its sign. -/
def maddC : Prog isa := seqs [
  mulP (entH ++ scale 3 pZ pU) pZ pU pA pB e3,                                      -- 3 Z²
  .block (add0 ++ ptrs [(.x25, pA), (.x26, e1)]), finFn,                            -- a
  mulP [] e1 e4 pB pA e3,                                                           -- x a
  mulP (addend 1 [(true, 1, pX)] false) e1 pU pA pB e2,                             -- 9 Z³; h
  mulP (h3 ++ add0) e2 e4 pB pA e3,                                                 -- 3 h²; b
  mulP add0 e3 pG pA pB e1,                                                         -- y b; c
  mulP (addend 0 [(false, 9, pN)] true) pX e1 pB pA e4,                             -- 3 X c; R
  mulP add0 e2 pU pA pB e3,                                                         -- 3 Z h; w
  mulP (add0 true) e2 e1 pB pA pZ,                                                  -- c h; Z'
  mulP add0 e4 e4 pA pB e1,                                                         -- R²; e
  mulP (addend 1 [(true, 4, e1), (true, 8, e3)] false) e1 pN pB pA pX,              -- N e; X'
  mulP (diffT ++ add0) e4 pU pA pB e1,                                              -- R (4 w - X'); q
  mulP (scale 4 e1 pU ++ addend 0 [(false, 18, pU)] true) pZ pZ pB pA e3,           -- Z'²; N'
  .block (cpR e3 pN ++ add0 ++ ptrs [(.x25, pB), (.x26, pV)]), finFn, startF]
where
  /-- `3 h`. -/
  h3 : List Instr := let l := lin p0 200 none [(false, 3, 0)]; vec (opn p0 0 e2 ++ l.1 ++ sto5 p0 l.2 e4)
  /-- `4 w - X'`. -/
  diffT : List Instr :=
    let l := lin p0 200 (some 0) [(false, 4, 0), (true, 1, 10)]
    vec (lim p0 0 e3 ++ lim p0 10 pX ++ l.1 ++ car 400 l.2 ++ toR p0 500 (400 + ·) pU)

/-- Where the addition's return address is kept. -/
def pL : Nat := 472

def maddF : Prog isa := .call "vg_p521_add58" (seqs [.block [.str .x .x30 .x0 pL], maddC, .block [.ldr .x .x30 .x0 pL]])

/-! ## The loop -/

/-- The constants' registers, and multiples `k p` for `k` of 4, 14 and 22 units of a limb's top bit. -/
def consts : List Instr :=
  [.movz .x .x1 1 0, .movz .x .x2 0 0, .movn .x .x3 5 0, .movn .x .x4 56 0, .movn .x .x5 57 0, .movn .x .x6 0 0, .lsr .x .x6 .x6 6, .lsr .x .x7 .x6 1] ++
  [(.v27, .x1, .x2), (.v28, .x3, .x2), (.v29, .x4, .x5), (.v30, .x6, .x6), (.v31, .x6, .x7)].flatMap (fun ((v, a, b) : VReg × Reg × Reg) =>
    ([.vop (.ins .d2 v 0 a), .vop (.ins .d2 v 1 b)] : List Instr)) ++
  .addImm .x .x26 .x0 1536 ::
  [(4, 0), (14, 1), (22, 2)].flatMap fun (k, j) =>
    [.movz .x .x1 (BitVec.ofNat 16 k) 0, .lsl .x .x2 .x1 58, .subImm .x .x3 .x2 k, .subImm .x .x4 .x2 (2 * k + 1),
      .movz .x .x5 (BitVec.ofNat 16 (2 * k + 1)) 0, .lsl .x .x5 .x5 57, .subImm .x .x5 .x5 k] ++
    [((.x3, .x3), 0), ((.x3, .x3), 16), ((.x3, .x5), 32), ((.x4, .x3), 48), ((.x3, .x3), 64)].map fun ((a, b), o) =>
      (.stp a b .x26 (pC - 1536 + 80 * j + o) : Instr)

/-- `1`, as a right factor in `V`'s place, and as an element in `Z`'s. -/
def ones : List Instr :=
  [.vop (.movi0 .v0)] ++ (List.range 5).map (fun i => .strq .v0 .x0 (pV + 16 * i)) ++ (List.range 13).map (fun i => .strq .v0 .x0 (pZ + 16 * i)) ++
  [.movz .x .x16 8 0] ++ [pV + 48, pZ + 48, pZ + 176, pZ + 184, pZ + 200].map fun o => .str .x .x16 .x0 o

/-- The accumulator from the affine point in slots 13 and 14. -/
def initH : Prog isa := .seq (.block (entH ++ cpR e4 pX ++ scale 2 pG pN ++ ones)) startF

def pickF : Prog isa := .call "vg_p521_ecdh_digit58" (.block (digit ++ select ++ neg))

/-- 32 times the accumulator less its sign, and the next digit's multiple of `P`. -/
def bodyH : Prog isa := seqs [.block bases, dblF, dblF, dblF, dblF, dblF, pickF, maddF,
  .block [.umov .x T0 .v8 1, .subImm .x T0 T0 1, .vop (.ins .d2 .v8 1 T0)]]

/-- The limbs of the element at `s`, in slot `o`. -/
def outH (s o : Nat) : List Instr :=
  (List.range 9).flatMap fun i => [.ldr .x T0 .x0 (s + [48, 0, 8, 56, 16, 24, 64, 32, 40].getD i 0), .lsr .x T0 T0 3, .str .x T0 .x0 (72 * o + 8 * i)]

/-- `k P` for the scalar in slot 18 and the order in slot 19, or its negative: its `X` as the sum of slots 16 and 17, and of slots
18 and 19 its `Z²`. The count of the digits left and lane 1 of `v30`, the output's address, are public, so they are not kept
in memory: they wait in the high halves of `v8` and `v9`, which no caller keeps. -/
def multH : Prog isa :=
  .seq (.block (digits 18 19 ++ [.umov .x T0 .v30 1, .vop (.ins .d2 .v9 1 T0)] ++ consts ++ cp 35 13 ++ cp 36 14 ++ [.movz .x T0 104 0, .vop (.ins .d2 .v8 1 T0)])) <|
  .seq initH <| .seq (.loop bodyH (.nonzero .x T0)) <|
  .seq (.block ([.umov .x T0 .v9 1, .vop (.ins .d2 .v30 1 T0)] ++ outH pX 4 ++ outH pZ 6 ++ one 5)) <|
  .seq (steps [⟨7, .sc 3 6, none, .no⟩, ⟨4, .sc 3 4, some (.sc 1 5), .no⟩]) (.block (words 4 16 ++ words 7 18))

end VG.Impl.Fe58.AArch64.Hyb
