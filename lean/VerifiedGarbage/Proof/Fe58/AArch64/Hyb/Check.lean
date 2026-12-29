module

public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# A checker for field arithmetic on limbs, in general registers and AdvSIMD

`chk` runs straight-line code on what is known of each word: a polynomial (`P`) of the integers that the code started from,
which the word is mod `2^64`. A product of two words has a low and a high word, `V.l` and `V.h`, of an integer that is known.
The quotients of shifts and the high words get names of their own (`D`), and vanish again where the limbs are summed with
their weights.

What code needs and what it gives are lists of `Sp`: a layout (`Kind`) of an element, or of a product that is not finished, at
a place, with bounds of the limbs. Each stands for an element of the field, and `chk` checks that those of the results are the
polynomials of those at the start that they should be.

A word has a number (its key): below 4096, word `j % 512` of place `j / 512` in memory, from 4096 on a lane of a vector
register, and from 4200 on a general register.
-/

-- separate module: the checker, which the kernel runs, apart from the proof that it is right
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG.AArch64

/-! ## Polynomials -/

/-- A sum of `(a - b) x_i x_j`, for `k = 1024 i + j`, in the order of the `k`. The first name, `x_0`, is 1. -/
inductive P where
  | nil
  | c (k a b : Nat) (t : P)
  deriving DecidableEq, Repr, Inhabited

def P.cons (k a b : Nat) (t : P) : P := bif Nat.beq a b then t else .c k a b t

def P.addGo (f : P → P) (k a b : Nat) (t : P) : P → P
  | .nil => .c k a b t
  | .c k' a' b' t' => bif Nat.blt k k' then .c k a b (f (.c k' a' b' t')) else bif Nat.beq k k' then .cons k (a + a') (b + b') (f t') else
    .c k' a' b' (addGo f k a b t t')

def P.add : P → P → P
  | .nil => fun q => q
  | .c k a b t => addGo (add t) k a b t

/-- Times `m - n`. -/
def P.scl (m n : Nat) : P → P
  | .nil => .nil
  | .c k a b t => .cons k (a * m + b * n) (a * n + b * m) (scl m n t)

def P.sub (p q : P) : P := p.add (q.scl 0 1)

/-- Whether it is a sum of single names, that are below 1024. -/
def P.lin : P → Bool
  | .nil => true
  | .c k _ _ t => Nat.beq (k % 1024) 0 && Nat.blt k 1048576 && t.lin

/-- The term of `x_i x_j`. -/
def mk2 (i j : Nat) : Nat := bif Nat.ble i j then 1024 * j + i else 1024 * i + j

/-- `(a - b) x_i` times a sum of single names. -/
def P.mulT (i a b : Nat) : P → P
  | .nil => .nil
  | .c k a' b' t => .cons (mk2 i (k / 1024)) (a * a' + b * b') (a * b' + b * a') (mulT i a b t)

def P.mul (q : P) : P → P
  | .nil => .nil
  | .c k a b t => (mulT (k / 1024) a b q).add (mul q t)

def P.beq : P → P → Bool
  | .nil, .nil => true
  | .c k a b t, .c k' a' b' t' => Nat.beq k k' && Nat.beq (a + b') (a' + b) && t.beq t'
  | _, _ => false

def P.null : P → Bool
  | .nil => true
  | _ => false

/-- Whether `m` divides every coefficient. -/
def P.dvd (m : Nat) : P → Bool
  | .nil => true
  | .c _ a b t => Nat.beq (a % m) (b % m) && t.dvd m

/-- The coefficients over `m`. -/
def P.div (m : Nat) : P → P
  | .nil => .nil
  | .c k a b t => bif Nat.ble b a then .cons k ((a - b) / m) 0 (t.div m) else .cons k 0 ((b - a) / m) (t.div m)

abbrev P.x (i : Nat) : P := .c (1024 * i) 1 0 .nil
abbrev P.k (n : Nat) : P := .cons 0 n 0 .nil

/-- A polynomial's names all less than `n`. -/
def P.lt (n : Nat) : P → Bool
  | .nil => true
  | .c k _ _ t => Nat.blt (k / 1024) n && Nat.blt (k % 1024) n && t.lt n

/-- The names but 0 moved up by `n`. -/
def up (n i : Nat) : Nat := bif Nat.beq i 0 then 0 else i + n
def P.up (n : Nat) : P → P
  | .nil => .nil
  | .c k a b t => .c (1024 * Hyb.up n (k / 1024) + Hyb.up n (k % 1024)) a b (t.up n)

/-! ## Bounds -/

/-- An integer's bounds: `a - b` below and `c - d` above, or none. -/
inductive I where
  | no
  | i (a b c d : Nat)
  deriving DecidableEq, Repr, Inhabited

def I.add : I → I → I
  | .i a b c d, .i a' b' c' d' => .i (a + a') (b + b') (c + c') (d + d')
  | _, _ => .no
def I.neg : I → I
  | .i a b c d => .i d c b a
  | .no => .no
def I.scl (n : Nat) : I → I
  | .i a b c d => .i (a * n) (b * n) (c * n) (d * n)
  | .no => .no
/-- Within a word. -/
def I.word : I → Bool
  | .i a b c d => Nat.ble b a && Nat.blt c (d + 2 ^ 64)
  | .no => false
/-- Within a word with a sign. -/
def I.sword : I → Bool
  | .i a b c d => Nat.ble b (a + 2 ^ 63) && Nat.blt c (d + 2 ^ 63)
  | .no => false
/-- From `-lo` to `hi`. -/
def I.within (lo hi : Nat) : I → Bool
  | .i a b c d => Nat.ble b (a + lo) && Nat.ble c (d + hi)
  | .no => false
/-- For what is not negative, over `m`. -/
def I.div (m : Nat) : I → I
  | .i a b c d => .i ((a - b) / m) 0 ((c - d) / m) 0
  | .no => .no

/-! ## What is known of a word -/

inductive V where
  | top
  /-- The address `o` bytes into place `r`. -/
  | p (r o : Nat)
  /-- A polynomial's value mod `2^64`. -/
  | w (p : P) (i : I)
  /-- The low word of `s`, whose high part has the name `k`. -/
  | l (k : Nat) (s : P)
  | h (k : Nat) (s : P)
  deriving DecidableEq, Repr, Inhabited

/-- `x_k` is `p / 2^s`, rounded down, within `i`; for an `s` from 1 to 63, `p` is within a word. -/
structure D where
  k : Nat
  s : Nat
  p : P
  i : I
  deriving Repr

inductive Tr where
  | e
  | n (v : V) (l r : Tr)
  deriving Repr, Inhabited

def Tr.get : Tr → Nat → V
  | .e, _ => .top
  | .n v l r, k => bif Nat.beq k 0 then v else bif Nat.beq (k % 2) 0 then r.get (k / 2 - 1) else l.get (k / 2)

def Tr.set : Nat → Tr → Nat → V → Tr
  | 0, t, _, _ => t
  | d + 1, .e, k, x => bif Nat.beq k 0 then .n x .e .e else bif Nat.beq (k % 2) 0 then .n .top .e (Tr.set d .e (k / 2 - 1) x) else .n .top (Tr.set d .e (k / 2) x) .e
  | d + 1, .n v l r, k, x => bif Nat.beq k 0 then .n x l r else bif Nat.beq (k % 2) 0 then .n v l (Tr.set d r (k / 2 - 1) x) else .n v (Tr.set d l (k / 2) x) r

/-- The carry: `s` is the sum of what `k₁` and `k₂` are the high parts of, and `k` is its own. -/
inductive Fl where
  | no
  | cy (k₁ k₂ k : Nat) (s : P)
  deriving Repr, Inhabited

/-- `t` has a value for each word's number, `n` is the next name, `last` the last product with its name. -/
structure En where
  t : Tr
  f : Fl
  n : Nat
  last : Option (Nat × P)
  d : List D
  deriving Repr, Inhabited

/-- What is fixed for a run: the bounds of the first names, and the numbers of words that the code may read and write. -/
structure Cf where
  bd : List (Nat × Nat)
  rd : List (Nat × Nat)
  wr : List (Nat × Nat)

def inR (l : List (Nat × Nat)) (k : Nat) : Bool := l.any fun x => Nat.ble x.1 k && Nat.blt k x.2

def find (k : Nat) : List D → Option D
  | [] => none
  | d :: l => bif Nat.beq d.k k then some d else find k l

/-- The bounds of a name, `(a, b)` for from `-a` to `b`: at the start, or of a name that the code made. -/
def bdOf (cf : Cf) (l : List D) (i : Nat) : Option (Nat × Nat) :=
  bif Nat.blt i cf.bd.length then cf.bd[i]? else
    match find i l with
    | some ⟨_, _, _, .i a b c d⟩ => bif Nat.ble b a then some (0, c - d) else none
    | _ => none

/-- Bounds of a polynomial. -/
def P.ivl (cf : Cf) (l : List D) : P → I
  | .nil => .i 0 0 0 0
  | .c k a b t => bif Nat.beq k 0 then I.add (.i a b a b) (t.ivl cf l) else match bdOf cf l (k / 1024), bdOf cf l (k % 1024), t.ivl cf l with
    | some (u, v), some (u', v'), .i x y z w =>
      bif Nat.ble b a then .i x (y + (a - b) * (u * v' + v * u')) (z + (a - b) * (v * v' + u * u')) w
      else .i x (y + (b - a) * (v * v' + u * u')) (z + (b - a) * (u * v' + v * u')) w
    | _, _, _ => .no

/-- `2^64` and one less, as names that elaboration does not evaluate. -/
@[irreducible] def B64 : Nat := 2 ^ 64
@[irreducible] def M64 : Nat := 2 ^ 64 - 1

/-- What `P.high` makes of a name that is added `m` times and is left out, for one within `i`. -/
def highD (i : I) (m : Nat) (r : P × Nat × Nat) (other : Unit → P × Nat × Nat) : P × Nat × Nat := match i with
  | .i x y z w => bif Nat.ble y x then (r.1, r.2.1, r.2.2 + m * (z - w)) else other ()
  | .no => other ()

/-- `2^64` times a polynomial, with `s` for `2^64 x_k` where `x_k` is the high part of `s`: how much more it can then be than
`2^64` times the polynomial, and how much less. With `f`, only the names that are subtracted are replaced so, and those that are
added, for sums that are not negative, are left out. -/
def P.high (cf : Cf) (f : Bool) (l : List D) : P → P × Nat × Nat
  | .nil => (.nil, 0, 0)
  | .c k a b t =>
    let r := t.high cf f l
    let other := fun (_ : Unit) => (P.add (.c k (a * B64) (b * B64) .nil) r.1, r.2)
    bif Nat.beq (k % 1024) 0 && Nat.ble cf.bd.length (k / 1024) then
      match find (k / 1024) l with
      | some ⟨_, 64, s, _⟩ =>
        bif Nat.blt a b then ((s.scl a b).add r.1, r.2.1, r.2.2 + (b - a) * M64) else
        bif f then highD (s.ivl cf l) (a - b) r other else ((s.scl a b).add r.1, r.2.1 + (a - b) * M64, r.2.2)
      | _ => other ()
    else other ()

/-- Bounds of a polynomial by those of its high words' integers. -/
def rngF (cf : Cf) (f : Bool) (l : List D) (p : P) : I :=
  let q := p.high cf f l
  match q.1.ivl cf l with
  | .i a b c d =>
    let lo := b + q.2.1
    let hi := c + q.2.2
    .i ((a - lo) / 2 ^ 64) ((lo - a) / 2 ^ 64) ((hi - d) / 2 ^ 64) ((d - hi + (2 ^ 64 - 1)) / 2 ^ 64)
  | .no => .no

/-- Bounds of a polynomial, within a word if possible. -/
def rng (cf : Cf) (l : List D) (p : P) (i : I) : I := match i with
  | .no => let i := rngF cf false l p; bif i.word then i else let j := rngF cf true l p; bif j.word then j else i
  | i => i

def V.toW : V → V
  | .l k s => .w (s.add (.c (1024 * k) 0 (2 ^ 64) .nil)) (.i 0 0 (2 ^ 64 - 1) 0)
  | .h k _ => .w (.x k) .no
  | v => v

def vadd (x y : V) : V := match x.toW, y.toW with
  | .w p i, .w q j => .w (p.add q) (i.add j)
  | _, _ => .top
def vsub (x y : V) : V := match x.toW, y.toW with
  | .w p i, .w q j => .w (p.sub q) (i.add j.neg)
  | _, _ => .top
def vscl (n : Nat) (x : V) : V := match x.toW with
  | .w p i => .w (p.scl n 0) (i.scl n)
  | _ => .top

/-- The constant that a word is, as `a - b`. -/
def V.cst : V → Option (Nat × Nat)
  | .w .nil _ => some (0, 0)
  | .w (.c 0 a b .nil) _ => some (a, b)
  | _ => none

/-- The name of `p / 2^s`, for a `p` within a word. -/
def findQ (s : Nat) (p : P) : List D → Option D
  | [] => none
  | d :: l => bif Nat.beq d.s s && d.p.beq p then some d else findQ s p l

def quo (cf : Cf) (s : Nat) (p : P) (i : I) (n : Nat) (l : List D) : Option (D × Nat × List D) :=
  match findQ s p l with
  | some d => some (d, n, l)
  | none =>
    let i := rng cf l p i
    bif i.word then let d : D := ⟨n, s, p, i.div (2 ^ s)⟩; some (d, n + 1, d :: l) else none

/-- A value with the names and their number. -/
abbrev R := V × Nat × List D

/-- `x / 2^s`, for `s` from 1 to 63. -/
def shr (cf : Cf) (s : Nat) (x : V) (n : Nat) (l : List D) : R := match x.toW with
  | .w p i => match (V.w p i).cst with
    | some (a, b) => let c := (a + (2 ^ 64 - b % 2 ^ 64)) % 2 ^ 64 / 2 ^ s; (.w (.k c) (.i c 0 c 0), n, l)
    | none =>
      bif i.word && p.dvd (2 ^ s) then (.w (p.div (2 ^ s)) (i.div (2 ^ s)), n, l) else
      match quo cf s p i n l with
      | some (d, n, l) => (.w (.x d.k) d.i, n, l)
      | none => (.top, n, l)
  | _ => (.top, n, l)

/-- A shift by the constant `y`, to the right if it is negative. -/
def ush (cf : Cf) (x y : V) (n : Nat) (l : List D) : R := match y.cst with
  | some (a, b) =>
    bif Nat.beq a b then (x, n, l) else bif Nat.blt b a then (bif Nat.blt (a - b) 64 then vscl (2 ^ (a - b)) x else .top, n, l) else
    bif Nat.blt (b - a) 64 then shr cf (b - a) x n l else (.top, n, l)
  | none => (.top, n, l)

/-- The low `s` bits. -/
def mskG (cf : Cf) (s : Nat) (x : V) (n : Nat) (l : List D) : R := bif Nat.beq s 0 then (.top, n, l) else
  match x.toW with
  | .w p i => match quo cf s p i n l with
    | some (d, n, l) => (.w (p.add (.c (1024 * d.k) 0 (2 ^ s) .nil)) (.i 0 0 (2 ^ s - 1) 0), n, l)
    | none => (.top, n, l)
  | _ => (.top, n, l)

/-- The low bits, for a mask `y` of 57 or 58. -/
def msk (cf : Cf) (x y : V) : Nat → List D → R :=
  mskG cf (bif y.cst == some (2 ^ 58 - 1, 0) then 58 else bif y.cst == some (2 ^ 57 - 1, 0) then 57 else 0) x

/-- Times 8, for a limb that gets a name. -/
def ren (x : V) (n : Nat) (l : List D) : R := match x with
  | .w p i => match i with
    | .no => (.top, n, l)
    | i => (.w (.c (1024 * n) 8 0 .nil) (i.scl 8), n + 1, ⟨n, 0, p, i⟩ :: l)
  | _ => (.top, n, l)

/-! ## Instructions -/

def rk : Reg → Nat
  | .x0 => 4200 | .x1 => 4201 | .x2 => 4202 | .x3 => 4203 | .x4 => 4204 | .x5 => 4205 | .x6 => 4206 | .x7 => 4207 | .x8 => 4208
  | .x9 => 4209 | .x10 => 4210 | .x11 => 4211 | .x12 => 4212 | .x13 => 4213 | .x14 => 4214 | .x15 => 4215 | .x16 => 4216 | .x17 => 4217
  | .x19 => 4219 | .x20 => 4220 | .x21 => 4221 | .x22 => 4222 | .x23 => 4223 | .x24 => 4224 | .x25 => 4225 | .x26 => 4226 | .x27 => 4227
  | .x28 => 4228 | .x30 => 4230
  | _ => 4299

def vk : VReg → Nat
  | .v0 => 4096 | .v1 => 4098 | .v2 => 4100 | .v3 => 4102 | .v4 => 4104 | .v5 => 4106 | .v6 => 4108 | .v7 => 4110 | .v8 => 4112 | .v9 => 4114
  | .v10 => 4116 | .v11 => 4118 | .v12 => 4120 | .v13 => 4122 | .v14 => 4124 | .v15 => 4126 | .v16 => 4128 | .v17 => 4130 | .v18 => 4132
  | .v19 => 4134 | .v20 => 4136 | .v21 => 4138 | .v22 => 4140 | .v23 => 4142 | .v24 => 4144 | .v25 => 4146 | .v26 => 4148 | .v27 => 4150
  | .v28 => 4152 | .v29 => 4154 | .v30 => 4156 | .v31 => 4158

def En.g (e : En) (r : Reg) : V := bif Nat.beq (rk r) 4299 then .top else e.t.get (rk r)
def En.v (e : En) (r : VReg) (i : Nat) : V := e.t.get (vk r + i)

/-- A word is `x`. -/
def En.put (cf : Cf) (e : En) (k : Nat) (x : V) : Option En := bif inR cf.wr k then some { e with t := e.t.set 14 k x } else none
/-- The lanes of a register are `x` and `y`. -/
def En.put2 (cf : Cf) (e : En) (k k' : Nat) (x y : V) : Option En := (e.put cf k x).bind (·.put cf k' y)

/-- The number of the word `o` bytes from where a register points, and of the next `n` ones. -/
def En.at (e : En) (r : Reg) (o n : Nat) : Option Nat := match e.g r with
  | .p q b => bif Nat.beq (b % 8) 0 && Nat.beq (o % 8) 0 && Nat.ble (b + o + 8 * n) 4096 && Nat.blt q 8 then some (512 * q + (b + o) / 8) else none
  | _ => none

def En.ld (cf : Cf) (e : En) (k : Nat) : Option V := bif inR cf.rd k then some (e.t.get k) else none

def En.res (cf : Cf) (e : En) (k : Nat) (r : R) : Option En := { e with n := r.2.1, d := r.2.2 }.put cf k r.1

/-- An operation on each lane that may name something. -/
def En.res2 (cf : Cf) (e : En) (k : Nat) (f g : Nat → List D → R) : Option En :=
  let x := f e.n e.d
  let y := g x.2.1 x.2.2
  { e with n := y.2.1, d := y.2.2 }.put2 cf k (k + 1) x.1 y.1

def stepV (cf : Cf) (e : En) : VOp → Option En
  | .movi0 d => e.put2 cf (vk d) (vk d + 1) (.w .nil (.i 0 0 0 0)) (.w .nil (.i 0 0 0 0))
  | .dup .d2 d n => e.put2 cf (vk d) (vk d + 1) (e.g n) (e.g n)
  | .ins .d2 d i n => bif Nat.beq i 0 then e.put2 cf (vk d) (vk d + 1) (e.g n) (e.v d 1) else bif Nat.beq i 1 then e.put2 cf (vk d) (vk d + 1) (e.v d 0) (e.g n) else none
  | .logic .orr d n k => bif Nat.beq (vk n) (vk k) then e.put2 cf (vk d) (vk d + 1) (e.v n 0) (e.v n 1) else none
  | .logic .and d n k => e.res2 cf (vk d) (msk cf (e.v n 0) (e.v k 0)) (msk cf (e.v n 1) (e.v k 1))
  | .add .d2 d n k => e.put2 cf (vk d) (vk d + 1) (vadd (e.v n 0) (e.v k 0)) (vadd (e.v n 1) (e.v k 1))
  | .sub .d2 d n k => e.put2 cf (vk d) (vk d + 1) (vsub (e.v n 0) (e.v k 0)) (vsub (e.v n 1) (e.v k 1))
  | .perm .zip1 .d2 d n k => e.put2 cf (vk d) (vk d + 1) (e.v n 0) (e.v k 0)
  | .perm .zip2 .d2 d n k => e.put2 cf (vk d) (vk d + 1) (e.v n 1) (e.v k 1)
  | .ext d n k 8 => e.put2 cf (vk d) (vk d + 1) (e.v n 1) (e.v k 0)
  | .ushl .d2 d n k => e.res2 cf (vk d) (ush cf (e.v n 0) (e.v k 0)) (ush cf (e.v n 1) (e.v k 1))
  | .shift .shl .d2 d n s =>
    bif Nat.beq s 3 then e.res2 cf (vk d) (ren (e.v n 0)) (ren (e.v n 1)) else
    bif Nat.blt s 64 then e.put2 cf (vk d) (vk d + 1) (vscl (2 ^ s) (e.v n 0)) (vscl (2 ^ s) (e.v n 1)) else none
  | .shift .ushr .d2 d n s => bif Nat.ble 1 s && Nat.blt s 64 then e.res2 cf (vk d) (shr cf s (e.v n 0)) (shr cf s (e.v n 1)) else none
  | .shift .usra .d2 d n s => bif Nat.ble 1 s && Nat.blt s 64 then
      let a := e.v d 0
      let b := e.v d 1
      e.res2 cf (vk d) (fun m l => let r := shr cf s (e.v n 0) m l; (vadd a r.1, r.2)) (fun m l => let r := shr cf s (e.v n 1) m l; (vadd b r.1, r.2)) else none
  | _ => none

/-- A product's integer, for factors within bounds. -/
def prod (ok : I → Bool) (x y : V) : Option P := match x, y with
  | .w p i, .w q j => bif ok i && ok j && p.lin && q.lin then some (P.mul p q) else none
  | _, _ => none

def step (cf : Cf) (e : En) : Instr → Option En
  | .vop op => stepV cf e op
  | .mul .x d n k => match prod (fun _ => true) (e.g n) (e.g k) with
    | some s => { e with n := e.n + 1, last := some (e.n, s), d := ⟨e.n, 64, s, .no⟩ :: e.d }.put cf (rk d) (.l e.n s)
    | none => none
  | .umulh d n k => match prod I.word (e.g n) (e.g k), e.last with
    | some s, some (m, s') => bif s.beq s' then e.put cf (rk d) (.h m s') else none
    | _, _ => none
  | .smulh d n k => match prod I.sword (e.g n) (e.g k), e.last with
    | some s, some (m, s') => bif s.beq s' then e.put cf (rk d) (.h m s') else none
    | _, _ => none
  | .adds .x d n k => match e.g n, e.g k with
    | .l k₁ s₁, .l k₂ s₂ =>
      let s := s₁.add s₂
      { e with n := e.n + 1, f := .cy k₁ k₂ e.n s, d := ⟨e.n, 64, s, .no⟩ :: e.d }.put cf (rk d) (.l e.n s)
    | _, _ => none
  | .adc .x d n k => match e.g n, e.g k, e.f with
    | .h k₁ _, .h k₂ _, .cy k₁' k₂' m s => bif Nat.beq k₁ k₁' && Nat.beq k₂ k₂' then e.put cf (rk d) (.h m s) else none
    | _, _, _ => none
  | .add .x d n k => e.put cf (rk d) (vadd (e.g n) (e.g k))
  | .sub .x d n k => e.put cf (rk d) (vsub (e.g n) (e.g k))
  | .addImm .x d n i => bif Nat.blt i 4096 then
      match e.g n with
      | .p r o => e.put cf (rk d) (.p r (o + i))
      | x => bif Nat.beq i 0 then e.put cf (rk d) x else e.put cf (rk d) (vadd x (.w (.k i) (.i i 0 i 0)))
    else none
  | .subImm .x d n i => bif Nat.blt i 4096 then e.put cf (rk d) (vsub (e.g n) (.w (.k i) (.i i 0 i 0))) else none
  | .movz .x d i 0 => e.put cf (rk d) (.w (.k i.toNat) (.i i.toNat 0 i.toNat 0))
  | .movn .x d i 0 => e.put cf (rk d) (.w (.c 0 0 (i.toNat + 1) .nil) (.i 0 (i.toNat + 1) 0 (i.toNat + 1)))
  | .lsl .x d n s => bif Nat.blt s 64 then e.put cf (rk d) (vscl (2 ^ s) (e.g n)) else none
  | .lsr .x d n s => bif Nat.ble 1 s && Nat.blt s 64 then e.res cf (rk d) (shr cf s (e.g n) e.n e.d) else none
  | .ldr .x t n o => (e.at n o 1).bind fun j => (e.ld cf j).bind fun x => e.put cf (rk t) x
  | .str .x t n o => (e.at n o 1).bind fun j => e.put cf j (e.g t)
  | .ldp t t' n o => bif Nat.beq (rk t) (rk t') || Nat.blt 504 o then none else (e.at n o 2).bind fun j => (e.ld cf j).bind fun x => (e.ld cf (j + 1)).bind fun y =>
      e.put2 cf (rk t) (rk t') x y
  | .stp t t' n o => bif Nat.blt 504 o then none else (e.at n o 2).bind fun j => e.put2 cf j (j + 1) (e.g t) (e.g t')
  | .ldrq t n o => bif Nat.beq (o % 16) 0 then (e.at n o 2).bind fun j => (e.ld cf j).bind fun x => (e.ld cf (j + 1)).bind fun y => e.put2 cf (vk t) (vk t + 1) x y else none
  | .strq t n o => bif Nat.beq (o % 16) 0 then (e.at n o 2).bind fun j => e.put2 cf j (j + 1) (e.v t 0) (e.v t 1) else none
  | .ldpq t t' n o => bif Nat.beq (vk t) (vk t') || Nat.blt 1008 o || !Nat.beq (o % 16) 0 then none else (e.at n o 4).bind fun j =>
      (e.ld cf j).bind fun x => (e.ld cf (j + 1)).bind fun y => (e.ld cf (j + 2)).bind fun z => (e.ld cf (j + 3)).bind fun w =>
        (e.put2 cf (vk t) (vk t + 1) x y).bind fun e => e.put2 cf (vk t') (vk t' + 1) z w
  | .stpq t t' n o => bif Nat.blt 1008 o || !Nat.beq (o % 16) 0 then none else (e.at n o 4).bind fun j =>
      (e.put2 cf j (j + 1) (e.v t 0) (e.v t 1)).bind fun e' => e'.put2 cf (j + 2) (j + 3) (e.v t' 0) (e.v t' 1)
  | _ => none

def runC (cf : Cf) : List Instr → En → Option En
  | [], e => some e
  | i :: l, e => match step cf e i with
    | some e => runC cf l e
    | none => none

/-! ## Layouts -/

/-- A word of a layout: a polynomial of the limbs, or the low or the high word of one of the layout's sums. -/
inductive W where
  | w (p : P)
  | l (i : Nat)
  | h (i : Nat)
  deriving Repr, Inhabited

/-- A layout of `n` limbs, the names from 1 on: its words, by their numbers, and the value. -/
structure Kind where
  n : Nat
  s : List P
  ws : List (Nat × W)
  v : P
  deriving Repr, Inhabited

/-- The word of a limb. -/
def lo (i : Nat) : Nat := [6, 0, 1, 7, 2, 3, 8, 4, 5].getD i 0

def sumP (l : List P) : P := l.foldr P.add .nil
def wt (n : Nat) : P := sumP ((List.range 9).map fun i => .c (1024 * (n + i)) (2 ^ (58 * i)) 0 .nil)

/-- A right factor. -/
def kR : Kind := ⟨9, [], (List.range 9).map fun i => (lo i, .w ((P.x (i + 1)).scl 8 0)), wt 1⟩

/-- `t_(l - 8)` of a left factor whose limbs are the names from 1 on, times `m`. -/
def tP (m l : Nat) : P := bif Nat.ble 8 l then .c (1024 * (l - 7)) m 0 .nil else .c (1024 * (l + 2)) (2 * m) 0 .nil
def wP (m l : Nat) : P := ((tP m (l - 3)).add (tP m l)).add (tP m (l + 3))

/-- An element. -/
def kE : Kind := ⟨9, [], kR.ws ++ [(10, .w (tP 8 3)), (11, .w (tP 8 4)), (12, .w (tP 8 6)), (13, .w (tP 8 7)), (24, .w (tP 8 5)),
  (14, .w (wP 8 12)), (15, .w (wP 8 13)), (16, .w (wP 8 9)), (17, .w (wP 8 10)), (18, .w (wP 8 6)), (19, .w (wP 8 7)), (20, .w (wP 8 3)), (21, .w (wP 8 4)),
  (22, .w (wP 8 8)), (23, .w (wP 8 5)), (25, .w (wP 8 11))], wt 1⟩

/-- Limbs as they are, but `m` less. -/
def kF (m : Nat := 0) : Kind := ⟨9, [], (List.range 9).map fun i => (lo i, .w ((P.k m).add (.x (i + 1)))), (sumP ((List.range 9).map fun i => .k (m * 2 ^ (58 * i)))).add (wt 1)⟩

/-- Limbs in their order. -/
def kL : Kind := ⟨9, [], (List.range 9).map fun i => (i, .w (.x (i + 1))), wt 1⟩

/-- A product that is not finished, of the names from 1 on and those from 10 on. -/
def kM : Kind :=
  let b := fun i => P.c (1024 * (10 + i)) 8 0 .nil
  let g := fun k y => match k with | 0 => (b (3 + y)).sub (b (6 + y)) | 1 => (b (6 + y)).sub (b y) | 2 => (b y).sub (b (3 + y)) | _ => b (6 - 3 * (k - 3) + y)
  let t := fun k i => bif Nat.blt k 3 then tP 8 (3 * k + i + 3) else wP 8 (3 * (k - 3) + i + 3)
  ⟨18, (List.range 6).flatMap fun k => (List.range 3).map fun x => sumP ((List.range 3).map fun y => P.mul (t k (x + 2 - y)) (g k y)),
    (List.range 6).flatMap fun k => [(6 * k, .l (3 * k + 1)), (6 * k + 1, .l (3 * k + 2)), (6 * k + 2, .h (3 * k)), (6 * k + 3, .h (3 * k + 1)), (6 * k + 4, .l (3 * k)), (6 * k + 5, .h (3 * k + 2))],
    P.mul (wt 1) (wt 10)⟩

/-- The limb of a lane. -/
def ln (i : Nat) : Nat := [1, 2, 4, 5, 7, 8, 0, 3, 6].getD i 6

/-- A square that is not finished. -/
def kS : Kind := ⟨9, (List.range 9).map fun k => sumP (((List.range 9).filter fun i => Nat.ble i ((k + 9 - i) % 9)).map fun i =>
    let j := (k + 9 - i) % 9
    .c (mk2 (i + 1) (j + 1)) (64 * (bif Nat.beq i j then 1 else 2) * (bif Nat.ble 9 (i + j) then 2 else 1)) 0 .nil),
  (List.range 9).flatMap fun i => [(4 * (i / 2) + i % 2, .l (ln i)), (4 * (i / 2) + 2 + i % 2, .h ((ln i + 8) % 9))], P.mul (wt 1) (wt 1)⟩

/-- The multiple of the prime by `u` times half of a limb's top bit. -/
def bias (u i : Nat) : Nat := bif Nat.beq i 0 then u * 2 ^ 58 - (2 * u + 1) else bif Nat.beq i 8 then (2 * u + 1) * 2 ^ 57 - u else u * (2 ^ 58 - 1)
def kC (u : Nat) : Kind := ⟨0, [], (List.range 9).map fun i => (lo i, .w (.k (bias u i))), sumP ((List.range 9).map fun i => .k (bias u i * 2 ^ (58 * i)))⟩

/-- Constants. -/
def kK (l : List (Nat × Nat)) : Kind := ⟨0, [], l.zipIdx.map fun (x, i) => (i, .w (.cons 0 x.1 x.2 .nil)), .nil⟩

/-- A layout's place, by its first word's number, and its limbs' bounds. -/
structure Sp where
  k : Kind
  at_ : Nat
  bd : List (Nat × Nat)

/-- What a result's limbs are: the words with the numbers `o` less `m`, over `c`, or the limbs of two of the first elements, or none. -/
inductive Hi where
  | w (c : Nat) (m : Nat := 0) (o : Nat → Nat := lo)
  | f (i j : Nat)
  | no

/-- A result: its layout, its limbs, and its value as a polynomial of the first elements, whose names start from 1. -/
structure Out where
  s : Sp
  h : Hi
  e : P

/-- The first name of layout `i`'s limbs, less 1. -/
def base : List Sp → Nat → Nat
  | [], _ | _, 0 => 0
  | s :: l, i + 1 => s.k.n + base l i

def bdsOf (l : List Sp) : List (Nat × Nat) := (0, 1) :: l.flatMap fun s => s.bd

/-- What a layout says of a word, for limbs whose names start after `B` and high parts from `n`. -/
def W.v (cf : Cf) (B n : Nat) (ss : List P) : W → V
  | .w p => let p := p.up B; .w p (p.ivl cf [])
  | .l i => .l (n + i) (ss.getD i .nil)
  | .h i => .h (n + i) (ss.getD i .nil)

/-- A layout's words from a state on. -/
def addSp (cf : Cf) (e : En) (B : Nat) (s : Sp) : En :=
  let ss := s.k.s.map (P.up B)
  { e with d := (ss.zipIdx.map fun (p, i) => (⟨e.n + i, 64, p, .no⟩ : D)).reverse ++ e.d, n := e.n + ss.length,
           t := s.k.ws.foldl (fun t (k, w) => t.set 14 (s.at_ + k) (w.v cf B e.n ss)) e.t }

/-- Names for what they stand for, where that is a sum that got a name. -/
def exp1 (l : List D) (nb : Nat) : P → P
  | .nil => .nil
  | .c k a b t =>
    bif Nat.beq (k % 1024) 0 && Nat.ble nb (k / 1024) then
      match find (k / 1024) l with
      | some ⟨_, 0, p, _⟩ => (p.scl a b).add (exp1 l nb t)
      | _ => P.add (.c k a b .nil) (exp1 l nb t)
    else P.add (.c k a b .nil) (exp1 l nb t)

/-- Whether `subst` multiplies only sums of single names. -/
def P.sq (f : Nat → P) : P → Bool
  | .nil => true
  | .c k _ _ t => (Nat.beq (k % 1024) 0 || (f (k / 1024)).lin && (f (k % 1024)).lin) && t.sq f

/-- A polynomial with other polynomials for the names. -/
def subst (f : Nat → P) : P → P
  | .nil => .nil
  | .c k a b t => P.add (bif Nat.beq (k % 1024) 0 then (f (k / 1024)).scl a b else (P.mul (f (k / 1024)) (f (k % 1024))).scl a b) (subst f t)

abbrev Pr : Nat := 2 ^ 521 - 1

def P.zero (m : Nat) : P → Bool
  | .nil => true
  | .c _ a b t => Nat.beq (a % m) (b % m) && t.zero m

/-- The value at the start of element `i`, for layouts whose names start after `B`. -/
def val : Nat → List Sp → Nat → P
  | _, [], _ => .nil
  | B, s :: _, 0 => s.k.v.up B
  | B, s :: l, i + 1 => val (B + s.k.n) l i
def val0 (l : List Sp) : Nat → P
  | 0 => .k 1
  | i + 1 => val 0 l i

/-- The limbs of a result. -/
def Out.lm (pre : List Sp) (e : En) (o : Out) : Nat → P
  | 0 => .k 1
  | i + 1 => match o.h with
    | .w c m n => match e.t.get (o.s.at_ + n i) with
      | .w p _ => (p.sub (.k m)).div c
      | _ => .nil
    | .f a b => .x (bif Nat.blt i 9 then base pre a + (i + 1) else base pre b + (i - 8))
    | .no => .nil

def ltail : List D → Nat → Nat → Bool
  | [], _, _ => true
  | d :: l, n, n0 => Nat.blt d.k n && Nat.ble n0 d.k && d.p.lt d.k && ltail l d.k n0

/-- Whether a word is one of memory that the code may use, or a lane. -/
def dmB (cf : Cf) (k : Nat) : Bool := bif Nat.blt k 4096 then inR cf.rd k || inR cf.wr k else Nat.blt k 4160

def Out.ok (cf : Cf) (pre : List Sp) (e : En) (o : Out) : Bool :=
  let f := o.lm pre e
  (match o.h with
    | .w c m n => Nat.blt 0 c && Nat.beq o.s.k.n 9 && Nat.beq o.s.bd.length 9 && (o.s.bd.zipIdx.all fun (b, i) => dmB cf (o.s.at_ + n i) && match e.t.get (o.s.at_ + n i) with
      | .w p j => (p.sub (.k m)).dvd c && ((rng cf e.d p j).add (.i 0 m 0 m)).within (b.1 * c) (b.2 * c)
      | _ => false)
    | .f a b => o.s.bd.zipIdx.all fun (x, i) => match cf.bd[(bif Nat.blt i 9 then base pre a + (i + 1) else base pre b + (i - 8))]? with
      | some y => Nat.ble y.1 x.1 && Nat.ble y.2 x.2
      | none => false
    | .no => Nat.beq o.s.k.n 0 && Nat.beq o.s.bd.length 0) &&
  (o.s.k.ws.all fun (k, w) => dmB cf (o.s.at_ + k) && match e.t.get (o.s.at_ + k), w with
    | .w p _, .w q => q.sq f && (p.sub (subst f q)).zero (2 ^ 64)
    | .l _ s, .l i | .h _ s, .h i => match o.s.k.s[i]? with | some q => q.sq f && (s.sub (subst f q)).null | none => false
    | _, _ => false) &&
  o.s.k.v.sq f && o.e.sq (val0 pre) && o.e.lt (pre.length + 1) && ((exp1 e.d cf.bd.length (subst f o.s.k.v)).sub (subst (val0 pre) o.e)).zero Pr

/-- A layout uses only its limbs' names. -/
def Sp.ok (s : Sp) : Bool := Nat.beq s.bd.length s.k.n && s.k.v.lt (s.k.n + 1) && s.k.s.all (·.lt (s.k.n + 1)) && s.k.ws.all fun (k, w) => Nat.blt (s.at_ + k) 4300 && match w with
  | .w p => p.lt (s.k.n + 1)
  | .l i | .h i => Nat.blt i s.k.s.length

/-- What is known at the start, for layouts whose names start after `B`. -/
def addAll (cf : Cf) : Nat → List Sp → En → En
  | _, [], e => e
  | B, s :: l, e => addAll cf (B + s.k.n) l (addSp cf e B s)

/-- The code `c` makes `post` from `pre`, with registers that point to places. -/
def chk (pre : List Sp) (ptr : List (Reg × Nat × Nat)) (rd wr : List (Nat × Nat)) (c : List Instr) (post : List Out) : Bool :=
  let cf : Cf := ⟨bdsOf pre, rd, wr⟩
  let e0 : En := ⟨ptr.foldr (fun (r, q, o) t => t.set 14 (rk r) (.p q o)) .e, .no, cf.bd.length, none, []⟩
  match runC cf c (addAll cf 0 pre e0) with
  | some e => Nat.ble cf.bd.length 1024 && (wr.all fun x => Nat.ble x.2 4299) && pre.all Sp.ok && ltail e.d e.n cf.bd.length && post.all (·.ok cf pre e)
  | none => false

kernel_fn chk

end VG.Proof.Fe58.AArch64.Hyb
