module

public import VerifiedGarbage.Impl.Fe48.X86_64.Duo
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# Straight-line code on 512-bit vectors of two field elements: a checker

`Impl.Fe48.X86_64.Duo.DI` acts on the quadwords of the registers and of the rows (`MS`, `step`). `symRun` runs a program
on what is known of each quadword (`Q`): bounds, and its value as a sum of multiples of *atoms*, exactly or modulo `p`.
An atom is a quadword some register held at some time, or the low or high part of a product of two of those
(`kv`). Where the program says so (a *cut*), the quadwords an instruction wrote become atoms themselves, and what was
known of them is recorded. `eqChk` then checks that the 11 limbs of an element, in terms of the atoms recorded, make a
given combination of elements and products of elements modulo `p`: the low and the high part of each product of limbs
must come together.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.Duo

open VG.Impl.Fe48.X86_64.Duo

/-! ## The machine -/

/-- The quadwords of the registers and of the rows. -/
structure MS where
  r : Nat → Nat → BitVec 64
  m : Nat → Nat → BitVec 64

/-- Whether quadword `j` is written under the mask. -/
def isM (odd : Bool) (j : Nat) : Bool := (j % 2 == 1) == odd

/-- The low or the high 52 bits of a product of the low 52 bits, added. -/
def maddQ (hi : Bool) (d a b : BitVec 64) : BitVec 64 :=
  d + BitVec.ofNat 64 (if hi then a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) / 2 ^ 52
    else a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) % 2 ^ 52)

/-- The register an instruction writes (none for `st`). -/
def dst : DI → Nat
  | .mov d .. | .zero d | .add d .. | .sub d .. | .addM _ d .. | .subM _ d .. | .blend _ d .. | .perm d .. | .perm2 d ..
  | .align d .. | .andor d .. | .madd _ d .. | .shl d .. | .shr d .. | .shlv d .. | .shrv d .. | .ldc d .. | .addc d ..
  | .andc d .. | .ld d .. | .bc2 d .. | .bc1 d .. => d
  | .st .. => 32

/-- Quadword `j` of what it writes there, with the constant vectors `C`. -/
def val (C : Nat → Nat → BitVec 64) (s : MS) (i : DI) (j : Nat) : BitVec 64 :=
  match i with
  | .mov _ a => s.r a j
  | .zero _ => 0
  | .add _ a b => s.r a j + s.r b j
  | .sub _ a b => s.r a j - s.r b j
  | .addM o d a b => if isM o j then s.r a j + s.r b j else s.r d j
  | .subM o d a b => if isM o j then s.r a j - s.r b j else s.r d j
  | .blend o _ a b => if isM o j then s.r b j else s.r a j
  | .perm _ a n => s.r a (4 * (j / 4) + n / 4 ^ (j % 4) % 4)
  | .perm2 d a b => if (s.r d j).toNat % 16 < 8 then s.r a ((s.r d j).toNat % 16) else s.r b ((s.r d j).toNat % 16 - 8)
  | .align _ a b n => if j + n < 8 then s.r b (j + n) else s.r a (j + n - 8)
  | .andor d a b => (s.r d j &&& s.r a j) ||| s.r b j
  | .madd h d a b => maddQ h (s.r d j) (s.r a j) (s.r b j)
  | .shl _ a n => s.r a j <<< n
  | .shr _ a n => s.r a j >>> n
  | .shlv _ a b => s.r a j <<< (s.r b j).toNat
  | .shrv _ a b => s.r a j >>> (s.r b j).toNat
  | .ldc _ c => C c j
  | .addc _ a c => s.r a j + C c j
  | .andc _ a c => s.r a j &&& C c j
  | .st .. => 0
  | .ld _ r => s.m r j
  | .bc2 _ r l => s.m r (2 * l + j % 2)
  | .bc1 _ r q => s.m r q

/-- `f` with the value `v` at `i`. -/
def upd (f : Nat → Nat → BitVec 64) (i : Nat) (v : Nat → BitVec 64) : Nat → Nat → BitVec 64 := fun k => if k = i then v else f k

/-- One instruction. -/
def step (C : Nat → Nat → BitVec 64) (s : MS) : DI → MS
  | .st r a => { s with m := upd s.m r (s.r a) }
  | i => { s with r := upd s.r (dst i) (val C s i) }

/-- The state after the first `k + 1` instructions of a program. -/
def trace (C : Nat → Nat → BitVec 64) : MS → List DI → Nat → MS
  | s, [], _ => s
  | s, i :: _, 0 => step C s i
  | s, i :: is, k + 1 => trace C (step C s i) is k

/-- A program. -/
def run (C : Nat → Nat → BitVec 64) (s : MS) (is : List DI) : MS := is.foldl (step C) s

/-! ## Sums of atoms -/

/-- The number of the atom whose value is 1. -/
def one : Nat := 1048575

/-- The key of the product of the atoms `i` and `j`: whole for `n = 0`, else its low `n` bits, or what is above them
if `h` is 1. -/
def key (i j n h : Nat) : Nat := bif Nat.ble j i then 128 * (1048576 * i + j) + 2 * n + h else 128 * (1048576 * j + i) + 2 * n + h

/-- An atom's value. -/
def av (A : Nat → Nat) (i : Nat) : Nat := if i = one then 1 else A i

/-- The product of a key's atoms, by the key without its low seven bits. -/
def pv (A : Nat → Nat) (q : Nat) : Nat := av A (q / 1048576) * av A (q % 1048576)

/-- The value of a key. -/
def kv (A : Nat → Nat) (k : Nat) : Nat :=
  if k % 128 / 2 = 0 then pv A (k / 128)
  else if k % 2 = 1 then pv A (k / 128) / 2 ^ (k % 128 / 2) else pv A (k / 128) % 2 ^ (k % 128 / 2)

/-- The value of a sum of multiples. -/
def ev (A : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (k, c) :: t => c * kv A k + ev A t

/-- The sum of two sums, sorted if they are. -/
def merge : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, f, g => f ++ g
  | _ + 1, [], g => g
  | _ + 1, f, [] => f
  | n + 1, (k, c) :: f, (l, d) :: g =>
    bif Nat.beq k l then (k, c + d) :: merge n f g
    else bif Nat.ble k l then (k, c) :: merge n f ((l, d) :: g) else (l, d) :: merge n ((k, c) :: f) g

/-- Every coefficient by `f`. -/
def mapC (f : Nat → Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k, c) :: t => (k, f c) :: mapC f t

theorem ev_append (A : Nat → Nat) (f g : List (Nat × Nat)) : ev A (f ++ g) = ev A f + ev A g := by
  induction f with
  | nil => simp [ev]
  | cons a t ih => obtain ⟨k, c⟩ := a; simp only [List.cons_append, ev, ih, Nat.add_assoc]

theorem ev_merge (A : Nat → Nat) (n : Nat) (f g : List (Nat × Nat)) : ev A (merge n f g) = ev A f + ev A g := by
  induction n generalizing f g with
  | zero => exact ev_append A f g
  | succ n ih =>
    match f, g with
    | [], g => simp [merge, ev]
    | (k, c) :: f, [] => simp [merge, ev]
    | (k, c) :: f, (l, d) :: g =>
      simp only [merge]
      cases h : Nat.beq k l
      · cases h' : Nat.ble k l <;> simp only [Bool.cond_true, Bool.cond_false, ev, ih] <;> omega
      · have := Nat.eq_of_beq_eq_true h; subst this
        simp only [Bool.cond_true, ev, ih, Nat.add_mul]; omega

theorem ev_mul (A : Nat → Nat) (m : Nat) (f : List (Nat × Nat)) : ev A (mapC (fun c => m * c) f) = m * ev A f := by
  induction f with
  | nil => simp [mapC, ev]
  | cons a t ih => obtain ⟨k, c⟩ := a; simp only [mapC, ev, ih, Nat.mul_add, Nat.mul_assoc]

/-- Minus a coefficient, modulo `p`. -/
def neg (p c : Nat) : Nat := p - c % p

theorem ev_neg (A : Nat → Nat) {p : Nat} (hp : 0 < p) (f : List (Nat × Nat)) :
    (ev A (mapC (neg p) f) + ev A f) % p = 0 := by
  induction f with
  | nil => simp [mapC, ev]
  | cons a t ih =>
    obtain ⟨k, c⟩ := a
    simp only [mapC, ev]
    have e : neg p c * kv A k + c * kv A k = p * ((1 + c / p) * kv A k) := by
      rw [← Nat.add_mul, ← Nat.mul_assoc]
      congr 1
      have h1 := Nat.mod_lt c hp
      have h2 := Nat.div_add_mod c p
      simp only [neg, Nat.mul_add, Nat.mul_one]; omega
    rw [show neg p c * kv A k + ev A (mapC (neg p) t) + (c * kv A k + ev A t) =
      (neg p c * kv A k + c * kv A k) + (ev A (mapC (neg p) t) + ev A t) by omega, e, Nat.mul_add_mod, ih]

/-! ## What is known of a quadword -/

/-- Nothing, or bounds and a sum of atoms, which is its value (`ex`) or its value modulo `p`. -/
inductive Q
  | top
  | sv (lo hi : Nat) (ex : Bool) (f : List (Nat × Nat))

/-- It holds. -/
def Good (p : Nat) (A : Nat → Nat) : Q → Nat → Prop
  | .top, _ => True
  | .sv lo hi ex f, v => lo ≤ v ∧ v ≤ hi ∧ (ex = true → v = ev A f) ∧ v % p = ev A f % p

/-- A constant. -/
def Q.c (c : Nat) : Q := .sv c c true (bif Nat.beq c 0 then [] else [(key one one 0 0, c)])

def Q.add : Q → Q → Q
  | .sv l h e f, .sv l' h' e' f' =>
    bif Nat.ble (h + h' + 1) 18446744073709551616 then .sv (l + l') (h + h') (e && e') (merge 1000 f f') else .top
  | _, _ => .top

def Q.sub (p : Nat) : Q → Q → Q
  | .sv l h _ f, .sv l' h' _ f' => bif Nat.ble h' l then .sv (l - h') (h - l') false (merge 1000 f (mapC (neg p) f')) else .top
  | _, _ => .top

def Q.shl (n : Nat) : Q → Q
  | .sv l h e f =>
    bif Nat.beq n 0 then .sv l h e f
    else bif Nat.ble (h * 2 ^ n + 1) 18446744073709551616 then .sv (l * 2 ^ n) (h * 2 ^ n) e (mapC (fun c => 2 ^ n * c) f) else .top
  | .top => .top

/-- The only term of a sum, a multiple of an atom: the atom and the multiplier. -/
def mono : List (Nat × Nat) → Option (Nat × Nat)
  | [(k, c)] => bif Nat.beq k (key (k / 134217728) one 0 0) && Nat.ble (k / 134217728) one then some (k / 134217728, c)
      else bif Nat.beq k (key (k / 128 % 1048576) one 0 0) then some (k / 128 % 1048576, c) else none
  | _ => none

def divs (m : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (_, c) :: t => bif Nat.beq (c % m) 0 then divs m t else false

def Q.shr (n : Nat) : Q → Q
  | .sv l h e f =>
    bif Nat.beq n 0 then .sv l h e f
    else bif !e then .top
    else bif divs (2 ^ n) f then .sv (l / 2 ^ n) (h / 2 ^ n) true (mapC (fun c => c / 2 ^ n) f)
    else match mono f with
      | some (i, m) => bif Nat.beq m 1 && Nat.ble n 63 then .sv (l / 2 ^ n) (h / 2 ^ n) true [(key i one n 1, 1)] else .top
      | none => .top
  | .top => .top

/-- The value of a constant. -/
def Q.cst : Q → Option Nat
  | .sv l h _ _ => bif Nat.beq l h then some l else none
  | .top => none

/-- The low bits of an atom: `x &&& m` for `m = 2 ^ n - 1`; with `n`. -/
def Q.low (x : Q) (m : Q) : Option (Nat × Q) :=
  match m.cst with
  | none => none
  | some m =>
    let n := Nat.log2 (m + 1)
    bif Nat.beq (2 ^ n) (m + 1) && (Nat.ble 1 n && Nat.ble n 63) then
      match x with
      | .sv _ _ true f => match mono f with
        | some (i, c) => bif Nat.beq c 1 then some (n, .sv 0 m true [(key i one n 0, 1)]) else none
        | none => none
      | _ => none
    else none

/-- `x &&& m ||| c`. -/
def Q.andor (m x c : Q) : Q :=
  match x.low m, c.cst with
  | some (n, y), some c => bif Nat.beq (c % 2 ^ n) 0 then y.add (Q.c c) else .top
  | _, _ => .top

/-- `x` and a term, `c` times the key `k`, which is at most `hi`. The terms of such a sum are not sorted: the products an
element's limbs are made of go to `mulChk`, which needs no order, and sorting them as they are added took most of the
time. -/
def Q.cons (hi k c : Nat) : Q → Q
  | .sv l h e f => bif Nat.ble (h + hi + 1) 18446744073709551616 then .sv l (h + hi) e ((k, c) :: f) else .top
  | .top => .top

/-- An accumulator and half a product of multiples (by powers of two) of atoms. -/
def Q.madd (hi : Bool) : Q → Q → Q → Q
  | d, .sv _ h true f, .sv _ h' true f' =>
    match mono f, mono f' with
    | some (i, c), some (j, c') =>
      let m := c * c'
      let s := Nat.log2 m
      bif Nat.beq (2 ^ s) m && Nat.ble s 8 && Nat.ble h 4503599627370495 && Nat.ble h' 4503599627370495 then
        bif hi then d.cons (h * h' / 4503599627370496) (key i j (52 - s) 1) 1
        else d.cons 4503599627370495 (key i j (52 - s) 0) m
      else .top
    | _, _ => .top
  | _, _, _ => .top

/-- Entry `n` of a list, or `d`. -/
def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth d l n

/-- The quadwords known, of the registers and of the rows. -/
structure SS where
  r : List (List Q)
  m : List (List Q)

def SS.q (l : List (List Q)) (a j : Nat) : Q := nth .top (nth [] l a) j

def l8 (f : Nat → Q) : List Q := [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7]

/-- Quadword `j` of what an instruction writes. -/
def symVal (p : Nat) (C : List (List Nat)) (s : SS) (i : DI) (j : Nat) : Q :=
  let R := SS.q s.r
  match i with
  | .mov _ a => R a j
  | .zero _ => .c 0
  | .add _ a b => (R a j).add (R b j)
  | .sub _ a b => (R a j).sub p (R b j)
  | .addM o d a b => bif isM o j then (R a j).add (R b j) else R d j
  | .subM o d a b => bif isM o j then (R a j).sub p (R b j) else R d j
  | .blend o _ a b => bif isM o j then R b j else R a j
  | .perm _ a n => R a (4 * (j / 4) + n / 4 ^ (j % 4) % 4)
  | .perm2 d a b => match (R d j).cst with
    | some x => bif Nat.ble (x % 16 + 1) 8 then R a (x % 16) else R b (x % 16 - 8)
    | none => .top
  | .align _ a b n => bif Nat.ble (j + n + 1) 8 then R b (j + n) else R a (j + n - 8)
  | .andor d a b => (R d j).andor (R a j) (R b j)
  | .madd h d a b => (R d j).madd h (R a j) (R b j)
  | .shl _ a n => (R a j).shl n
  | .shr _ a n => (R a j).shr n
  | .shlv _ a b => match (R b j).cst with
    | some n => (R a j).shl n
    | none => .top
  | .shrv _ a b => match (R b j).cst with
    | some n => (R a j).shr n
    | none => .top
  | .ldc _ c => .c (nth 0 (nth [] C c) j)
  | .addc _ a c => (R a j).add (.c (nth 0 (nth [] C c) j))
  | .andc _ a c => match (R a j).low (.c (nth 0 (nth [] C c) j)) with
    | some (_, y) => y
    | none => .top
  | .st .. => .top
  | .ld _ r => SS.q s.m r j
  | .bc2 _ r l => SS.q s.m r (2 * l + j % 2)
  | .bc1 _ r q => SS.q s.m r q

/-- The quadwords of a `madd`, and of an `add`, along the registers. -/
def maddV (hi : Bool) : List Q → List Q → List Q → List Q
  | [], _, _ => []
  | d :: D, A, B => match A with
    | [] => []
    | a :: A => match B with
      | [] => []
      | b :: B => d.madd hi a b :: maddV hi D A B

def addV : List Q → List Q → List Q
  | [], _ => []
  | a :: A, B => match B with
    | [] => []
    | b :: B => a.add b :: addV A B

/-- What an instruction writes: `symVal`'s quadwords, those of the most frequent instructions without looking each one up. -/
def symVec (p : Nat) (C : List (List Nat)) (s : SS) (i : DI) : List Q :=
  match i with
  | .madd h d a b => maddV h (nth [] s.r d) (nth [] s.r a) (nth [] s.r b)
  | .add _ a b => addV (nth [] s.r a) (nth [] s.r b)
  | i => l8 (symVal p C s i)

/-- An atom's quadword. -/
def atomQ (a : Nat) : Q → Q
  | .sv l h _ _ => .sv l h true [(key a one 0 0, 1)]
  | .top => .top

/-- Quadwords as atoms, from number `a` on. -/
def atoms (a : Nat) : List Q → List Q
  | [] => []
  | x :: l => atomQ a x :: atoms (a + 1) l

/-- What was known of the quadwords cut, by the number of the first. -/
abbrev Defs := List (Nat × List Q)

/-- One instruction at time `t`, with a cut after it. -/
def symStep (p : Nat) (C : List (List Nat)) (t : Nat) (s : SS) (D : Defs) (i : DI × Bool) : SS × Defs :=
  match i.1 with
  | .st r a => ({ s with m := s.m.set r (nth [] s.r a) }, D)
  | j =>
    let v := symVec p C s j
    bif i.2 then ({ s with r := s.r.set (dst j) (atoms (256 * t + 8 * dst j) v) }, (256 * t + 8 * dst j, v) :: D)
    else ({ s with r := s.r.set (dst j) v }, D)

def symRun (p : Nat) (C : List (List Nat)) : Nat → SS → Defs → List (DI × Bool) → SS × Defs
  | _, s, D, [] => (s, D)
  | t, s, D, i :: is => match symStep p C t s D i with
    | (s', D') => symRun p C (t + 1) s' D' is

/-- A quadword within bounds, if there are any. -/
def bdQ : Option (Nat × Nat) → Q
  | none => .top
  | some b => .sv b.1 b.2 true []

/-- Registers or rows of which the quadwords with bounds are known, as the atoms from number `a` on. -/
def start (a : Nat) : List (List (Option (Nat × Nat))) → List (List Q)
  | [] => []
  | l :: L => atoms a (l.map bdQ) :: start (a + 8) L

/-! ## Elements -/

/-- An element of 11 limbs. For `e` below 2 it is in every second quadword of three registers, from the numbers of their
first quadwords' atoms: the limb of place `4 v + l` is quadword `2 l + e` of register `v`. For the other `e`, it is in
quadword `e - 2` of 11 rows, limb by limb, from the number `b0` of the first row's first quadword's atom: the limb of
place `i` is limb `8 (10 - i)` mod 11. -/
structure El where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  e : Nat
  deriving DecidableEq

/-- Its atoms, place by place. -/
def El.at (x : El) : List Nat :=
  bif Nat.ble 2 x.e then [3, 6, 9, 1, 4, 7, 10, 2, 5, 8, 0].map fun r => x.b0 + 8 * r + (x.e - 2) else
  [x.b0 + x.e, x.b0 + 2 + x.e, x.b0 + 4 + x.e, x.b0 + 6 + x.e, x.b1 + x.e, x.b1 + 2 + x.e, x.b1 + 4 + x.e,
    x.b1 + 6 + x.e, x.b2 + x.e, x.b2 + 2 + x.e, x.b2 + 4 + x.e]

theorem El.at_len (x : El) : x.at.length = 11 := by
  unfold El.at
  cases Nat.ble 2 x.e <;> rfl

/-- The multiples of the atoms `l` by the powers of two `W`. -/
def lin : List Nat → List Nat → List (Nat × Nat)
  | w :: W, a :: l => merge 12 [(key a one 0 0, 2 ^ w)] (lin W l)
  | _, _ => []

/-- The element's value: its limbs at the powers of two `W`. -/
def El.val (W : List Nat) (A : Nat → Nat) (x : El) : Nat := ev A (lin W x.at)

/-- `2 ^ w` times the atom `a`, times the multiples of the atoms `l`. -/
def row (w a : Nat) : List Nat → List Nat → List (Nat × Nat)
  | w' :: W, b :: l => merge 12 [(key a b 0 0, 2 ^ (w + w'))] (row w a W l)
  | _, _ => []

/-- The product of two elements. -/
def prods (V : List Nat) (m : List Nat) : List Nat → List Nat → List (Nat × Nat)
  | w :: W, a :: l => merge 1000 (row w a V m) (prods V m W l)
  | _, _ => []

/-- A term of what an element should be, added or subtracted: an element, a product of two, `n` in each limb,
or the number `n`. -/
inductive ETm
  | el (sub : Bool) (x : El)
  | mul (sub : Bool) (x y : El)
  | all (sub : Bool) (n : Nat)
  | num (sub : Bool) (n : Nat)

/-- The powers of two `W` added up. -/
def sumW : List Nat → Nat
  | [] => 0
  | w :: W => 2 ^ w + sumW W

def ETm.sub : ETm → Bool
  | .el s _ | .mul s _ _ | .all s _ | .num s _ => s

def ETm.form (W : List Nat) : ETm → List (Nat × Nat)
  | .el _ x => lin W x.at
  | .mul _ x y => prods W y.at W x.at
  | .all _ n => [(key one one 0 0, n * sumW W)]
  | .num _ n => [(key one one 0 0, n)]

/-- What was recorded of the atoms from `b` on. -/
def findB (b : Nat) : Defs → List Q
  | [] => []
  | (b', l) :: D => bif Nat.beq b' b then l else findB b D

/-- What was recorded of the atom `a`. -/
def find (a : Nat) (D : Defs) : Q := bif Nat.ble (a + 1) one then nth .top (findB (a / 8 * 8) D) (a % 8) else .top

/-- The element of the atoms `l`, in terms of what was recorded of them. -/
def forms (D : Defs) : List Nat → List Nat → Option (List (Nat × Nat))
  | w :: W, a :: l =>
    match find a D, forms D W l with
    | .sv _ _ _ f, some g => some (merge 1000 (mapC (fun c => 2 ^ w * c) f) g)
    | _, _ => none
  | _, _ => some []

/-- Minus the terms, added. -/
def tms (p : Nat) (W : List Nat) : List ETm → List (Nat × Nat)
  | [] => []
  | t :: l => merge 1000 (bif t.sub then t.form W else mapC (neg p) (t.form W)) (tms p W l)

/-- Whether a sum is zero modulo `p` whatever the atoms are: `c` times the product `q` is left from before. A low part
of a product of atoms must come with its high part. -/
def zchk (p : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | _, c, [] => Nat.beq (c % p) 0
  | q, c, (k, d) :: t =>
    bif Nat.beq (k / 128) q || Nat.beq (c % p) 0 then
      let c := bif Nat.beq (k / 128) q then c else 0
      bif Nat.beq (k % 128 / 2) 0 then zchk p (k / 128) (c + d) t
      else match t with
        | [] => false
        | (l, d') :: t =>
          bif Nat.beq (k % 2) 0 && Nat.beq l (k + 1) && Nat.beq (d' % p) (d * 2 ^ (k % 128 / 2) % p) then
            zchk p (k / 128) (c + d) t
          else false
    else false

/-- Whether the element `x` is the sum of the terms `l` modulo `p`, by what was recorded. -/
def eqChk (p : Nat) (W : List Nat) (D : Defs) (e : El × List ETm) : Bool :=
  match forms D W e.1.at with
  | some f => zchk p 0 0 (merge 1000 f (tms p W e.2))
  | none => false

/-! ## Products of elements

A product of two elements has 121 products of limbs, 66 for a square, each in a low and a high part, and an element that
should be one has a term for each. `mulChk` adds the terms up in one number `N`, a digit in base `B` for each part of each
product in base `B`, where a table by the atom's number modulo 309 says which: so it takes each term once, in any order. The digits
of `N` are then compared with the products' multiples. The digit above them all adds up all coefficients, so that no digit
carries. -/

/-- The products of `x`'s limbs and `y`'s, in order: the exponent of each one's multiple, and its key without its low bit
and the number of bits of its low part. A limb is an exponent and an atom. `d` is added to the exponents. -/
def slRow (d w a : Nat) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], r => r
  | (w', b) :: l, r => (w + w' + d, key a b 0 0 / 2) :: slRow d w a l r

def slMul (y : List (Nat × Nat)) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (w, a) :: l => slRow 0 w a y (slMul y l)

/-- The same for `x * x`: its squares, and twice the other products. -/
def slSq : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (w, a) :: l => slRow 0 w a [(w, a)] (slRow 1 w a l (slSq l))

/-- The low parts have the numbers of bits that `S` gives, two bits of it a product, from 49 on. -/
def slN : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | S, (t, k) :: l => (t, k + (49 + S % 4)) :: slN (S / 4) l

/-- A limb into a list of them by descending atoms. -/
def insD (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: l => bif Nat.ble y.2 x.2 then x :: y :: l else y :: insD x l

def sortD : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: l => insD x (sortD l)

/-- The keys in one number. -/
def pkS : List (Nat × Nat) → Nat
  | [] => 0
  | (_, k) :: l => k + 1 + 281474976710656 * pkS l

/-- A table by the atoms' numbers modulo 309 (no two limbs of a product that is
checked agree modulo it): `s`, `s + st`, … with steps that shrink by `d`. -/
def tabS (d : Nat) : Nat → Nat → List (Nat × Nat) → Nat
  | _, _, [] => 0
  | s, st, (_, a) :: l => s * 2 ^ (8 * (a % 309)) + tabS d (s + st) (st - d) l

/-- The terms of `f` as digits: product `s` of the keys `P` has the digits `2 s` and `2 s + 1`, a constant the digit `n`,
and the coefficients are added up above it. A term that is no product's adds more than coefficients may. -/
def mulAcc (B T T' P n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (k, c) :: f =>
    (fun s =>
      bif Nat.beq (P / 2 ^ (48 * s) % 281474976710656) (k / 2 + 1) then c * (B ^ (n + 1) + B ^ (2 * s + k % 2))
      else bif Nat.beq k (key one one 0 0) then c * (B ^ (n + 1) + B ^ n)
      else B ^ (n + 1) * B)
      (T / 2 ^ (8 * (k / 134217728 % 309)) % 256 + T' / 2 ^ (8 * (k / 128 % 1048576 % 309)) % 256) + mulAcc B T T' P n f

/-- The element of the atoms `l`, in terms of what was recorded of them. -/
def mulSum (B T T' P n : Nat) (D : Defs) : List Nat → List Nat → Nat
  | w :: W, a :: l => 2 ^ w * (match find a D with | .sv _ _ _ f => mulAcc B T T' P n f | .top => B ^ (n + 1) * B) +
      mulSum B T T' P n D W l
  | _, _ => 0

/-- Whether the digits of `N` are the multiples of the products `l`, and the rest is `-r`, modulo `p`. -/
def digs (B p r : Nat) : List (Nat × Nat) → Nat → Bool
  | [], N => Nat.beq ((N + r) % p) 0
  | (t, k) :: l, N =>
    bif Nat.beq (N % B % p) (2 ^ t % p) && Nat.beq (N / B % B % p) (2 ^ (t + k % 64) % p) then digs B p r l (N / B / B)
    else false

/-- Whether the element of the atoms `a` and `r` are the sum of the products `sl` modulo `p`. -/
def mulChk (B p r T T' : Nat) (W : List Nat) (D : Defs) (sl : List (Nat × Nat)) (a : List Nat) : Bool :=
  (fun n => (fun N => Nat.ble (N / B ^ (n + 1) + 1) B && digs B p r sl (N % B ^ (n + 1))) (mulSum B T T' (pkS sl) n D W a))
    (2 * sl.length)

/-- What the terms add up to, subtracted, if they are constants. -/
def csts (p : Nat) (W : List Nat) : List ETm → Option Nat
  | [] => some 0
  | t :: l => match csts p W l with
    | none => none
    | some r => match t with
      | .all s n => some ((bif s then n * sumW W else neg p (n * sumW W)) + r)
      | .num s n => some ((bif s then n else neg p n) + r)
      | _ => none

/-- `eqChk`, or for a product of elements and constants `mulChk`, with `slN`'s number `S`, or one of `S'` for a square. -/
def eqnChk (S : Nat) (S' : List Nat) (p : Nat) (W : List Nat) (D : Defs) (e : El × List ETm) : Bool :=
  match e.2 with
  | .mul false x y :: l => match csts p W l with
    | some r =>
      bif Nat.beq x.b0 y.b0 && Nat.beq x.b1 y.b1 && Nat.beq x.b2 y.b2 && Nat.beq x.e y.e then
        (fun x => (fun T T' sl => S'.any fun S => mulChk (2 ^ 640) p r T T' W D (slN S sl) e.1.at)
          (tabS 1 0 10 x) (tabS 0 0 1 x) (slSq x)) (sortD (W.zip x.at))
      else
        (fun x y => (fun T => mulChk (2 ^ 640) p r T T W D (slN S (slMul y x)) e.1.at) (tabS 0 0 11 x + tabS 0 0 1 y))
          (W.zip x.at) (W.zip y.at)
    | none => false
  | _ => eqChk p W D e

/-- What a program is to leave in quadword `j` of register `r` (or of row `r`): the atom `a`, from `lo` to `hi`. -/
structure QOut where
  row : Bool
  r : Nat
  j : Nat
  lo : Nat
  hi : Nat
  a : Nat

def outOk (S : SS) (o : QOut) : Bool :=
  match nth .top (nth [] (bif o.row then S.m else S.r) o.r) o.j with
  | .sv lo hi _ [(k, c)] =>
    Nat.ble o.lo lo && Nat.ble hi o.hi && Nat.beq k (key o.a one 0 0) && Nat.beq c 1 && Nat.ble (o.a + 1) one &&
      Nat.ble (o.j + 1) 8
  | _ => false

/-- The atoms of a term's elements are below `one`. -/
def ETm.ok : ETm → Bool
  | .mul _ x y => x.at.all (fun b => decide (b < one)) && y.at.all fun b => decide (b < one)
  | .el .. | .all .. | .num .. => true

/-- What a program with the constants `K`, its cuts, and bounds of the registers and rows before it gives: the equations
`eqs`, and `outs`. `S` and `S'` are `eqnChk`'s. -/
def runChk (S : Nat) (S' : List Nat) (p : Nat) (K : List (List Nat)) (W : List Nat) (R M : List (List (Option (Nat × Nat)))) (is : List (DI × Bool))
    (eqs : List (El × List ETm)) (outs : List QOut) : Bool :=
  match symRun p K 1 ⟨start 0 R, start 524288 M⟩ [] is with
  | (s, D) => eqs.all (fun e => eqnChk S S' p W D e && e.2.all ETm.ok) && outs.all (outOk s)

kernel_fn runChk

end VG.Proof.Fe48.X86_64.Duo
