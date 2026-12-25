module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Upd
public import VerifiedGarbage.Proof.Divstep52.Asm

/-!
# The P-384 IFMA inversion on x86-64: what the update computes

One lane of the update, as integers (`LIn`): its limbs `x`, the partner
lane's `y`, the modulus's `m`, the low 52 bits `d`, `a` of the matrix's
entries `n = d - 2^52 b1`, `n' = a - 2^52 b2`, and `t`. The sums of the
limbs' products (`LIn.hi`, `LIn.lo`), the carries (`LIn.car`) and the
limbs out (`LIn.out`) are what the code leaves (`hiPart_word`,
`loPart_word`), and the limbs out are `(n X + n' Y + t M) / 2^52`, the top
one biased (`LIn.value`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat)
local notation "word" => VG.Proof.Divstep52.word

/-! ## Words -/

/-- The part of the product of the low 52 bits that `vpmadd52luq` (`h = false`) or `vpmadd52huq` adds. -/
def pp (h : Bool) (a b : BitVec 64) : Int :=
  if h then ((a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) / 2 ^ 52 : Nat) : Int)
  else ((a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) % 2 ^ 52 : Nat) : Int)

theorem word_toNat' (a : Int) : ((word a).toNat : Int) = a % 2 ^ 64 := VG.Proof.Divstep52.word_toNat a

theorem mad52_word (h : Bool) (I : Int) (a b : BitVec 64) : mad52 h (word I) a b = word (I + pp h a b) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨P, hP, hPd⟩ : ∃ P : Nat, (if h then a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) / 2 ^ 52
      else a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) % 2 ^ 52) = P ∧ (P : Int) = pp h a b :=
    ⟨_, rfl, by cases h <;> rfl⟩
  rw [mad52_toNat, hP]
  zify
  rw [word_toNat', ← hPd]
  push_cast
  rw [word_toNat', Int.emod_add_emod]
  norm_num

theorem word_ofNat (x : BitVec 64) : x = word (x.toNat : Int) := (VG.Proof.Divstep52.word_of_toNat x).symm

theorem sub_word (a b : Int) : word a - word b = word (a - b) := VG.Proof.Divstep52.word_sub a b
theorem add_word (a b : Int) : word a + word b = word (a + b) := VG.Proof.Divstep52.word_add a b

theorem hiPart_word (b1 b2 : Bool) (x o d a t m : BitVec 64) :
    hiPart b1 b2 x o d a t m = word (-(if b1 then (x.toNat : Int) else 0) - (if b2 then (o.toNat : Int) else 0) +
      pp true d x + pp true a o + pp true t m) := by
  have e0 : (0 : BitVec 64) = word 0 := rfl
  have h0 : (if b1 then 0 - x else 0) = word (-(if b1 then (x.toNat : Int) else 0)) := by
    cases b1
    · exact e0
    · rw [word_ofNat x, e0, sub_word]; simp [VG.Proof.Divstep52.word_of_toNat]
  have h1 : (if b2 then (if b1 then 0 - x else 0) - o else (if b1 then 0 - x else 0)) =
      word (-(if b1 then (x.toNat : Int) else 0) - (if b2 then (o.toNat : Int) else 0)) := by
    rw [h0]
    cases b2
    · simp
    · rw [word_ofNat o, sub_word]; simp [VG.Proof.Divstep52.word_of_toNat]
  unfold hiPart
  simp only []
  rw [h1, mad52_word, mad52_word, mad52_word]

theorem loPart_word (I C : Int) (d a t y yo m : BitVec 64) :
    loPart (word I) d a t y yo m (word C) = word (I + pp false d y + pp false a yo + pp false t m + C) := by
  unfold loPart
  rw [mad52_word, mad52_word, mad52_word, add_word]

/-! ## One lane, as integers -/

/-- One lane's inputs: its limbs, the partner's, the modulus's, the matrix's entries `d - 2^52 b1`
(diagonal) and `a - 2^52 b2` (across), `t`, and `u = (n + n') / 2 - 2^51`. -/
structure LIn where
  x : Nat → Nat
  y : Nat → Nat
  m : Nat → Nat
  d : Nat
  a : Nat
  t : Nat
  b1 : Bool
  b2 : Bool
  u : Int

namespace LIn

variable (L : LIn)

def bit (b : Bool) : Int := if b then 1 else 0

def hi (j : Nat) : Int :=
  -(bit L.b1 * L.x j) - bit L.b2 * L.y j + ((L.d * L.x j / 2 ^ 52 : Nat) : Int) + ((L.a * L.y j / 2 ^ 52 : Nat) : Int) +
    ((L.t * L.m j / 2 ^ 52 : Nat) : Int)

def lo (j : Nat) : Int :=
  ((L.d * L.x j % 2 ^ 52 : Nat) : Int) + ((L.a * L.y j % 2 ^ 52 : Nat) : Int) + ((L.t * L.m j % 2 ^ 52 : Nat) : Int)

/-- The sum of limb `j`, and the carry into it. -/
def car : Nat → Int
  | 0 => L.lo 0 / 2 ^ 52
  | j + 1 => (L.hi j + L.lo (j + 1) + car j) / 2 ^ 52

def sum (j : Nat) : Int := L.hi j + L.lo (j + 1) + L.car j

/-- The limbs out, the top one `T`. -/
def out (T j : Nat) : Int := if j < T then L.sum j % 2 ^ 52 else L.hi T - L.u + L.car T

/-- `n x_j + n' y_j + t m_j` from the limb's products. -/
theorem lo_hi (j : Nat) :
    L.lo j + 2 ^ 52 * L.hi j = ((L.d : Int) - 2 ^ 52 * bit L.b1) * L.x j + ((L.a : Int) - 2 ^ 52 * bit L.b2) * L.y j +
      (L.t : Int) * L.m j := by
  unfold lo hi
  have e1 := Nat.mod_add_div (L.d * L.x j) (2 ^ 52)
  have e2 := Nat.mod_add_div (L.a * L.y j) (2 ^ 52)
  have e3 := Nat.mod_add_div (L.t * L.m j) (2 ^ 52)
  zify at e1 e2 e3
  push_cast at e1 e2 e3 ⊢
  linear_combination e1 + e2 + e3

/-- The number of `n` limbs of 52 bits. -/
def valN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => valN n f + (2 ^ 52) ^ n * f n

theorem valN_congr {n : Nat} {f g : Nat → Int} (h : ∀ j, j < n → f j = g j) : valN n f = valN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [valN, valN, ih fun j hj => h j (by omega), h n (by omega)]

theorem valN_lin (n : Nat) (a b c : Int) (f g h : Nat → Int) :
    valN n (fun j => a * f j + b * g j + c * h j) = a * valN n f + b * valN n g + c * valN n h := by
  induction n with
  | zero => simp only [valN, mul_zero, add_zero]
  | succ n ih => rw [valN, valN, valN, valN, ih]; ring

theorem valN_add (n : Nat) (f g : Nat → Int) :
    valN n (fun j => f j + g j) = valN n f + valN n g := by
  have := valN_lin n 1 1 0 f g f
  simp only [one_mul, zero_mul, add_zero] at this
  exact this

theorem valN_smul (n : Nat) (a : Int) (f : Nat → Int) : valN n (fun j => a * f j) = a * valN n f := by
  have := valN_lin n a 0 0 f f f
  simp only [zero_mul, add_zero] at this
  exact this

/-- The carries: the limbs below `n` and the carry into `n` hold the products below. -/
theorem chain (hdiv : L.lo 0 % 2 ^ 52 = 0) : ∀ n,
    2 ^ 52 * valN n (fun j => L.sum j % 2 ^ 52) + (2 ^ 52) ^ (n + 1) * L.car n =
      valN (n + 1) L.lo + 2 ^ 52 * valN n L.hi
  | 0 => by
    simp only [valN, car]; have := Int.emod_add_mul_ediv (L.lo 0) (2 ^ 52); omega
  | n + 1 => by
    have ih := chain hdiv n
    have cs : L.sum n = L.sum n % 2 ^ 52 + 2 ^ 52 * L.car (n + 1) := by
      simp only [car]; exact (Int.emod_add_mul_ediv _ _).symm
    have s : L.sum n = L.hi n + L.lo (n + 1) + L.car n := rfl
    have a1 : valN (n + 1) (fun j => L.sum j % 2 ^ 52) =
        valN n (fun j => L.sum j % 2 ^ 52) + (2 ^ 52) ^ n * (L.sum n % 2 ^ 52) := rfl
    have a2 : valN (n + 1 + 1) L.lo = valN (n + 1) L.lo + (2 ^ 52) ^ (n + 1) * L.lo (n + 1) := rfl
    have a3 : valN (n + 1) L.hi = valN n L.hi + (2 ^ 52) ^ n * L.hi n := rfl
    linear_combination 2 ^ 52 * a1 - a2 - 2 ^ 52 * a3 + ih + (2 ^ 52) ^ (n + 1) * s - (2 ^ 52) ^ (n + 1) * cs

/-- The limbs out are `(n X + n' Y + t M) / 2^52` with `X`, `Y` the lanes' numbers (their top
limbs, `T`, biased by `2^51`) and the top limb out biased, if the sum is divisible by `2^52` and
`u = (n + n') / 2 - 2^51`. -/
theorem value (T : Nat) (hdiv : L.lo 0 % 2 ^ 52 = 0)
    (hu : 2 * (L.u + 2 ^ 51) = ((L.d : Int) - 2 ^ 52 * bit L.b1) + ((L.a : Int) - 2 ^ 52 * bit L.b2)) :
    2 ^ 52 * (valN (T + 1) (L.out T) - (2 ^ 52) ^ T * 2 ^ 51) =
      ((L.d : Int) - 2 ^ 52 * bit L.b1) * (valN (T + 1) (fun j => L.x j) - (2 ^ 52) ^ T * 2 ^ 51) +
      ((L.a : Int) - 2 ^ 52 * bit L.b2) * (valN (T + 1) (fun j => L.y j) - (2 ^ 52) ^ T * 2 ^ 51) +
      (L.t : Int) * valN (T + 1) (fun j => L.m j) := by
  have c := L.chain hdiv T
  have e1 : valN T (L.out T) = valN T (fun j => L.sum j % 2 ^ 52) :=
    valN_congr fun j hj => by simp only [out, hj, ↓reduceIte]
  have e2 : L.out T T = L.hi T - L.u + L.car T := by simp only [out, Nat.lt_irrefl, ↓reduceIte]
  have e3 : valN (T + 1) (fun j => L.lo j + 2 ^ 52 * L.hi j) = valN (T + 1) L.lo + 2 ^ 52 * valN (T + 1) L.hi := by
    rw [valN_add, valN_smul]
  have e4 := valN_lin (T + 1) ((L.d : Int) - 2 ^ 52 * bit L.b1) ((L.a : Int) - 2 ^ 52 * bit L.b2) (L.t : Int)
    (fun j => (L.x j : Int)) (fun j => (L.y j : Int)) (fun j => (L.m j : Int))
  have e5 : valN (T + 1) (fun j => L.lo j + 2 ^ 52 * L.hi j) =
      valN (T + 1) (fun j => ((L.d : Int) - 2 ^ 52 * bit L.b1) * L.x j + ((L.a : Int) - 2 ^ 52 * bit L.b2) * L.y j +
        (L.t : Int) * L.m j) := valN_congr fun j _ => L.lo_hi j
  have v1 : valN (T + 1) (L.out T) = valN T (L.out T) + (2 ^ 52) ^ T * L.out T T := rfl
  have v2 : valN (T + 1) L.hi = valN T L.hi + (2 ^ 52) ^ T * L.hi T := rfl
  rw [v1, e1, e2]
  linear_combination c - e3 + e5 + e4 - (2 ^ 52) * v2 - (2 ^ 52) ^ T * 2 ^ 51 * hu

end LIn

/-- The bias of the top of `L` limbs. -/
def Bias (L : Nat) : Int := (2 ^ 52) ^ (L - 1) * 2 ^ 51

end VG.Proof.Weierstrass.X86_64.Inv52
