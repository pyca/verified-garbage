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

def out (j : Nat) : Int := if j < 7 then L.sum j % 2 ^ 52 else L.hi 7 - L.u + L.car 7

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

/-- The eight limbs. -/
def val8 (f : Nat → Int) : Int :=
  f 0 + 2 ^ 52 * (f 1 + 2 ^ 52 * (f 2 + 2 ^ 52 * (f 3 + 2 ^ 52 * (f 4 + 2 ^ 52 * (f 5 + 2 ^ 52 * (f 6 +
    2 ^ 52 * f 7))))))

/-- The limbs out are `(n X + n' Y + t M) / 2^52` with `X`, `Y` the lanes' numbers (their top
limbs biased by `2^51`) and the top limb out biased, if the sum is divisible by `2^52` and
`u = (n + n') / 2 - 2^51`. -/
theorem value (hdiv : L.lo 0 % 2 ^ 52 = 0)
    (hu : 2 * (L.u + 2 ^ 51) = ((L.d : Int) - 2 ^ 52 * bit L.b1) + ((L.a : Int) - 2 ^ 52 * bit L.b2)) :
    2 ^ 52 * (val8 L.out - (2 ^ 52) ^ 7 * 2 ^ 51) =
      ((L.d : Int) - 2 ^ 52 * bit L.b1) * (val8 (fun j => L.x j) - (2 ^ 52) ^ 7 * 2 ^ 51) +
      ((L.a : Int) - 2 ^ 52 * bit L.b2) * (val8 (fun j => L.y j) - (2 ^ 52) ^ 7 * 2 ^ 51) +
      (L.t : Int) * val8 (fun j => L.m j) := by
  have c0 : L.lo 0 = 2 ^ 52 * L.car 0 := by
    simp only [car]; have := Int.emod_add_mul_ediv (L.lo 0) (2 ^ 52); omega
  have cs : ∀ j, L.sum j = L.sum j % 2 ^ 52 + 2 ^ 52 * L.car (j + 1) := fun j => by
    simp only [car]; exact (Int.emod_add_mul_ediv _ _).symm
  have o : ∀ j, j < 7 → L.out j = L.sum j % 2 ^ 52 := fun j hj => by simp only [out, hj, ite_true]
  have o7 : L.out 7 = L.hi 7 - L.u + L.car 7 := by simp only [out]; rfl
  have s : ∀ j, L.sum j = L.hi j + L.lo (j + 1) + L.car j := fun _ => rfl
  have l := L.lo_hi
  have cs0 : L.sum 0 = L.sum 0 % 2 ^ 52 + 2 ^ 52 * L.car 1 := cs 0
  have cs1 : L.sum 1 = L.sum 1 % 2 ^ 52 + 2 ^ 52 * L.car 2 := cs 1
  have cs2 : L.sum 2 = L.sum 2 % 2 ^ 52 + 2 ^ 52 * L.car 3 := cs 2
  have cs3 : L.sum 3 = L.sum 3 % 2 ^ 52 + 2 ^ 52 * L.car 4 := cs 3
  have cs4 : L.sum 4 = L.sum 4 % 2 ^ 52 + 2 ^ 52 * L.car 5 := cs 4
  have cs5 : L.sum 5 = L.sum 5 % 2 ^ 52 + 2 ^ 52 * L.car 6 := cs 5
  have cs6 : L.sum 6 = L.sum 6 % 2 ^ 52 + 2 ^ 52 * L.car 7 := cs 6
  have s0 : L.sum 0 = L.hi 0 + L.lo 1 + L.car 0 := s 0
  have s1 : L.sum 1 = L.hi 1 + L.lo 2 + L.car 1 := s 1
  have s2 : L.sum 2 = L.hi 2 + L.lo 3 + L.car 2 := s 2
  have s3 : L.sum 3 = L.hi 3 + L.lo 4 + L.car 3 := s 3
  have s4 : L.sum 4 = L.hi 4 + L.lo 5 + L.car 4 := s 4
  have s5 : L.sum 5 = L.hi 5 + L.lo 6 + L.car 5 := s 5
  have s6 : L.sum 6 = L.hi 6 + L.lo 7 + L.car 6 := s 6
  have l0 := l 0; have l1 := l 1; have l2 := l 2; have l3 := l 3
  have l4 := l 4; have l5 := l 5; have l6 := l 6; have l7 := l 7
  simp only [val8, o 0 (by decide), o 1 (by decide), o 2 (by decide), o 3 (by decide), o 4 (by decide),
    o 5 (by decide), o 6 (by decide), o7]
  have hWB : (2 : Int) ^ 52 = 2 * 2 ^ 51 := by norm_num
  clear o o7 s l cs hdiv
  generalize (2 : Int) ^ 52 = W at *
  generalize (2 : Int) ^ 51 = B at *
  linear_combination (-W) * cs0 - W ^ 2 * cs1 - W ^ 3 * cs2 - W ^ 4 * cs3 - W ^ 5 * cs4 - W ^ 6 * cs5 -
    W ^ 7 * cs6 + W * s0 + W ^ 2 * s1 + W ^ 3 * s2 + W ^ 4 * s3 + W ^ 5 * s4 + W ^ 6 * s5 + W ^ 7 * s6 +
    l0 + W * l1 + W ^ 2 * l2 + W ^ 3 * l3 + W ^ 4 * l4 + W ^ 5 * l5 + W ^ 6 * l6 + W ^ 7 * l7 - c0 -
    W ^ 7 * B * hu - W ^ 7 * (L.u + B) * hWB

end LIn

end VG.Proof.Weierstrass.X86_64.Inv52
