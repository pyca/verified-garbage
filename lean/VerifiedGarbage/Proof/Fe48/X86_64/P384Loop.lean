module

public import VerifiedGarbage.Proof.Fe48.X86_64.Fld
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Code
public import VerifiedGarbage.Spec.P384
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Window
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddState
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddWin
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Proof.Weierstrass.PointContract
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep

/-!
# P-384 on x86-64 with AVX512_IFMA: the blocks' checks, and points
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P384
open VG.Spec.P384 (p)

/-- The constants at `r10`. -/
def kwLit : List Nat := [4611756387171549184, 4611756387171549184, 4611756387171549184, 4611756387171549184, 4611686018427371520, 4611686018427371520, 4611686018427371520, 4611686018427371520, 4611615649683177472, 4611615649683177472, 4611615649683177472, 4611615649683177472, 281474976710655, 281474976710655, 281474976710655, 281474976710655, 18446744073709551615, 18446744073709551615, 0, 0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 0, 0, 18446744073709551615, 0]

theorem kwLit_eq : kwLit = kwords := by decide +kernel

/-- The slots are from `2240` of the working space, the first, which the blocks only read, before `2496`, and the products' own from `3264`. -/
def par : Par := ⟨.r10, kwLit, fun _ => 0, 3296, 2496, 0⟩

theorem fld : FldOk par p 8 3264 carI car2I sqrI mulI :=
  ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The blocks between the products -/

def loadO : List Out := [
  ⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩]⟩, ⟨0, 3, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨0, 1, false⟩]⟩,
  ⟨110, 3, [⟨1, 1, false⟩]⟩, ⟨118, 0, [⟨2, 1, false⟩]⟩, ⟨118, 1, [⟨3, 1, false⟩]⟩, ⟨118, 2, [⟨4, 1, false⟩]⟩,
  ⟨118, 3, [⟨5, 1, false⟩]⟩]

def dbl1O : List Out := [
  ⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨4, 1, true⟩]⟩,
  ⟨0, 3, [⟨3, 1, false⟩, ⟨1, 1, true⟩, ⟨5, 1, true⟩]⟩, ⟨126, 0, [⟨0, 1, false⟩]⟩,
  ⟨110, 3, [⟨3, 1, false⟩, ⟨1, 1, true⟩, ⟨5, 1, true⟩]⟩, ⟨118, 0, [⟨6, 1, false⟩]⟩, ⟨118, 2, [⟨8, 1, false⟩]⟩]

def dbl2O : List Out := [
  ⟨0, 0, [⟨2, 6, false⟩, ⟨7, 6, true⟩, ⟨1, 6, true⟩, ⟨4, 1, true⟩, ⟨6, 1, false⟩]⟩,
  ⟨0, 1, [⟨2, 6, false⟩, ⟨7, 6, true⟩, ⟨1, 6, true⟩, ⟨4, 1, true⟩]⟩,
  ⟨0, 2, [⟨2, 4, false⟩, ⟨7, 4, true⟩, ⟨1, 4, true⟩, ⟨4, 1, true⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨110, 2, [⟨2, 4, false⟩, ⟨7, 4, true⟩, ⟨1, 4, true⟩, ⟨4, 1, true⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩,
  ⟨126, 0, [⟨1, 8, false⟩, ⟨4, 1, false⟩]⟩, ⟨126, 1, [⟨1, 8, false⟩, ⟨4, 1, false⟩]⟩, ⟨126, 2, [⟨1, 8, false⟩, ⟨4, 1, false⟩]⟩,
  ⟨126, 3, [⟨1, 8, false⟩, ⟨4, 1, false⟩, ⟨5, 1, true⟩]⟩]

def dbl3O : List Out := [
  ⟨0, 0, [⟨2, 6, false⟩, ⟨3, 6, true⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨7, 1, true⟩]⟩,
  ⟨0, 2, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨8, 1, true⟩]⟩, ⟨0, 3, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨9, 1, true⟩]⟩,
  ⟨110, 2, [⟨4, 1, false⟩]⟩, ⟨110, 3, [⟨5, 1, false⟩]⟩, ⟨118, 0, [⟨2, 6, false⟩, ⟨3, 6, true⟩]⟩,
  ⟨118, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨7, 1, true⟩]⟩, ⟨118, 2, [⟨2, 1, false⟩]⟩,
  ⟨118, 3, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨9, 1, true⟩]⟩]

def add1O : List Out := [
  ⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩, ⟨3, 1, true⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩, ⟨4, 1, true⟩]⟩, ⟨0, 3, []⟩,
  ⟨8, 0, [⟨6, 1, false⟩]⟩, ⟨8, 1, [⟨7, 1, false⟩]⟩, ⟨8, 2, [⟨8, 1, false⟩]⟩, ⟨8, 3, [⟨9, 1, false⟩]⟩, ⟨110, 2, [⟨0, 1, false⟩]⟩,
  ⟨118, 1, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨1, 1, false⟩]⟩, ⟨126, 1, [⟨5, 1, false⟩, ⟨3, 1, true⟩]⟩]

def add2O : List Out := [
  ⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨4, 2, false⟩, ⟨0, 2, false⟩]⟩, ⟨0, 2, [⟨7, 1, false⟩]⟩,
  ⟨0, 3, [⟨4, 2, false⟩, ⟨0, 2, false⟩]⟩, ⟨8, 0, [⟨6, 1, false⟩]⟩, ⟨8, 1, [⟨4, 2, false⟩, ⟨0, 2, false⟩]⟩,
  ⟨8, 2, [⟨4, 2, false⟩, ⟨0, 2, false⟩]⟩, ⟨8, 3, [⟨4, 2, false⟩, ⟨0, 2, false⟩]⟩, ⟨110, 2, [⟨4, 1, false⟩]⟩,
  ⟨118, 1, [⟨5, 1, false⟩]⟩, ⟨126, 1, [⟨4, 1, false⟩, ⟨0, 1, false⟩]⟩]

def add3O : List Out := [
  ⟨0, 0, [⟨0, 2, false⟩, ⟨5, 1, true⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, true⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩]⟩,
  ⟨8, 0, [⟨0, 2, false⟩, ⟨5, 1, true⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨1, 1, false⟩]⟩, ⟨8, 3, [⟨2, 1, false⟩]⟩,
  ⟨118, 1, [⟨5, 1, false⟩]⟩, ⟨126, 0, [⟨0, 2, false⟩, ⟨5, 1, true⟩]⟩, ⟨126, 3, [⟨2, 1, false⟩]⟩]

def add4O : List Out := [
  ⟨0, 0, [⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨4, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨2, 2, true⟩, ⟨3, 1, true⟩]⟩,
  ⟨0, 3, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨2, 2, true⟩]⟩, ⟨8, 0, [⟨2, 3, false⟩, ⟨0, 1, true⟩, ⟨1, 1, false⟩]⟩,
  ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨2, 2, true⟩, ⟨3, 1, false⟩]⟩,
  ⟨8, 3, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨2, 2, true⟩]⟩, ⟨110, 2, [⟨0, 1, true⟩, ⟨1, 1, false⟩, ⟨2, 2, false⟩]⟩,
  ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨126, 3, [⟨6, 1, false⟩]⟩]

def add5O : List Out := [
  ⟨0, 0, [⟨2, 6, false⟩]⟩, ⟨0, 1, [⟨0, 2, false⟩, ⟨1, 2, true⟩]⟩, ⟨0, 2, [⟨0, 2, false⟩, ⟨1, 2, true⟩]⟩,
  ⟨0, 3, [⟨0, 2, false⟩, ⟨1, 2, true⟩, ⟨6, 1, false⟩]⟩, ⟨110, 2, [⟨4, 1, false⟩]⟩, ⟨110, 3, [⟨5, 1, false⟩]⟩,
  ⟨118, 0, [⟨2, 6, false⟩]⟩, ⟨118, 1, [⟨0, 2, false⟩, ⟨1, 2, true⟩]⟩, ⟨118, 2, [⟨3, 1, false⟩]⟩,
  ⟨118, 3, [⟨0, 2, false⟩, ⟨1, 2, true⟩, ⟨6, 1, false⟩]⟩]

/-- The accumulator: in the registers as a doubling takes it, and in its slots. -/
def accK : List Ent := [⟨0, 0, 12⟩, ⟨0, 1, 11⟩, ⟨0, 2, 11⟩, ⟨0, 3, 14⟩, ⟨110, 2, 13⟩, ⟨110, 3, 1⟩, ⟨118, 0, 12⟩, ⟨118, 1, 11⟩, ⟨118, 2, 1⟩, ⟨118, 3, 14⟩]

/-- The accumulator in its slots between additions. -/
def accS : List Ent := [⟨110, 2, 4⟩, ⟨110, 3, 1⟩, ⟨118, 0, 12⟩, ⟨118, 1, 4⟩, ⟨118, 2, 1⟩, ⟨118, 3, 5⟩]
/-- After an addition. -/
def accA : List Ent := [⟨0, 0, 12⟩, ⟨0, 1, 11⟩, ⟨0, 2, 11⟩, ⟨0, 3, 14⟩] ++ accS

def base : Nat := 2240

def K1 : List Ent := outK (one4 ++ accK.drop 4) dbl1O
def K2 : List Ent := outK (one4 ++ K1.drop 4) dbl2O

theorem dbl1_chk : linChk par 8 (one4 ++ accK.drop 4) dbl1O (dbl1 base) = some () := by decide +kernel
theorem dbl2_chk : linChk par 8 (one4 ++ K1.drop 4) dbl2O (dbl2 base) = some () := by decide +kernel
theorem dbl3_chk : linChk par 8 (one4 ++ K2.drop 4) dbl3O (dbl3 base) = some () := by decide +kernel

/-- An entry is in lanes 0 and 1 of its slot, zeros in the others. -/
def entK : List Ent := accK.drop 4 ++ [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩, ⟨102, 3, 1⟩]

def A1 : List Ent := outK entK add1O
def A2 : List Ent := outK (one4 ++ A1.drop 8) add2O
def A3 : List Ent := outK (one4 ++ A2.drop 8) add3O
def A4 : List Ent := outK (one4 ++ A3.drop 8) add4O

theorem add1_chk : linChk par 8 entK add1O (add1 base) = some () := by decide +kernel
theorem add2_chk : linChk par 8 (one4 ++ A1.drop 8) add2O (add2 base) = some () := by decide +kernel
theorem add3_chk : linChk par 8 (one4 ++ A2.drop 8) add3O (add3 base) = some () := by decide +kernel
theorem add4_chk : linChk par 8 (one4 ++ A3.drop 8) add4O (add4 base) = some () := by decide +kernel
theorem add5_chk : linChk par 8 (one4 ++ A4.drop 8) add5O (add5 base) = some () := by decide +kernel
theorem load_chk : linChk par 8 accS loadO (load base) = some () := by decide +kernel

/-! ## Points -/

section
variable {m : Nat} [NeZero m]

/-- The elements of the accumulator of the point `(X, Y, Z)`. -/
def accX (X Y Z : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 | 6 => 6 * (X * X - Z * Z * (Z * Z))
  | 1 | 2 | 7 => 2 * Y
  | 3 | 9 => 2 * Y + Z
  | 4 => -X
  | 5 => Z * Z
  | _ => X * X

/-- The elements after four squares, and after four products. -/
def sq4 (x : Nat → Fin m) (i : Nat) : Fin m := if i < 4 then x i * x i else x (i - 4 + 4)
def ml4 (x : Nat → Fin m) (i : Nat) : Fin m := if i < 4 then x i * x (4 + i) else x (i - 4 + 8)

theorem fin1 : Fin.ofNat m 1 = 1 := rfl
theorem fin2 : Fin.ofNat m 2 = 2 := rfl
theorem fin3 : Fin.ofNat m 3 = 3 := rfl
theorem fin4 : Fin.ofNat m 4 = 4 := rfl
theorem fin6 : Fin.ofNat m 6 = 6 := rfl
theorem fin8 : Fin.ofNat m 8 = 8 := rfl

/-- The doubling. -/
theorem dblX (X Y Z X' Y' Z' : Fin m) (h1 : X' = 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y)
    (h2 : Y' = 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y) (h3 : Z' = 4 * Y * Z) :
    ∀ i < 10, outX (sq4 (outX (sq4 (outX (sq4 (accX X Y Z)) dbl1O)) dbl2O)) dbl3O i = accX X' Y' Z' i := by
  intro i hi
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [outX, dbl3O, dbl2O, dbl1O, evF, sq4, List.getD_cons_zero, List.getD_cons_succ, accX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin4, fin6, fin8]
    generalize 6 * (X * X - Z * Z * (Z * Z)) = N at *
    grind -lia

/-- The addition of `(x, y)`: the elements of an entry after the accumulator's. -/
def addX (X Y Z x y : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => -X
  | 1 => Z * Z
  | 2 => 6 * (X * X - Z * Z * (Z * Z))
  | 3 => 2 * Y
  | 4 => X * X
  | 5 => 2 * Y + Z
  | 6 => x
  | 7 => y
  | _ => 0

theorem addX_ok (X Y Z x y X' Y' Z' h r : Fin m) (hh : h = x * (Z * Z) - X) (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y)
    (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h) (h2 : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) :
    ∀ i < 10, outX (ml4 (outX (ml4 (outX (ml4 (outX (ml4 (outX (addX X Y Z x y) add1O)) add2O)) add3O)) add4O)) add5O i = accX X' Y' Z' i := by
  intro i hi
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have e1 : 0 - 2 * Y + (2 * Y + Z) = Z := by grind -lia
  have e2 : Z * Z * x + -X = h := by subst hh; grind -lia
  have e3 : 2 * (Z * Z * x) + 2 * -X = 2 * h := by subst hh; grind -lia
  have e4 : 0 - 2 * Y + 2 * (Z * y * (Z * Z)) = r := by subst hr; grind -lia
  clear hh hr
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [outX, add1O, add2O, add3O, add4O, add5O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, accX, addX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, fin6, Fin.zero_add, Fin.one_mul, e1, e2, e3, e4]
    clear e1 e2 e3 e4
    subst h1 h2 h3
    grind -lia

end

theorem bd_le {u u' D : Nat} (h : u ≤ u') {v : Int} (hv : -(u * D : Nat) ≤ v ∧ v ≤ (u * D : Nat)) : -(u' * D : Nat) ≤ v ∧ v ≤ (u' * D : Nat) := by
  have := Nat.mul_le_mul_right D h
  omega

/-- Larger bounds, and equal elements. -/
theorem holds_le {m : Nat} [NeZero m] {al n : Nat} {s : State} {K K' : List Ent} {x y : Nat → Fin m} (h : Holds al n s K x)
    (hK : K'.length ≤ K.length ∧ ∀ i < K'.length, (K.getD i .zero).b = (K'.getD i .zero).b ∧ (K.getD i .zero).k = (K'.getD i .zero).k ∧
      (K.getD i .zero).u ≤ (K'.getD i .zero).u) (hx : ∀ i < K'.length, x i = y i) : Holds al n s K' y := by
  intro i hi
  have h' := h i (Nat.lt_of_lt_of_le hi hK.1)
  obtain ⟨e1, e2, e3⟩ := hK.2 i hi
  rw [hx i hi] at h'
  generalize K.getD i .zero = a at *
  generalize K'.getD i .zero = b at *
  obtain ⟨b1, k1, u1⟩ := a
  obtain ⟨b2, k2, u2⟩ := b
  obtain rfl : b1 = b2 := e1
  obtain rfl : k1 = k2 := e2
  exact ⟨fun j hj => bd_le (D := 2 ^ 57) e3 (h'.bd j hj), h'.val⟩

/-- A doubling, with its products in place. -/
def dblC : Prog isa :=
  .seq (.block (carI ++ sqrI)) <| .seq (.block (dbl1 base)) <| .seq (.block (carI ++ sqrI)) <| .seq (.block (dbl2 base)) <|
    .seq (.block (carI ++ sqrI)) (.block (dbl3 base))

/-- An addition, with its products in place. -/
def addC : Prog isa :=
  .seq (.block (add1 base)) <| .seq (.block (car2I ++ mulI)) <| .seq (.block (add2 base)) <| .seq (.block (car2I ++ mulI)) <|
    .seq (.block (add3 base)) <| .seq (.block (car2I ++ mulI)) <| .seq (.block (add4 base)) <| .seq (.block (car2I ++ mulI)) (.block (add5 base))

theorem cst4 : 4 ≤ par.cst.length := by decide

/-- A block of additions, then products. -/
theorem dbl_ok {s₀ : State} (hc : Ctx par s₀) {X Y Z : Fin p} (hH : Holds 0 8 s₀ accK (accX X Y Z)) {X' Y' Z' : Fin p}
    (h1 : X' = 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y)
    (h2 : Y' = 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y) (h3 : Z' = 4 * Y * Z) :
    WP isa dblC s₀ fun s => Vs par s₀ s ∧ Holds 0 8 s accK (accX X' Y' Z') := by
  refine WP.seq (WP.mono (fld.sqr_ok hc (by decide) hH) fun s₁ ⟨v1, h1⟩ => ?_)
  have c1 := hc.vs cst4 v1
  refine WP.seq (WP.mono (lin_ok (by decide) c1 h1 dbl1_chk) fun s₂ ⟨⟨_, r2⟩, h2⟩ => ?_)
  have v2 := r2.vs c1.small
  have c2 := c1.vs cst4 v2
  refine WP.seq (WP.mono (fld.sqr_ok c2 (by decide) h2) fun s₃ ⟨v3, h3⟩ => ?_)
  have c3 := c2.vs cst4 v3
  refine WP.seq (WP.mono (lin_ok (by decide) c3 h3 dbl2_chk) fun s₄ ⟨⟨_, r4⟩, h4⟩ => ?_)
  have v4 := r4.vs c3.small
  have c4 := c3.vs cst4 v4
  refine WP.seq (WP.mono (fld.sqr_ok c4 (by decide) h4) fun s₅ ⟨v5, h5⟩ => ?_)
  have c5 := c4.vs cst4 v5
  refine WP.mono (lin_ok (by decide) c5 h5 dbl3_chk) fun s₆ ⟨⟨_, r6⟩, h6⟩ => ?_
  exact ⟨((((v1.trans v2).trans v3).trans v4).trans v5).trans (r6.vs c5.small),
    holds_le h6 (by decide) (dblX X Y Z X' Y' Z' (by assumption) (by assumption) (by assumption))⟩

theorem add_ok {s₀ : State} (hc : Ctx par s₀) {X Y Z x y : Fin p} (hH : Holds 0 8 s₀ entK (addX X Y Z x y)) {X' Y' Z' h r : Fin p}
    (hh : h = x * (Z * Z) - X) (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y)
    (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h) (h2 : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) :
    WP isa addC s₀ fun s => Vs par s₀ s ∧ Holds 0 8 s accA (accX X' Y' Z') := by
  refine WP.seq (WP.mono (lin_ok (by decide) hc hH add1_chk) fun s₁ ⟨⟨_, r1⟩, g1⟩ => ?_)
  have v1 := r1.vs hc.small
  have c1 := hc.vs cst4 v1
  refine WP.seq (WP.mono (fld.mul_ok c1 (by decide) g1) fun s₂ ⟨v2, g2⟩ => ?_)
  have c2 := c1.vs cst4 v2
  refine WP.seq (WP.mono (lin_ok (by decide) c2 g2 add2_chk) fun s₃ ⟨⟨_, r3⟩, g3⟩ => ?_)
  have v3 := r3.vs c2.small
  have c3 := c2.vs cst4 v3
  refine WP.seq (WP.mono (fld.mul_ok c3 (by decide) g3) fun s₄ ⟨v4, g4⟩ => ?_)
  have c4 := c3.vs cst4 v4
  refine WP.seq (WP.mono (lin_ok (by decide) c4 g4 add3_chk) fun s₅ ⟨⟨_, r5⟩, g5⟩ => ?_)
  have v5 := r5.vs c4.small
  have c5 := c4.vs cst4 v5
  refine WP.seq (WP.mono (fld.mul_ok c5 (by decide) g5) fun s₆ ⟨v6, g6⟩ => ?_)
  have c6 := c5.vs cst4 v6
  refine WP.seq (WP.mono (lin_ok (by decide) c6 g6 add4_chk) fun s₇ ⟨⟨_, r7⟩, g7⟩ => ?_)
  have v7 := r7.vs c6.small
  have c7 := c6.vs cst4 v7
  refine WP.seq (WP.mono (fld.mul_ok c7 (by decide) g7) fun s₈ ⟨v8, g8⟩ => ?_)
  have c8 := c7.vs cst4 v8
  refine WP.mono (lin_ok (by decide) c8 g8 add5_chk) fun s₉ ⟨⟨_, r9⟩, g9⟩ => ?_
  exact ⟨(((((((v1.trans v2).trans v3).trans v4).trans v5).trans v6).trans v7).trans v8).trans (r9.vs c8.small),
    holds_le g9 (by decide) (addX_ok X Y Z x y X' Y' Z' h r hh hr h1 h2 h3)⟩

end VG.Proof.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX512_IFMA: field elements between words and the vectors' slots
-/

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.MlKem.X86_64 (WP.keep)

/-- A slot's limb, as a word of the working space. -/
theorem pl_slot {s : State} {base : Addr} (h : s.gpr .rdi = base) {q : Nat} (hq : 32 ≤ q) (k : Nat) :
    pl 0 s q k = (word s.mem base (32 * (q - 32) + 8 * k)).toInt := by
  unfold pl leafP
  rw [show Nat.blt q 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
  show (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (0 + 32 * (q - 32) + 8 * k)) 64).toInt = _
  rw [h, Nat.zero_add]

/-- Elements in slots of the vectors' part of the working space, the entry's not. -/
def InSlots (K : List Ent) : Prop := ∀ a ∈ K, 110 ≤ a.b ∧ a.b ≤ 126 ∧ a.k < 4

instance (K : List Ent) : Decidable (InSlots K) := inferInstanceAs (Decidable (∀ a ∈ K, 110 ≤ a.b ∧ a.b ≤ 126 ∧ a.k < 4))

/-- An element in a slot, after a change elsewhere. -/
theorem hd_unch {s t : State} {base : Addr} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hU : Unch base W s.mem t.mem) {a : Ent} (ha : 32 ≤ a.b ∧ a.b ≤ 126 ∧ a.k < 4) {x : Fin p}
    (hW : ∀ w ∈ W, ∀ j < 8, 32 * (a.b + j - 32) + 8 * a.k + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (a.b + j - 32) + 8 * a.k)
    (h : Hd 0 8 s a x) : Hd 0 8 t a x := by
  have e : ∀ j < 8, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j hj => by
    rw [pl_slot hs (by omega), pl_slot ht (by omega), hU.word (fun w hw => hW w hw j hj) (by omega)]
  refine ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, ?_⟩
  rw [← h.val]
  exact congrArg _ (sum48_congr fun j hj => e j (List.mem_range.1 hj))

theorem holds_unch {s t : State} {base : Addr} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 3264 ≤ w.1 ∨ w.1 + w.2 ≤ 2496) {K : List Ent} (hK : InSlots K) {x : Nat → Fin p}
    (h : Holds 0 8 s K x) : Holds 0 8 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h2, h3⟩ := hK _ ha
  exact hd_unch hs ht hU ⟨by omega, h2, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)

/-- The blocks' constants. -/
def KOk (base : Addr) (m : Mem) : Prop := ∀ i < 30, word m base (3296 + 8 * i) = BitVec.ofNat 64 (kwLit.getD i 0)

theorem KOk.unch {base : Addr} {m m' : Mem} (h : KOk base m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, 3536 ≤ w.1 ∨ w.1 + w.2 ≤ 3296) : KOk base m' := fun i hi => by
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega), h i hi]

/-- The blocks' parameters where the entry's slot is written too. -/
def par0 : Par := { par with lo := 2240 }

theorem ctx0_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : 3536 ≤ size)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hk : KOk base s.mem) : Ctx par0 s := by
  have hn := hs.nowrap
  have hcst : par0.cst.length = 30 := rfl
  have hin : ∀ d n, d + n ≤ size → 0 < n → InRegions s.wr (base + BitVec.ofNat 64 d) n := fun d n hd h0 =>
    ⟨⟨base, size⟩, hs.wr, Offset.contains_base base hd (by omega)⟩
  refine ⟨fun d hd => ?_, by decide, fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega),
    fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), fun d hd => ?_, fun d hd => ?_, fun i hi => ?_, by decide⟩
  · rw [hs.rdi]; exact hin _ _ (by have : d + 32 ≤ 3296 := hd; omega) (by decide)
  · rw [hcst] at hd
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10, Offset.add_add]
    obtain ⟨r, hr, hc⟩ := hin (3296 + d) 32 (by omega) (by decide)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · rw [hcst] at hd
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + BitVec.ofNat 64 2240) (3296 - 2240)
    rw [h10, hs.rdi, Offset.add_add]
    exact Offset.sep base (Or.inr (by omega)) (by omega) (by omega)
  · rw [hcst] at hi
    show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, Offset.add_add]; exact hk i hi

theorem ctx_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : 3536 ≤ size)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hk : KOk base s.mem) : Ctx par s :=
  (ctx0_ok hs hz h10 hk).lo (lo := 2496) (by decide)

/-- The constants, as a number. -/
theorem kok_of {base : Addr} {m : Mem} (h : wordsVal m base 3296 30 = knum) : KOk base m := by
  intro i hi
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := 3296) hi, h, BitVec.toNat_ofNat]
  have : ∀ i < 30, knum / 2 ^ (64 * i) % 2 ^ 64 = kwLit.getD i 0 % 2 ^ 64 := by decide +kernel
  exact this i hi

/-! ## Words into limbs -/

theorem shl_or {x y : Nat} {k : Nat} (hx : x < 2 ^ k) : x ||| y * 2 ^ k = x + y * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- The limbs of three words. -/
def l3 (a b c : BitVec 64) (i : Nat) : BitVec 64 :=
  match i with
  | 0 => a &&& BitVec.ofNat 64 (2 ^ 48 - 1)
  | 1 => (a >>> 48 ||| b <<< 16) &&& BitVec.ofNat 64 (2 ^ 48 - 1)
  | 2 => (b >>> 32 ||| c <<< 32) &&& BitVec.ofNat 64 (2 ^ 48 - 1)
  | _ => c >>> 16

theorem and48 (x : BitVec 64) : (x &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat = x.toNat % 2 ^ 48 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]

theorem l3_lt (a b c : BitVec 64) (i : Nat) : (l3 a b c i).toNat < 2 ^ 48 := by
  unfold l3
  split
  · rw [and48]; omega
  · rw [and48]; omega
  · rw [and48]; omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := c.isLt; omega

theorem l3_val (a b c : BitVec 64) : (l3 a b c 0).toNat + 2 ^ 48 * ((l3 a b c 1).toNat + 2 ^ 48 * ((l3 a b c 2).toNat +
    2 ^ 48 * (l3 a b c 3).toNat)) = a.toNat + 2 ^ 64 * (b.toNat + 2 ^ 64 * c.toNat) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp only [l3]
  rw [and48, and48, and48, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [show b.toNat * 2 ^ 16 % 2 ^ 64 = b.toNat % 2 ^ 48 * 2 ^ 16 by omega, show c.toNat * 2 ^ 32 % 2 ^ 64 = c.toNat % 2 ^ 32 * 2 ^ 32 by omega,
    shl_or (by omega), shl_or (by omega)]
  omega

/-- What four stores 32 bytes apart may write. -/
def w4 (o : Nat) : List (Nat × Nat) := [(o, 8), (o + 32, 8), (o + 64, 8), (o + 96, 8)]

/-- Four stores, 32 bytes apart. -/
theorem w4_mem {base : Addr} {size o : Nat} (hn : base.toNat + size ≤ 2 ^ 64) (ho : o + 104 ≤ size) (m : Mem) (v : Nat → BitVec 64) :
    (∀ i < 4, word ((((m.writeW (base + BitVec.ofNat 64 o) (v 0)).writeW (base + BitVec.ofNat 64 (o + 32)) (v 1)).writeW
      (base + BitVec.ofNat 64 (o + 64)) (v 2)).writeW (base + BitVec.ofNat 64 (o + 96)) (v 3)) base (o + 32 * i) = v i) ∧
    Unch base (w4 o) m ((((m.writeW (base + BitVec.ofNat 64 o) (v 0)).writeW (base + BitVec.ofNat 64 (o + 32)) (v 1)).writeW
      (base + BitVec.ofNat 64 (o + 64)) (v 2)).writeW (base + BitVec.ofNat 64 (o + 96)) (v 3)) := by
  have u (m : Mem) (d : Nat) (x : BitVec 64) (hd : d + 8 ≤ size) : Outside base d 8 m (m.writeW (base + BitVec.ofNat 64 d) x) :=
    writeW_outside m base x (by omega)
  have u1 := u m o (v 0) (by omega)
  have u2 := u (m.writeW (base + BitVec.ofNat 64 o) (v 0)) (o + 32) (v 1) (by omega)
  have u3 := u ((m.writeW (base + BitVec.ofNat 64 o) (v 0)).writeW (base + BitVec.ofNat 64 (o + 32)) (v 1)) (o + 64) (v 2) (by omega)
  have u4 := u (((m.writeW (base + BitVec.ofNat 64 o) (v 0)).writeW (base + BitVec.ofNat 64 (o + 32)) (v 1)).writeW
      (base + BitVec.ofNat 64 (o + 64)) (v 2)) (o + 96) (v 3) (by omega)
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [u4.word (by omega) (by omega), u3.word (by omega) (by omega), u2.word (by omega) (by omega)]
      exact word_writeW_self ..
    · rw [u4.word (by omega) (by omega), u3.word (by omega) (by omega)]
      exact word_writeW_self ..
    · rw [u4.word (by omega) (by omega)]
      exact word_writeW_self ..
    · exact word_writeW_self ..
  · exact (((u1.unch.trans u2.unch).trans u3.unch).trans u4.unch).mono (by simp [w4])

theorem split3_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a o : Nat} (ha : a + 24 ≤ size) (ho : o + 104 ≤ size)
    (h9 : s.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1)) :
    WP isa (.block (split3 a o)) s fun t =>
      (∀ i < 4, word t.mem base (o + 32 * i) = l3 (word s.mem base a) (word s.mem base (a + 8)) (word s.mem base (a + 16)) i) ∧
        Unch base (w4 o) s.mem t.mem ∧ t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) := by
  have hdi := hs.rdi
  have hn := hs.nowrap
  have e (t : State) (d : Nat) : t.ea (sc d) = t.gpr .rdi + BitVec.ofNat 64 d := ea_sc t d
  have w (d : Nat) (hd : d + 8 ≤ size) : InRegions s.wr (base + BitVec.ofNat 64 d) 8 :=
    ⟨_, hs.wr, Offset.contains_base base hd (by omega)⟩
  have r (d : Nat) (hd : d + 8 ≤ size) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 d) 8 :=
    let ⟨r, h, c⟩ := w d hd; ⟨r, List.mem_append_right _ h, c⟩
  obtain r0 := r a (by omega); obtain r1 := r (a + 8) (by omega); obtain r2 := r (a + 16) (by omega)
  obtain w0 := w o (by omega); obtain w1 := w (o + 32) (by omega); obtain w2 := w (o + 64) (by omega); obtain w3 := w (o + 96) (by omega)
  rw [split3]
  xrun [e, hdi, h9, r0, r1, r2, w0, w1, w2, w3]
  exact (w4_mem hs.nowrap ho s.mem (l3 (word s.mem base a) (word s.mem base (a + 8)) (word s.mem base (a + 16))))

/-- The limbs of six words as an element. -/
theorem hd_ent {t : State} {base : Addr} (hdi : t.gpr .rdi = base) {l : Nat} {m : Mem} {a : Nat}
    (h0 : ∀ i < 4, word t.mem base (2240 + 8 * l + 32 * i) = l3 (word m base a) (word m base (a + 8)) (word m base (a + 16)) i)
    (h1 : ∀ i < 4, word t.mem base (2368 + 8 * l + 32 * i) =
      l3 (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40)) i) :
    Hd 0 8 t ⟨102, l, 1⟩ (Fin.ofNat p (wordsVal m base a 6)) := by
  have ti (x : BitVec 64) (h : x.toNat < 2 ^ 48) : x.toInt = (x.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have e0 (j : Nat) (hj : j < 4) : pl 0 t (102 + j) l = ((l3 (word m base a) (word m base (a + 8)) (word m base (a + 16)) j).toNat : Int) := by
    rw [pl_slot hdi (by omega), show 32 * (102 + j - 32) + 8 * l = 2240 + 8 * l + 32 * j by omega, h0 j hj, ti _ (l3_lt _ _ _ _)]
  have e1 (j : Nat) (hj : j < 4) : pl 0 t (102 + (4 + j)) l =
      ((l3 (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40)) j).toNat : Int) := by
    rw [pl_slot hdi (by omega), show 32 * (102 + (4 + j) - 32) + 8 * l = 2368 + 8 * l + 32 * j by omega, h1 j hj, ti _ (l3_lt _ _ _ _)]
  have v0 := l3_val (word m base a) (word m base (a + 8)) (word m base (a + 16))
  have v1 := l3_val (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40))
  have b0 := l3_lt (word m base a) (word m base (a + 8)) (word m base (a + 16))
  have b1 := l3_lt (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40))
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 t (102 + j) l ∧ pl 0 t (102 + j) l ≤ _
    by_cases h : j < 4
    · rw [e0 j h]; have := b0 j; dsimp only; omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = 4 + i := ⟨j - 4, by omega⟩
      rw [e1 i (by omega)]; have := b1 i; dsimp only; omega
  · have ev : num48 (fun j => pl 0 t (102 + j) l) 8 = ((wordsVal m base a 6 : Nat) : Int) := by
      show pl 0 t (102 + 0) l + 2 ^ 48 * (pl 0 t (102 + 1) l + 2 ^ 48 * (pl 0 t (102 + 2) l + 2 ^ 48 * (pl 0 t (102 + 3) l +
        2 ^ 48 * (pl 0 t (102 + (4 + 0)) l + 2 ^ 48 * (pl 0 t (102 + (4 + 1)) l + 2 ^ 48 * (pl 0 t (102 + (4 + 2)) l +
        2 ^ 48 * (pl 0 t (102 + (4 + 3)) l + 2 ^ 48 * 0))))))) = _
      rw [e0 0 (by decide), e0 1 (by decide), e0 2 (by decide), e0 3 (by decide), e1 0 (by decide), e1 1 (by decide), e1 2 (by decide), e1 3 (by decide)]
      simp only [wordsVal, Nat.add_assoc, Nat.reduceAdd]
      clear e0 e1 h0 h1 b0 b1
      generalize (l3 _ _ _ 0).toNat = x0 at *
      omega
    show ofI p (num48 (fun j => pl 0 t (102 + j) l) 8) = _
    rw [ev, ofI_natCast]

/-- The registers that scalar code keeps. -/
theorem wpk {c : Prog isa} {s : State} {Q : State → Prop} (rs : List Reg) (h : WP isa c s Q)
    (hc : VG.Proof.MlKem.X86_64.writesOnly rs c = true) : WP isa c s fun s' => Q s' ∧ KeepRegs rs s s' :=
  WP.mono (VG.Proof.MlKem.X86_64.WP.keep rs h hc) fun _ ⟨q, k⟩ => ⟨q, ⟨k.1, k.2.1, k.2.2⟩⟩

/-- What `entry` writes. -/
def eW : List (Nat × Nat) := w4 2240 ++ w4 2368 ++ w4 2248 ++ w4 2376

theorem entry_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : 3536 ≤ size) {a : Nat} (ha : a + 96 ≤ size)
    (ha' : a + 96 ≤ 2240 ∨ 3296 ≤ a) :
    WP isa (.block (entry a)) s fun t => (Hd 0 8 t ⟨102, 0, 1⟩ (Fin.ofNat p (wordsVal s.mem base a 6)) ∧
      Hd 0 8 t ⟨102, 1, 1⟩ (Fin.ofNat p (wordsVal s.mem base (a + 48) 6)) ∧ Unch base eW s.mem t.mem) ∧
      KeepRegs [.rax, .rcx, .rdx, .r8, .r9] s t := by
  have hn := hs.nowrap
  refine wpk _ ?_ rfl
  have sp {t : State} (ht : Scr t base size) (h9 : t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1)) (b o : Nat) (hb : b + 24 ≤ size)
      (ho : o + 104 ≤ size) := WP.mono (wpk [.rax, .rcx, .rdx, .r8] (split3_ok ht hb ho h9) rfl) fun u ⟨⟨h, hu, h9⟩, k⟩ =>
        show (∀ i < 4, word u.mem base (o + 32 * i) = l3 (word t.mem base b) (word t.mem base (b + 8)) (word t.mem base (b + 16)) i) ∧
          Unch base (w4 o) t.mem u.mem ∧ u.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) ∧ Scr u base size from
        ⟨h, hu, h9, ht.of_keepRegs k (by decide)⟩
  have kw {m m' : Mem} {W : List (Nat × Nat)} (h : Unch base W m m') (hW : ∀ w ∈ W, 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 3296) (d : Nat) (hd : a ≤ d ∧ d + 8 ≤ a + 96) :
      word m' base d = word m base d := h.word (fun w hw => by have := hW w hw; omega) (by omega)
  have kl {m m' : Mem} {o : Nat} (h : Unch base (w4 o) m m') (d : Nat) (hd : d + 8 ≤ size)
      (hW : ∀ w ∈ w4 o, d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) : word m' base d = word m base d := h.word hW (by omega)
  have e0 : entry a = [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ (split3 a 2240 ++ (split3 (a + 24) 2368 ++ (split3 (a + 48) 2248 ++ split3 (a + 72) 2376))) := rfl
  rw [e0, WP.block_append_iff]
  have hd : WP isa (.block [.mov .r9 (.imm (-1)), .shift .shr .r9 16]) s fun t =>
      (t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hd fun t₀ ⟨⟨h9, hm⟩, k₀⟩ => ?_
  have h0 := hs.of_keepRegs k₀ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sp h0 h9 a 2240 (by omega) (by omega)) fun t₁ ⟨l1, u1, h9, h1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sp h1 h9 (a + 24) 2368 (by omega) (by omega)) fun t₂ ⟨l2, u2, h9, h2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sp h2 h9 (a + 48) 2248 (by omega) (by omega)) fun t₃ ⟨l3, u3, h9, h3⟩ => ?_
  refine WP.mono (sp h3 h9 (a + 72) 2376 (by omega) (by omega)) fun t₄ ⟨l4, u4, h9, h4⟩ => ?_
  have U1 := u1; have U2 := u1.trans u2; have U3 := U2.trans u3
  rw [hm] at U1 U2 U3 l1
  refine ⟨hd_ent h4.rdi (fun i hi => ?_) (fun i hi => ?_), hd_ent h4.rdi (fun i hi => ?_) (fun i hi => ?_), ?_⟩
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), kl u3 _ (by omega) (by simp [w4]; omega), kl u2 _ (by omega) (by simp [w4]; omega)]
    exact l1 i hi
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), kl u3 _ (by omega) (by simp [w4]; omega), l2 i hi,
      kw U1 (by simp [w4]) _ (by omega), kw U1 (by simp [w4]) _ (by omega), kw U1 (by simp [w4]) _ (by omega)]
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), l3 i hi,
      kw U2 (by simp [w4]) _ (by omega), kw U2 (by simp [w4]) _ (by omega), kw U2 (by simp [w4]) _ (by omega)]
  · rw [l4 i hi, kw U3 (by simp [w4]) _ (by omega), kw U3 (by simp [w4]) _ (by omega), kw U3 (by simp [w4]) _ (by omega)]
  · exact (U3.trans u4).mono (by simp [eW, w4])

end VG.Proof.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX512_IFMA: the points of the window method
-/

namespace VG.Proof.Fe48.X86_64.P384

open Spec.Weierstrass VG.Proof.Weierstrass

variable {C : Curve}

/-- The loop's addition of digit `j`'s point to `[32 S_{j+1}]P`, `j + 1 < J`, for an odd scalar between `2 n` and `3 n`:
the accumulator is not `O`, and the points differ. -/
theorem loop_noexc2 (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn2 : C.n % 2 = 1) (hn64 : 3 * C.n % 64 < 33) (hnb : 128 ≤ C.n)
    {J k j : Nat} (hk : k % 2 = 1) (hk2 : 2 * C.n < k) (hk3 : k < 3 * C.n) (hj : j + 1 < J) :
    mul (32 * OddWin.oS J k (j + 1)) P ≠ .infinity ∧ mul (32 * OddWin.oS J k (j + 1)) P ≠ OddWin.oddPt C P J k j := by
  have hs := OddWin.oS_step (J := J) (j := j) hk (by omega)
  have h1 := OddWin.oS_pos (J := J) (j := j + 1) hk hj
  have h0 := OddWin.oS_pos (J := J) (j := j) hk (by omega)
  have he := OddWin.oe_lt J k j
  -- no multiple of `n` is near `k` with the right parity
  have key : ∀ d : Nat, C.n ∣ d → 2 * C.n < d + 64 → d < 3 * C.n + 64 → d = 2 * C.n ∨ d = 3 * C.n := by
    rintro _ ⟨c, rfl⟩ h2 h3
    rcases Nat.lt_or_ge c 2 with h | h
    · have := Nat.mul_le_mul_left C.n (show c ≤ 1 by omega); omega
    · rcases Nat.lt_or_ge c 4 with h' | h'
      · rcases (by omega : c = 2 ∨ c = 3) with rfl | rfl
        · exact Or.inl (Nat.mul_comm _ _)
        · exact Or.inr (Nat.mul_comm _ _)
      · have := Nat.mul_le_mul_left C.n h'; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [OddWin.oS_zero (J := J) hk (by omega)] at hs
    have h2 := OddWin.two_oq (J := J) hk (by omega)
    have hp : 32 ^ J = 64 * (32 ^ (J - 2) * 16) := by
      rw [show J = J - 2 + 2 by omega, Nat.pow_add, Nat.add_sub_cancel]; omega
    have hoe : OddWin.oe J k 0 = OddWin.oq J k % 32 := by simp [OddWin.oe]
    generalize OddWin.oS J k (0 + 1) = s1 at hs h1 ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hd := hO P hP hP0 _ h
      rcases key _ hd (by omega) (by omega) with h | h <;> omega
    · rw [OddWin.oddPt_zmul, ← zmul_natCast] at h
      have hd := Window5.zmul_dvd hC hO hP hP0 h
      have hd' : C.n ∣ 32 * s1 + 31 - 2 * OddWin.oe J k 0 := by
        refine Int.natCast_dvd_natCast.mp (?_ : (C.n : Int) ∣ _)
        rw [show ((32 * s1 + 31 - 2 * OddWin.oe J k 0 : Nat) : Int) = ((32 * s1 : Nat) : Int) - (2 * (OddWin.oe J k 0 : Int) - 31) by omega]
        exact hd
      rcases key _ hd' (by omega) (by omega) with h | h <;> omega
  · have hS := OddWin.oS_le_32 (J := J) (j := j) hk (by omega) hj1
    generalize OddWin.oS J k (j + 1) = s1 at hs h1 ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := OddWin.eq_of_dvd_lt (n := C.n) (x := ((32 * s1 : Nat) : Int)) (Int.natCast_dvd_natCast.mpr (hO P hP hP0 _ h))
        (by omega) (by omega)
      omega
    · rw [OddWin.oddPt_zmul, ← zmul_natCast] at h
      have := OddWin.eq_of_dvd_lt (Window5.zmul_dvd hC hO hP hP0 h) (by omega) (by omega)
      omega

/-- A doubling. -/
theorem dbl_pt (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {X Y Z X' Y' Z' : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : InvJ C X Y Z Q)
    (h1 : X' = 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y)
    (h2' : Y' = 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y) (h3 : Z' = 4 * Y * Z) :
    InvJ C X' Y' Z' (Spec.Weierstrass.add Q Q) := by
  refine (h.dbl hC ha hQ).rescale hC h2 hC.one_ne_zero ?_ ?_ ?_
  all_goals simp only [dblJF]; subst h1 h2' h3; grind -lia

/-- The sum of digit `j`'s point, with affine coordinates `(x, y)`, for an odd scalar between `2 n` and `3 n`. -/
theorem add_pt (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C) (h2 : (2 : Fe C) ≠ 0) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn2 : C.n % 2 = 1) (hn64 : 3 * C.n % 64 < 33) (hnb : 128 ≤ C.n)
    {J k j : Nat} (hk : k % 2 = 1) (hk2 : 2 * C.n < k) (hk3 : k < 3 * C.n) (hj : j + 1 < J) {X Y Z x y X' Y' Z' h r : Fe C}
    (hA : InvJ C X Y Z (mul (32 * OddWin.oS J k (j + 1)) P)) (hE : InvJ C x y 1 (OddWin.oddPt C P J k j))
    (hh : h = x * (Z * Z) - X) (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y)
    (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h) (h2' : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) :
    InvJ C X' Y' Z' (mul (OddWin.oS J k j) P) := by
  obtain ⟨n0, n1⟩ := loop_noexc2 hC hO hP hP0 hn2 hn64 hnb hk hk2 hk3 hj
  rw [← OddWin.win_add hC hP hk (by omega)]
  have hW := OddWin.onCurve_oddPt hC hP J k j
  generalize OddWin.oddPt C P J k j = W at *
  cases W with
  | infinity => exact absurd ((hE.z_zero_iff hC).mpr rfl) hC.one_ne_zero
  | affine x2 y2 =>
  obtain ⟨ex2, ey2⟩ := hE.affine_coords hC
  obtain rfl : x = x2 := by rw [ex2]; grind
  obtain rfl : y = y2 := by rw [ey2]; grind
  have hz : Z ≠ 0 := fun h => n0 ((hA.z_zero_iff hC).mp h)
  refine (hA.madd hC ha (hC.onCurve_mul hP _) hW hz n1).rescale hC h2 hC.one_ne_zero ?_ ?_ ?_
  all_goals simp only [maddJF]; subst h1 h2' h3 hh hr; grind -lia

end VG.Proof.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX512_IFMA: the window method's loop in vectors
-/

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64

-- `Fin p` and `Fe Cv` are compared without evaluating `p`
attribute [local irreducible] VG.Spec.P384.p

abbrev Cv : Curve := Spec.P384.curve

/-- The vectors' part of the working space, `[2240, 3536)`, is apart from the window method's. -/
structure VLay (K : JacWinCfg) (size : Nat) : Prop where
  lay : JacWinLay K size
  n6 : K.M.n = 6
  sz : 3536 ≤ size
  sl : ∀ x ∈ jwSlots K, x + 48 ≤ 2240 ∨ 3536 ≤ x
  tmp : K.M.tmp + 48 ≤ 2240 ∨ 3536 ≤ K.M.tmp
  mo : K.M.mo + 48 ≤ 2240 ∨ 3536 ≤ K.M.mo
  bits : K.bits + 5 * K.J ≤ 2240 ∨ 3536 ≤ K.bits
  ry : K.R.y = K.R.x + 48
  dy : K.D.y = K.D.x + 48
  imm : K.tbl + 240 < 2 ^ 31
  tv : K.tbl + 3840 ≤ 2240 ∨ 3536 ≤ K.tbl
  tt : K.M.tmp + 48 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.M.tmp
  mt : K.M.mo + 48 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.M.mo

theorem VLay.loopW {K : JacWinCfg} {size : Nat} (h : VLay K size) : ∀ w ∈ jwLoopW K, w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1 := by
  intro w hw
  have hw := jwLoopW_sub K w hw
  simp only [jwW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨x, hx, rfl⟩ | rfl
  · rw [h.n6]; exact h.sl x (ws_mem hx)
  · rw [h.n6]; exact h.tmp

/-- The table of odd multiples, in affine coordinates and not in Montgomery's form. -/
def TblA (K : JacWinCfg) (base : Addr) (P : Point Cv) (m : Mem) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 16 → wordsVal m base (entS K i 0) 6 < p ∧ wordsVal m base (entS K i 1) 6 < p ∧
    InvJ Cv (Fin.ofNat p (wordsVal m base (entS K i 0) 6)) (Fin.ofNat p (wordsVal m base (entS K i 1) 6)) 1 (mul (2 * i - 1) P)

/-- What holds before the loop, since the state `s₀`. -/
structure VPr (K : JacWinCfg) (base : Addr) (size : Nat) (V : List (Nat × Nat)) (P : Point Cv) (k : Nat) (s₀ t : State) : Prop where
  scr : Scr t base size
  mod : ModOkW K.M size Cv.p t.mem base
  fix : JacWinFixedO K Cv base t P k
  tbl : TblA K base P t.mem
  keep : KeepRegs (powClob 6) s₀ t
  unch : Unch base (jwW K ++ V) s₀.mem t.mem

/-- What holds between the loop's steps, since the state `s₀`. -/
structure VFr (K : JacWinCfg) (base : Addr) (size : Nat) (V : List (Nat × Nat)) (P : Point Cv) (k : Nat) (s₀ t : State) : Prop
    extends VPr K base size V P k s₀ t where
  kok : KOk base t.mem

theorem VPr.next {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s t : State}
    (hL : VLay K size) (hV : (2240, 1296) ∈ V) (h : VPr K base size V P k s₀ s) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hk : KeepRegs (powClob 6) s t) (hW : ∀ w ∈ W, w ∈ jwLoopW K ∨ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 3536) : VPr K base size V P k s₀ t := by
  have hs := h.scr.of_keepRegs hk (by decide)
  have hn := hs.nowrap
  have hz := hL.sz
  have hJ := hL.lay
  refine ⟨hs, ?_, ?_, ?_, h.keep.trans hk, ?_⟩
  · refine h.mod.unch hU (fun w hw => ?_) hn
    rcases hW w hw with h' | h'
    · exact hJ.w_mo h.mod w (jwLoopW_sub K w h')
    · have := hL.mo; rw [hL.n6]; omega
  · refine fixedO_unch hJ h.fix hU hn (fun x hx w hw => ?_) (fun w hw => ?_)
    · rcases hW w hw with h' | h'
      · exact hJ.ro_w hx w (jwLoopW_sub K w h')
      · have := hL.sl x (ro_mem hx); rw [hL.n6]; omega
    · rcases hW w hw with h' | h'
      · exact hJ.bits_w w (jwLoopW_sub K w h')
      · have := hL.bits; omega
  · intro i h1 h16
    have e (c : Nat) (hc : c < 5) : wordsVal t.mem base (entS K i c) 6 = wordsVal s.mem base (entS K i c) 6 := by
      have hg : 5 * (i - 1) + c < 80 := by omega
      have := jgWord_unch hJ hU hn (i := 5 * (i - 1) + c) (by omega) (fun w hw => by
        rcases hW w hw with h' | h'
        · exact loopW_apart hJ hg w h'
        · have := hL.sl _ (jg_mem (K := K) (i := 5 * (i - 1) + c) (by omega)); rw [hL.n6]; omega)
      rw [hL.n6] at this; exact this
    rw [e 0 (by decide), e 1 (by decide)]
    exact h.tbl i h1 h16
  · refine (h.unch.trans hU).cover fun w hw => ?_
    rcases List.mem_append.1 hw with h' | h'
    · exact ⟨w, h', Nat.le_refl _, Nat.le_refl _⟩
    · rcases hW w h' with h' | h'
      · exact ⟨w, List.mem_append_left _ (jwLoopW_sub K w h'), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_append_right _ hV, by simpa using h'.1, by dsimp only; omega⟩

theorem VFr.next {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s t : State}
    (hL : VLay K size) (hV : (2240, 1296) ∈ V) (h : VFr K base size V P k s₀ s) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hk : KeepRegs (powClob 6) s t) (hW : ∀ w ∈ W, w ∈ jwLoopW K ∨ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 3296) : VFr K base size V P k s₀ t :=
  ⟨h.toVPr.next hL hV hU hk fun w hw => (hW w hw).imp id fun h => ⟨h.1, by omega⟩, h.kok.unch hU fun w hw => by
    rcases hW w hw with h' | h'
    · have := hL.loopW w h'; omega
    · omega⟩

open VG.Proof.X25519.X86_64 (Keeps)

theorem scalClob : ∀ r ∈ [Reg.rax, .rcx, .rdx, .r8, .rbx, .r9, .r10, .r11], r ∈ powClob 6 := by decide

theorem ofNat_neg {y : Nat} (hy : y < p) : (Fin.ofNat p ((0 + p - y) % p) : Fin p) = -Fin.ofNat p y := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.neg_def, Nat.zero_add, Nat.mod_eq_of_lt hy, Nat.mod_mod]

/-- Digit `j`'s entry, in affine coordinates, and whether it is negated. -/
theorem vent_ok {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State} {j : Nat}
    (hL : VLay K size) (hV : (2240, 1296) ∈ V) (h : VFr K base size V P k s₀ s) (hone : K.one < 2 ^ (64 * K.M.n)) (hj1 : 1 ≤ j) (hj : j - 1 < K.J)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ K.digitO ++ K.selectA)) (.block K.tc.negY)) s fun t =>
      VFr K base size V P k s₀ t ∧ t.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧
        Unch base (jwLoopW K) s.mem t.mem ∧
        InvJ Cv (Fin.ofNat p (wordsVal t.mem base K.E.x 6)) (Fin.ofNat p (wordsVal t.mem base (K.E.x + 48) 6)) 1 (OddWin.oddPt Cv P K.J k (j - 1)) := by
  have hJ := hL.lay
  have hJ4 := hJ.J
  have hn := h.scr.nowrap
  have hbl := hJ.bits
  obtain ⟨tx, ty, -, -, -⟩ := hJ.TS_eq
  rw [List.append_assoc]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (decRbx_ok s hj1 (by omega) hb) fun a ⟨ab, ka⟩ => ?_
  have Fa := h.next hL hV (W := []) (t := a) (by rw [ka.2.1]; exact Unch.refl _ _ _) ((Keeps.regs ka).mono (by decide)) (by simp)
  rw [WP.block_append_iff]
  have ha16 := magO_pos (Window5.nib_lt (OddWin.oq K.J k) (j - 1))
  refine WP.mono (digitO_ok K Fa.scr (k := OddWin.oq K.J k) (j := j - 1) (N := 5 * K.J) (by omega) hbl ab Fa.fix.bits) fun b ⟨_, r8, kb⟩ => ?_
  have Fb := Fa.next hL hV (W := []) (t := b) (by rw [kb.2.1]; exact Unch.refl _ _ _) ((Keeps.regs kb).mono (by decide)) (by simp)
  refine WP.mono (jselectA_ok hJ Fb.scr r8 ha16.2 hone) fun c ⟨ec, _, kc, Oc⟩ => ?_
  have Uc : Unch base (jwLoopW K) b.mem c.mem := (outside_grid5 (b := 80) Oc).mono fun w hw => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw; exact T_loopW K (List.mem_range.mp hc)
  have Fc := Fb.next hL hV Uc (kc.mono (by decide)) (fun w hw => Or.inl hw)
  have cb : c.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [kc.gpr _ (by decide), kb.1 _ (by decide), ab]
  have e0 := ec 0 (by decide)
  have e1 := ec 1 (by decide)
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha16.1)] at e0 e1
  obtain ⟨l0, l1, I⟩ := Fb.tbl _ ha16.1 ha16.2
  rw [hL.n6] at e0 e1
  have cy : wordsVal c.mem base K.E.y K.M.n < Cv.p := by rw [← ty, hL.n6]; exact e1 ▸ l1
  refine WP.mono (jnegYO_ok hJ Fc.fix (by omega) (JFrame.refl Fc.scr Fc.mod) cb cy) fun t ⟨_, Ut, kt, keepT, keepY⟩ => ?_
  have Ut' : Unch base (jwLoopW K) c.mem t.mem := Ut.mono fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact other_loopW (by jw_mem)
    · exact tmp_loopW
    · exact T_loopW K (c := 1) (by decide)
  have Ft := Fc.next hL hV Ut' (kt.mono (by rw [hL.n6]; decide)) (fun w hw => Or.inl hw)
  refine ⟨Ft, by rw [kt.gpr _ (by rw [hL.n6]; decide)]; exact cb, ?_, ?_⟩
  · have := (Uc.trans Ut').mono (W' := jwLoopW K) (by simp)
    rwa [kb.2.1, ka.2.1] at this
  · obtain t0 := keepT 0 (by decide) (by decide)
    rw [← tx, show TS K 0 + 48 = TS K 1 by show jg K 80 + 48 = jg K 81; unfold jg; rw [hL.n6]]
    rw [hL.n6] at t0 keepY
    rw [← ty] at keepY
    replace keepY : wordsVal t.mem base (TS K 1) 6 = if decide (Window5.nib (OddWin.oq K.J k) (j - 1) < 16) = true then
        (0 + p - wordsVal c.mem base (TS K 1) 6) % p else wordsVal c.mem base (TS K 1) 6 := keepY
    have e0' : wordsVal c.mem base (TS K 0) 6 = _ := e0
    have e1' : wordsVal c.mem base (TS K 1) 6 = _ := e1
    rw [t0, keepY, e0', e1', OddWin.oddPt, show OddWin.oe K.J k (j - 1) = Window5.nib (OddWin.oq K.J k) (j - 1) from rfl]
    have hlt := Window5.nib_lt (OddWin.oq K.J k) (j - 1)
    generalize Window5.nib (OddWin.oq K.J k) (j - 1) = v at *
    by_cases hv : v < 16
    · have hm : magO v = 16 - v := by unfold magO; exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 16 ≤ v)), show 31 - 2 * v = 2 * magO v - 1 by omega]
      simp only [decide_eq_true hv, ↓reduceIte]
      rw [ofNat_neg (show _ < p from l1)]
      exact I.negY
    · have hm : magO v = v - 15 := by unfold magO; exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 16 ≤ v)), show 2 * v - 31 = 2 * magO v - 1 by omega]
      simp only [decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
      exact I

/-! ## The accumulator -/

open VG.Proof.P256.X86_64.Ifma (envOf)
open VG.Proof.Fe48.X86_64 (Holds Hd pl leafP pl_reg)

/-- Scalar code keeps the vector registers. -/
theorem vk {c : Prog isa} (hc : scalCode c = true) {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun t => Q t ∧ ∀ r k, (envOf t).v r k = (envOf s).v r k :=
  WP.mono (WP.hvecKeep hc (WP.vecKeep hc h)) fun t ⟨⟨q, x, y⟩, yh⟩ => ⟨q, fun r k => by
    have e : t.vy (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) = s.vy (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) := by
      cases VG.Impl.Rsa.X86_64.CrtIfma.vreg r with
      | lo x' => simp only [State.vy, State.ymm, x, y]
      | hi x' => simp only [State.vy, yh]
    simp only [envOf, VG.Proof.Bignum.X86_64.Ifma.qv, e]⟩

/-- Elements, in states with the same vectors. -/
theorem holds_vk {m : Nat} [NeZero m] {s t : State} (hv : ∀ r k, (envOf t).v r k = (envOf s).v r k) (hm : t.mem = s.mem) (hd : t.gpr .rdi = s.gpr .rdi)
    {K : List Ent} {x : Nat → Fin m} (h : Holds 0 8 s K x) : Holds 0 8 t K x := by
  have e (q k : Nat) : pl 0 t q k = pl 0 s q k := by
    by_cases hq : q < 32
    · rw [pl_reg 0 t hq, pl_reg 0 s hq, hv]
    · rw [pl_slot rfl (by omega), pl_slot rfl (by omega), hm, hd]
  intro i hi
  have h' := h i hi
  exact ⟨fun j hj => by rw [e]; exact h'.bd j hj, by simp only [e]; exact h'.val⟩

/-- What is known of the scalar at the end: odd, between `2 n` and `3 n`. -/
def KIn (k : Nat) : Prop := k % 2 = 1 ∧ 2 * Cv.n < k ∧ k < 3 * Cv.n

theorem VFr.ctx {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State} (hL : VLay K size)
    (h : VFr K base size V P k s₀ s) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) : Ctx par s := ctx_ok h.scr hL.sz h10 h.kok

/-- What the vectors' blocks keep. -/
theorem VFr.vs {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s t : State} (hL : VLay K size)
    (hV : (2240, 1296) ∈ V) (h : VFr K base size V P k s₀ s) (v : Vs par s t) : VFr K base size V P k s₀ t :=
  h.next hL hV (W := [(2496, 800)]) (by have := v.mem; rw [h.scr.rdi] at this; exact this)
    ⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩ (by simp)

/-- The entry's slot: a point and zeros. -/
def e4 (x y : Fin p) (i : Nat) : Fin p :=
  match i with
  | 0 => x
  | 1 => y
  | _ => 0

def E4 (x y : Fin p) (s : State) : Prop := Holds 0 8 s [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩, ⟨102, 3, 1⟩] (e4 x y)

def Z23 (s : State) : Prop := ∃ x y, E4 x y s

/-- The doublings' counter. -/
theorem dec11_ok (s : State) {i : Nat} (hi : 1 ≤ i) (hi' : i ≤ 5) (hb : s.gpr .r11 = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .sub .r11 (.imm 1)]) s fun t =>
      (t.gpr .r11 = BitVec.ofNat 64 (i - 1) ∧ t.zf = some (decide (i - 1 = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [.r11] s t := by
  refine wpk _ ?_ rfl
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl <;>
    (xrun [hb])

/-- The accumulator in the registers and slots, as a doubling takes it: `[e]P` where `v` holds. -/
def Acc (K : List Ent) (o : Nat) (Q : Point Cv) (v : Prop) (t : State) : Prop :=
  ∃ X Y Z : Fin p, Holds 0 8 t K (fun i => accX X Y Z (i + o)) ∧ (v → InvJ Cv X Y Z Q)

theorem lt4 {Q : Nat → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) : ∀ i < 4, Q i := fun i hi => by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> with_reducible assumption

/-- The entry is kept where only the blocks' slots change. -/
theorem E4.unch {s t : State} {base : Addr} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)}
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2240 ∨ 2496 ≤ w.1) {x y : Fin p} (h : E4 x y s) : E4 x y t := by
  have key (l : Nat) (hl : l < 4) {z : Fin p} (h : Hd 0 8 s ⟨102, l, 1⟩ z) : Hd 0 8 t ⟨102, l, 1⟩ z :=
    hd_unch hs ht hU ⟨(by decide : 32 ≤ 102), (by decide : 102 ≤ 126), hl⟩ (fun w hw j hj => by have := hW w hw; dsimp only; omega) h
  exact lt4 (key 0 (by decide) (h 0 (by decide))) (key 1 (by decide) (h 1 (by decide))) (key 2 (by decide) (h 2 (by decide)))
    (key 3 (by decide) (h 3 (by decide)))

/-- An entry over another. -/
theorem E4.entry {s t : State} {base : Addr} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hU : Unch base eW s.mem t.mem)
    (h : Z23 s) {x y : Fin p} (hx : Hd 0 8 t ⟨102, 0, 1⟩ x) (hy : Hd 0 8 t ⟨102, 1, 1⟩ y) : E4 x y t := by
  obtain ⟨x', y', h⟩ := h
  have key (l : Nat) (hl : l < 4) (h2 : 2 ≤ l) {z : Fin p} (h : Hd 0 8 s ⟨102, l, 1⟩ z) : Hd 0 8 t ⟨102, l, 1⟩ z :=
    hd_unch hs ht hU ⟨(by decide : 32 ≤ 102), (by decide : 102 ≤ 126), hl⟩ (fun w hw j hj => by
      simp only [eW, w4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      dsimp only
      rcases hw with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl) <;>
        dsimp only <;> omega) h
  exact lt4 hx hy (key 2 (by decide) (by decide) (h 2 (by decide))) (key 3 (by decide) (by decide) (h 3 (by decide)))

section
variable {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ : State}

theorem E4.vs {s t : State} (hs : s.gpr .rdi = base) (v : Vs par s t) {x y : Fin p} (h : E4 x y s) : E4 x y t :=
  h.unch hs (by rw [v.gpr]; exact hs) (W := [(2496, 800)]) (by have := v.mem; rw [hs] at this; exact this) (by simp)

/-- Five doublings. -/
theorem vdbls_ok (hL : VLay K size) (hV : (2240, 1296) ∈ V) (hC : Law Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0)
    (hP : onCurve Cv P = true) {v : Prop} {e : Nat} {s : State} (h : VFr K base size V P k s₀ s) {x y : Fin p} (hz : E4 x y s)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (h11 : s.gpr .r11 = BitVec.ofNat 64 5) (hA : Acc accK 0 (mul e P) v s) :
    WP isa (.loop (.seq dblC (.block [.alu .sub .r11 (.imm 1)])) .ne) s fun t => VFr K base size V P k s₀ t ∧ E4 x y t ∧
      t.gpr .r10 = base + BitVec.ofNat 64 3296 ∧ t.gpr .rbx = s.gpr .rbx ∧ Acc accK 0 (mul (32 * e) P) v t := by
  refine countLoop_ok (n := 5) (Inv := fun i t => VFr K base size V P k s₀ t ∧ E4 x y t ∧ t.gpr .r10 = base + BitVec.ofNat 64 3296 ∧
    t.gpr .rbx = s.gpr .rbx ∧ t.gpr .r11 = BitVec.ofNat 64 i ∧ Acc accK 0 (mul (2 ^ (5 - i) * e) P) v t)
    (fun i a h1 h5 ⟨Fa, za, a10, ab, a11, X, Y, Z, hX, hQ⟩ => ?_)
    (fun t ⟨Ft, zt, t10, tb, _, h⟩ => ⟨Ft, zt, t10, tb, h⟩) (by decide)
    ⟨h, hz, h10, rfl, h11, by rw [show 2 ^ (5 - 5) * e = e by omega]; exact hA⟩
  refine WP.seq (WP.mono (dbl_ok (Fa.ctx hL a10) hX rfl rfl rfl) fun b ⟨vb, hb⟩ => ?_)
  have Fb := Fa.vs hL hV vb
  refine WP.mono (vk rfl (dec11_ok b h1 h5 (by rw [vb.gpr]; exact a11))) fun t ⟨⟨⟨t11, tz, tm⟩, kt⟩, tv⟩ => ?_
  have Ft := Fb.next hL hV (W := []) (t := t) (by rw [tm]; exact Unch.refl _ _ _) (kt.mono (by decide)) (by simp)
  refine ⟨⟨Ft, ?_, by rw [kt.gpr _ (by decide), vb.gpr]; exact a10, by rw [kt.gpr _ (by decide), vb.gpr]; exact ab, t11, _, _, _,
    holds_vk tv tm (kt.gpr _ (by decide)) hb, fun hv => ?_⟩, tz⟩
  · exact holds_vk tv tm (kt.gpr _ (by decide)) (za.vs Fa.scr.rdi vb)
  · have := dbl_pt hC ha h2 (hC.onCurve_mul hP (2 ^ (5 - i) * e)) (hQ hv) rfl rfl rfl
    rwa [hC.add_mul_mul hP, show 2 ^ (5 - i) * e + 2 ^ (5 - i) * e = 2 ^ (5 - (i - 1)) * e by
      rw [show 5 - (i - 1) = 5 - i + 1 by omega, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]] at this

theorem ptr_ok (s : State) (l : List Instr) (Q : State → Prop)
    (h : ∀ t, t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 → t.mem = s.mem → KeepRegs [.r10] s t →
      (∀ r k, (envOf t).v r k = (envOf s).v r k) → WP isa (.block l) t Q) : WP isa (.block (ptr ++ l)) s Q := by
  rw [WP.block_append_iff]
  have : WP isa (.block ptr) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
    refine wpk _ ?_ rfl
    unfold ptr
    have e : (BitVec.ofNat 32 KB).signExtend 64 = BitVec.ofNat 64 3296 := by decide
    xrun [e]
  exact WP.mono (vk rfl this) fun t ⟨⟨⟨a, b⟩, c⟩, d⟩ => h t a b c d

theorem r11_ok (s : State) : WP isa (.block [.mov32 .r11 (.imm 5)]) s fun t =>
    (t.gpr .r11 = BitVec.ofNat 64 5 ∧ t.mem = s.mem) ∧ KeepRegs [.r11] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- The loop's invariant at `rbx = j`. -/
structure VInv (K : JacWinCfg) (base : Addr) (size : Nat) (V : List (Nat × Nat)) (P : Point Cv) (k : Nat) (s₀ : State) (j : Nat) (t : State) :
    Prop where
  fr : VFr K base size V P k s₀ t
  z : Z23 t
  rbx : t.gpr .rbx = BitVec.ofNat 64 j
  ptr : t.gpr .r10 = base + BitVec.ofNat 64 3296
  acc : Acc accS 4 (mul (OddWin.oS K.J k j) P) (KIn k) t

theorem vstep_ok (hL : VLay K size) (hV : (2240, 1296) ∈ V) (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (h2 : (2 : Fe Cv) ≠ 0)
    (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) (hone : K.one < 2 ^ (64 * K.M.n)) {j : Nat} (hj1 : 1 ≤ j) (hjJ : j < K.J)
    {s : State} (h : VInv K base size V P k s₀ j s) :
    WP isa (step K).inline s fun t => VInv K base size V P k s₀ (j - 1) t ∧ t.zf = some (decide (j - 1 = 0)) := by
  obtain ⟨X, Y, Z, hX, hQ⟩ := h.acc
  have hJ := hL.lay
  have hz := hL.sz
  have e0 : (step K).inline = .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.digitO ++ K.selectA)) (.seq (.block K.tc.negY)
    (.seq (.block (entry K.E.x ++ ptr ++ load SLOTS ++ [.mov32 .r11 (.imm 5)])) (.seq (.loop (.seq dblC (.block [.alu .sub .r11 (.imm 1)])) .ne)
      (.seq addC (.block [.alu .test .rbx (.reg .rbx)]))))) := rfl
  rw [e0, WP.seq_iff]
  have hj4 := hJ.J
  have hV1 := WP.seq_iff.1 (vent_ok hL hV h.fr hone hj1 (by omega) h.rbx)
  refine WP.mono hV1 fun a ha' => WP.seq (WP.mono ha' ?_)
  clear ha' a
  intro a ⟨Fa, ab, Ua, hE⟩
  have hdi := h.fr.scr.rdi
  have adi := Fa.scr.rdi
  have hlw := hL.loopW
  have Ka : Holds 0 8 a accS fun i => accX X Y Z (i + 4) := holds_unch hdi adi Ua (fun w hw => by have := hlw w hw; omega) (by decide) hX
  obtain ⟨xa, ya, za⟩ := h.z
  have Za := za.unch hdi adi Ua fun w hw => by have := hlw w hw; omega
  -- the entry into its slot, and the accumulator into the registers
  have hT := hJ.T_mem
  have sx := hL.sl _ hT.1
  have sy := hL.sl _ hT.2.1
  have ey : K.E.y = K.E.x + 48 := by show K.T + 8 * K.M.n = K.T + 48; rw [hL.n6]
  have lx := hJ.le hT.2.1
  rw [hL.n6, ey] at lx
  rw [ey] at sy
  apply WP.seq
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (entry_ok Fa.scr hz (a := K.E.x) (by omega) (by omega)) fun b ⟨⟨bx, bY, Ub⟩, kb⟩ => ?_
  have Fb := Fa.next hL hV Ub (kb.mono (by decide)) (by simp [eW, w4])
  have bdi := Fb.scr.rdi
  have Eb := E4.entry adi bdi Ub ⟨xa, ya, Za⟩ bx bY
  have Kb : Holds 0 8 b accS fun i => accX X Y Z (i + 4) :=
    holds_unch adi bdi Ub (by simp [eW, w4]) (by decide) Ka
  refine ptr_ok b _ _ fun c c10 cm kc cv => ?_
  have Fc := Fb.next hL hV (W := []) (t := c) (by rw [cm]; exact Unch.refl _ _ _) (kc.mono (by decide)) (by simp)
  rw [bdi] at c10
  have Ec : E4 _ _ c := holds_vk cv cm (kc.gpr _ (by decide)) Eb
  have Kc := holds_vk cv cm (kc.gpr _ (by decide)) Kb
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (by decide) (Fc.ctx hL c10) Kc load_chk) fun d ⟨⟨_, rd⟩, Kd⟩ => ?_
  have vd := rd.vs (Fc.ctx hL c10).small
  have Fd := Fc.vs hL hV vd
  have Ed := Ec.vs Fc.scr.rdi vd
  refine WP.mono (vk rfl (r11_ok d)) fun e ⟨⟨⟨e11, em⟩, ke⟩, ev⟩ => ?_
  have Fe := Fd.next hL hV (W := []) (t := e) (by rw [em]; exact Unch.refl _ _ _) (ke.mono (by decide)) (by simp)
  have Ee : E4 _ _ e := holds_vk ev em (ke.gpr _ (by decide)) Ed
  have Ke := holds_vk ev em (ke.gpr _ (by decide)) Kd
  have Ke' : Holds 0 8 e accK (accX X Y Z) := holds_le Ke (by decide) (by
    intro i hi
    have hi : i < 10 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [outX, loadO, evF, accX, fin1, Fin.one_mul])
  apply WP.seq
  refine WP.mono (vdbls_ok hL hV hC ha h2 hP Fe Ee (by rw [ke.gpr _ (by decide), vd.gpr]; exact c10) e11 ⟨X, Y, Z, Ke', hQ⟩)
    fun f ⟨Ff, Ef, f10, fb, X1, Y1, Z1, Kf, Qf⟩ => ?_
  -- the addition
  have Kf' : Holds 0 8 f entK (addX X1 Y1 Z1 (Fin.ofNat p (wordsVal a.mem base K.E.x 6)) (Fin.ofNat p (wordsVal a.mem base (K.E.x + 48) 6))) := by
    intro i hi
    have hi : i < 10 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Kf 4 (by decide)
    · exact Kf 5 (by decide)
    · exact Kf 6 (by decide)
    · exact Kf 7 (by decide)
    · exact Kf 8 (by decide)
    · exact Kf 9 (by decide)
    · exact Ef 0 (by decide)
    · exact Ef 1 (by decide)
    · exact Ef 2 (by decide)
    · exact Ef 3 (by decide)
  apply WP.seq
  refine WP.mono (add_ok (Ff.ctx hL f10) Kf' rfl rfl rfl rfl rfl) fun g ⟨vg, Kg⟩ => ?_
  have Fg := Ff.vs hL hV vg
  have Eg := Ef.vs Ff.scr.rdi vg
  have gb : g.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [vg.gpr, fb, ke.gpr _ (by decide), vd.gpr, kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact ab
  refine WP.mono (vk rfl (testRbx_ok g (by omega) gb)) fun t ⟨⟨tz, kt⟩, tv⟩ => ?_
  have Ft := Fg.next hL hV (W := []) (t := t) (by rw [kt.2.1]; exact Unch.refl _ _ _) ((Keeps.regs kt).mono (by decide)) (by simp)
  have Et : E4 _ _ t := holds_vk tv kt.2.1 (kt.1 _ (by decide)) Eg
  have Kt := holds_vk tv kt.2.1 (kt.1 _ (by decide)) Kg
  have Kt' : Holds 0 8 t accS fun i => accX _ _ _ (i + 4) := fun i hi => by
    have hi : i < 6 := hi
    have := Kt (i + 4) (show i + 4 < 10 by omega)
    rwa [show accA.getD (i + 4) .zero = accS.getD i .zero from rfl] at this
  have hb : t.gpr .rbx = BitVec.ofNat 64 (j - 1) := (kt.1 _ (by decide)).trans gb
  have h10 : t.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [kt.1 _ (by decide), vg.gpr]; exact f10
  refine ⟨⟨Ft, ⟨_, _, Et⟩, hb, h10, ⟨_, _, _, Kt', fun hv => ?_⟩⟩, tz⟩
  exact add_pt hC ha hO h2 hP hP0 (by decide +kernel) (by decide +kernel) (by decide +kernel) hv.1 hv.2.1 hv.2.2 (by omega)
      (by rw [show j - 1 + 1 = j by omega]; exact Qf hv) hE rfl rfl rfl rfl rfl

end

end VG.Proof.Fe48.X86_64.P384
