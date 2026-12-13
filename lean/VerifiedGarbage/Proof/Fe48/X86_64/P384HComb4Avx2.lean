module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Avx2N
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4Avx2
import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Weierstrass.HambTwo
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide

/-!
# P-384 on x86-64 with AVX2: `[k]G` by the signed comb of four rounds

`Impl/Fe48/X86_64/P384HComb4Avx2.lean`'s blocks between products, checked with bounds above and below (`FldA.lean`), and
what they compute.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Avx2.HComb4

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384 VG.Proof.Fe48.X86_64.P384.Avx2N
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb4 (g0 g1 g2 g3 g4 g5 d0 d1 d2 d3 d4 d5 q0 q1 q2 q3 acc first)
open VG.Spec.P384 (p)
open VG.Proof.Weierstrass.OddComb (J3)

attribute [local irreducible] VG.Spec.P384.p

/-! ## The step -/

/-- The blocks' parameters: the products' constants, and stores to the slots from `SE` to `ST`, from `U0` to `U3`, and the
products' own. -/
def parG : Par := { parN with zs := (4096, 1024) :: (par0 .avx2).zs }

theorem parG_sub : SubZ parG.zs Avx2.zones := by decide

theorem prodsG : ProdsA parG p 8 63 U 7 Avx2.zones Avx2N.sqN Avx2N.mlN := prodsN parG_sub

/-- The accumulators `[ZZ, ZZZ, Y, X]` in slots `SA` and `SB`. -/
def accK : List EntA := [⟨110, 0, 1, 0⟩, ⟨110, 1, 1, 0⟩, ⟨110, 2, 1, 1⟩, ⟨110, 3, 1, 3⟩, ⟨118, 0, 1, 0⟩, ⟨118, 1, 1, 0⟩, ⟨118, 2, 1, 1⟩, ⟨118, 3, 1, 3⟩]
/-- And the entries `(x, y)` of chain A in slot `SE` and of chain B in slot `U3`. -/
def stK : List EntA := accK ++ [⟨102, 0, 1, 0⟩, ⟨102, 1, 1, 1⟩, ⟨184, 0, 1, 0⟩, ⟨184, 1, 1, 1⟩]

def g0O : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨5, 1, false⟩]⟩, ⟨63, 0, [⟨8, 1, false⟩]⟩, ⟨63, 1, [⟨9, 1, false⟩]⟩, ⟨63, 2, [⟨10, 1, false⟩]⟩, ⟨63, 3, [⟨11, 1, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨118, 0, [⟨4, 1, false⟩]⟩, ⟨118, 1, [⟨5, 1, false⟩]⟩, ⟨118, 2, [⟨6, 1, false⟩]⟩, ⟨118, 3, [⟨7, 1, false⟩]⟩]
def g1O : List Out := [⟨0, 0, [⟨0, 1, false⟩, ⟨7, 1, true⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨11, 1, true⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩, ⟨10, 1, true⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩, ⟨126, 0, [⟨0, 1, false⟩, ⟨7, 1, true⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩, ⟨11, 1, true⟩]⟩, ⟨126, 3, [⟨3, 1, false⟩, ⟨10, 1, true⟩]⟩]
def g2O : List Out := [⟨0, 0, [⟨12, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨14, 1, false⟩]⟩, ⟨63, 0, [⟨0, 1, false⟩]⟩, ⟨63, 1, [⟨0, 1, false⟩]⟩, ⟨63, 2, [⟨0, 1, false⟩]⟩, ⟨63, 3, [⟨2, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩, ⟨126, 1, [⟨13, 1, false⟩]⟩, ⟨126, 3, [⟨15, 1, false⟩]⟩, ⟨160, 1, [⟨1, 1, false⟩]⟩, ⟨160, 2, [⟨2, 1, false⟩]⟩, ⟨160, 3, [⟨3, 1, false⟩]⟩]
def g3O : List Out := [⟨0, 0, [⟨9, 1, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨5, 1, false⟩]⟩, ⟨63, 0, [⟨13, 1, false⟩]⟩, ⟨63, 1, [⟨13, 1, false⟩]⟩, ⟨63, 2, [⟨0, 1, false⟩]⟩, ⟨63, 3, [⟨0, 1, false⟩]⟩, ⟨110, 0, [⟨2, 1, false⟩]⟩, ⟨110, 1, [⟨0, 1, false⟩, ⟨1, 3, false⟩, ⟨12, 1, true⟩]⟩, ⟨110, 3, [⟨0, 1, true⟩, ⟨1, 2, true⟩, ⟨12, 1, false⟩]⟩, ⟨118, 1, [⟨7, 1, false⟩]⟩, ⟨118, 2, [⟨8, 1, false⟩]⟩, ⟨126, 1, [⟨10, 1, false⟩]⟩, ⟨126, 3, [⟨11, 1, false⟩]⟩, ⟨160, 3, [⟨14, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩]⟩]
def g4O : List Out := [⟨0, 0, [⟨9, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨8, 1, false⟩]⟩, ⟨0, 3, [⟨10, 1, false⟩]⟩, ⟨63, 0, [⟨5, 1, false⟩]⟩, ⟨63, 1, [⟨12, 1, false⟩]⟩, ⟨63, 2, [⟨12, 1, false⟩]⟩, ⟨63, 3, [⟨0, 3, false⟩, ⟨11, 1, true⟩, ⟨12, 1, false⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨2, 1, false⟩]⟩, ⟨110, 2, [⟨3, 1, false⟩]⟩, ⟨110, 3, [⟨6, 1, false⟩]⟩, ⟨118, 0, [⟨1, 1, false⟩]⟩, ⟨118, 3, [⟨0, 2, true⟩, ⟨11, 1, false⟩, ⟨12, 1, true⟩]⟩]
def g5O : List Out := [⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨0, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨118, 3, [⟨9, 1, false⟩]⟩]

def tailB : List Blk := [.lin g1O g1, .sqr, .lin g2O g2, .mul, .lin g3O g3, .mul, .lin g4O g4, .mul, .lin g5O g5]
def stepB : List Blk := .lin g0O g0 :: .mul :: tailB

theorem step_run : RunA parG 8 63 7 40 Avx2.zones stK stepB accK := by decide +kernel

/-- The accumulators' values, `[Z², Z³, Y, X]` of each. -/
def accV (A B : J3 p) (i : Nat) : Fin p :=
  match i with
  | 0 => A.Z * A.Z
  | 1 => A.Z * A.Z * A.Z
  | 2 => A.Y
  | 3 => A.X
  | 4 => B.Z * B.Z
  | 5 => B.Z * B.Z * B.Z
  | 6 => B.Y
  | _ => B.X

/-- And the entries'. -/
def stV (A B : J3 p) (xa ya xb yb : Fin p) (i : Nat) : Fin p :=
  if i < 8 then accV A B i else match i with
  | 8 => xa
  | 9 => ya
  | 10 => xb
  | _ => yb

/-- A step's values: the mixed additions of the entries to the accumulators. -/
theorem stepX (A B : J3 p) (xa ya xb yb : Fin p) : ∀ i < 8, seqX (stV A B xa ya xb yb) stepB i =
    accV (A.next (A.Z * A.Z * A.Z * ya - A.Y) (A.Z * A.Z * xa - A.X)) (B.next (B.Z * B.Z * B.Z * yb - B.Y) (B.Z * B.Z * xb - B.X)) i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X1, Y1, Z1⟩ := B
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [stepB, tailB, seqX, Blk.val, outX, g0O, g1O, g2O, g3O, g4O, g5O, evF, ml4, sq4, List.getD_cons_zero, List.getD_cons_succ, stV, accV,
      J3.next, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-! ## The doublings -/

/-- The accumulators, and `1` in lane 0 of the slot at `ONE`. -/
def dK : List EntA := accK ++ [⟨192, 0, 1, 0⟩]

def d0O : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨2, 2, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨6, 2, false⟩]⟩, ⟨63, 0, [⟨8, 1, false⟩]⟩, ⟨63, 1, [⟨2, 2, false⟩]⟩, ⟨63, 2, [⟨8, 1, false⟩]⟩, ⟨63, 3, [⟨6, 2, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨118, 0, [⟨4, 1, false⟩]⟩, ⟨118, 1, [⟨5, 1, false⟩]⟩, ⟨118, 2, [⟨6, 1, false⟩]⟩, ⟨118, 3, [⟨7, 1, false⟩]⟩]
def d1O : List Out := [⟨0, 0, [⟨0, 1, true⟩, ⟨7, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨6, 2, false⟩]⟩, ⟨0, 3, [⟨1, 1, false⟩]⟩, ⟨63, 0, [⟨0, 1, false⟩, ⟨7, 1, false⟩]⟩, ⟨63, 1, [⟨1, 1, false⟩]⟩, ⟨63, 2, [⟨1, 1, false⟩]⟩, ⟨63, 3, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩, ⟨160, 2, [⟨2, 1, false⟩]⟩, ⟨160, 3, [⟨3, 1, false⟩]⟩]
def d2O : List Out := [⟨0, 0, [⟨9, 1, false⟩, ⟨10, 1, true⟩]⟩, ⟨0, 1, [⟨9, 1, false⟩]⟩, ⟨0, 2, [⟨8, 2, false⟩]⟩, ⟨0, 3, [⟨11, 1, false⟩]⟩, ⟨63, 0, [⟨9, 1, false⟩, ⟨10, 1, false⟩]⟩, ⟨63, 1, [⟨11, 1, false⟩]⟩, ⟨63, 2, [⟨11, 1, false⟩]⟩, ⟨63, 3, [⟨6, 1, false⟩]⟩, ⟨110, 1, [⟨4, 1, false⟩]⟩, ⟨110, 2, [⟨5, 1, false⟩]⟩, ⟨118, 1, [⟨7, 1, false⟩]⟩, ⟨118, 2, [⟨8, 1, false⟩]⟩, ⟨168, 0, [⟨0, 1, false⟩]⟩, ⟨168, 1, [⟨1, 1, false⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩]⟩]
def d3O : List Out := [⟨0, 0, [⟨8, 3, false⟩]⟩, ⟨0, 1, [⟨0, 3, false⟩]⟩, ⟨0, 2, [⟨10, 1, false⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩]⟩, ⟨63, 0, [⟨8, 3, false⟩]⟩, ⟨63, 1, [⟨0, 3, false⟩]⟩, ⟨63, 2, [⟨4, 1, false⟩]⟩, ⟨63, 3, [⟨6, 1, false⟩]⟩, ⟨102, 2, [⟨8, 3, false⟩]⟩, ⟨102, 3, [⟨0, 3, false⟩]⟩, ⟨110, 2, [⟨5, 1, false⟩]⟩, ⟨118, 2, [⟨7, 1, false⟩]⟩, ⟨168, 1, [⟨9, 1, false⟩]⟩, ⟨168, 2, [⟨10, 1, false⟩]⟩, ⟨168, 3, [⟨11, 1, false⟩]⟩, ⟨176, 1, [⟨1, 1, false⟩]⟩, ⟨176, 2, [⟨2, 1, false⟩]⟩, ⟨176, 3, [⟨3, 1, false⟩]⟩]
def d4O : List Out := [⟨0, 0, [⟨9, 1, false⟩]⟩, ⟨0, 1, [⟨12, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨5, 1, false⟩]⟩, ⟨63, 0, [⟨6, 1, false⟩]⟩, ⟨63, 1, [⟨7, 1, false⟩]⟩, ⟨63, 2, [⟨0, 1, true⟩, ⟨8, 3, false⟩]⟩, ⟨63, 3, [⟨1, 1, true⟩, ⟨11, 3, false⟩]⟩, ⟨110, 0, [⟨10, 1, false⟩]⟩, ⟨110, 1, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨0, 1, false⟩, ⟨8, 2, true⟩]⟩, ⟨118, 0, [⟨13, 1, false⟩]⟩, ⟨118, 1, [⟨3, 1, false⟩]⟩, ⟨118, 3, [⟨1, 1, false⟩, ⟨11, 2, true⟩]⟩]
def d5O : List Out := [⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨0, 1, true⟩, ⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨6, 1, false⟩]⟩, ⟨118, 0, [⟨7, 1, false⟩]⟩, ⟨118, 1, [⟨8, 1, false⟩]⟩, ⟨118, 2, [⟨1, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨118, 3, [⟨9, 1, false⟩]⟩]

def dblB : List Blk := [.lin d0O d0, .mul, .lin d1O d1, .mul, .lin d2O d2, .mul, .lin d3O d3, .mul, .lin d4O d4, .mul, .lin d5O d5]

theorem dbl_run : RunA parG 8 63 7 40 Avx2.zones dK dblB accK := by decide +kernel

/-- The accumulators' values, and `1`. -/
def dV (A B : J3 p) (i : Nat) : Fin p := if i < 8 then accV A B i else 1

/-- A joint doubling's values. -/
theorem dblX (A B : J3 p) : ∀ i < 8, seqX (dV A B) dblB i = accV A.dbl B.dbl i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X1, Y1, Z1⟩ := B
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dblB, seqX, Blk.val, outX, d0O, d1O, d2O, d3O, d4O, d5O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, dV, accV,
      J3.dbl, VG.Proof.Weierstrass.dblJF, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add,
      Fin.one_mul]
  all_goals grind -lia

/-- A doubling of the second accumulator. -/
def q0O : List Out := [⟨0, 0, [⟨6, 2, false⟩]⟩, ⟨0, 1, [⟨4, 1, true⟩, ⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨6, 2, false⟩]⟩, ⟨0, 3, [⟨7, 2, false⟩]⟩, ⟨63, 0, [⟨6, 2, false⟩]⟩, ⟨63, 1, [⟨4, 1, false⟩, ⟨7, 1, false⟩]⟩, ⟨63, 2, [⟨6, 2, false⟩]⟩, ⟨63, 3, [⟨7, 2, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨118, 0, [⟨4, 1, false⟩]⟩, ⟨118, 1, [⟨5, 1, false⟩]⟩, ⟨118, 2, [⟨6, 1, false⟩]⟩, ⟨118, 3, [⟨7, 1, false⟩]⟩]
def q1O : List Out := [⟨0, 0, [⟨11, 1, false⟩]⟩, ⟨0, 1, [⟨10, 2, false⟩]⟩, ⟨0, 2, [⟨8, 1, false⟩]⟩, ⟨0, 3, [⟨1, 3, false⟩]⟩, ⟨63, 0, [⟨0, 1, false⟩]⟩, ⟨63, 1, [⟨0, 1, false⟩]⟩, ⟨63, 2, [⟨0, 1, false⟩]⟩, ⟨63, 3, [⟨1, 3, false⟩]⟩, ⟨102, 2, [⟨1, 3, false⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩]
def q2O : List Out := [⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨1, 1, false⟩]⟩, ⟨63, 0, [⟨9, 1, false⟩]⟩, ⟨63, 1, [⟨10, 1, false⟩]⟩, ⟨63, 2, [⟨0, 3, false⟩, ⟨3, 1, true⟩]⟩, ⟨63, 3, [⟨9, 1, false⟩]⟩, ⟨110, 0, [⟨5, 1, false⟩]⟩, ⟨110, 1, [⟨6, 1, false⟩]⟩, ⟨110, 2, [⟨7, 1, false⟩]⟩, ⟨110, 3, [⟨8, 1, false⟩]⟩, ⟨118, 0, [⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨0, 2, true⟩, ⟨3, 1, false⟩]⟩]
def q3O : List Out := [⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨0, 1, false⟩]⟩, ⟨118, 2, [⟨1, 1, true⟩, ⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨9, 1, false⟩]⟩]

def dbl3B : List Blk := [.lin q0O q0, .mul, .lin q1O q1, .mul, .lin q2O q2, .mul, .lin q3O q3]

theorem dbl3_run : RunA parG 8 63 7 40 Avx2.zones accK dbl3B accK := by decide +kernel

theorem dbl3X (A B : J3 p) : ∀ i < 8, seqX (accV A B) dbl3B i = accV A B.dbl i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X1, Y1, Z1⟩ := B
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dbl3B, seqX, Blk.val, outX, q0O, q1O, q2O, q3O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, accV,
      J3.dbl, VG.Proof.Weierstrass.dblJF, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1,
      fin2, fin3, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-! ## The first entries -/

def accO : List Out := [⟨118, 0, [⟨2, 1, false⟩]⟩, ⟨118, 1, [⟨2, 1, false⟩]⟩, ⟨118, 2, [⟨1, 1, false⟩]⟩, ⟨118, 3, [⟨0, 1, false⟩]⟩]
def firstO : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩]

/-- An entry `(x, y)` in slot `SE`, and `1`. -/
def eK : List EntA := [⟨102, 0, 1, 0⟩, ⟨102, 1, 1, 1⟩, ⟨192, 0, 1, 0⟩]

theorem acc_chk : linChkA parG 8 40 eK (accO.map fun o => { o with b := 118 }) (acc Impl.Fe48.X86_64.P384.Avx2.HComb4.SB) = some () := by
  decide +kernel
theorem accA_chk : linChkA parG 8 40 eK (accO.map fun o => { o with b := 110 }) (acc Impl.Fe48.X86_64.P384.Avx2.HComb4.SA) = some () := by
  decide +kernel

/-- Both entries, chain A's in slot `SE` and chain B's in slot `U3`. -/
def fK : List EntA := [⟨102, 0, 1, 0⟩, ⟨102, 1, 1, 1⟩, ⟨184, 0, 1, 0⟩, ⟨184, 1, 1, 1⟩]

theorem first_chk : linChkA parG 8 40 fK firstO first = some () := by decide +kernel

/-- The first madds' factors, `[x_A, y_A, x_B, y_B]`, and the accumulators. -/
def tK : List EntA := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 1⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 1⟩] ++ accK

theorem tail_run : RunA parG 8 63 7 40 Avx2.zones tK tailB accK := by decide +kernel

/-- The values after the first product of a step: `[U₂_A, S₂_A, U₂_B, S₂_B]`, then the accumulators. -/
def tV (A B : J3 p) (ua sa ub sb : Fin p) (i : Nat) : Fin p :=
  match i with
  | 0 => ua
  | 1 => sa
  | 2 => ub
  | 3 => sb
  | i + 4 => accV A B i

/-- The rest of a step's values. -/
theorem tailX (A B : J3 p) (ua sa ub sb : Fin p) : ∀ i < 8, seqX (tV A B ua sa ub sb) tailB i =
    accV (A.next (sa - A.Y) (ua - A.X)) (B.next (sb - B.Y) (ub - B.X)) i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X1, Y1, Z1⟩ := B
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [tailB, seqX, Blk.val, outX, g1O, g2O, g3O, g4O, g5O, evF, ml4, sq4, List.getD_cons_zero, List.getD_cons_succ, tV, accV,
      J3.next, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-! ## The sum

`P384HCombAvx2.lean`'s blocks, with `ρ = 1`: `Wide.lean`'s, with the second factors in their slots. -/

/-- The second factors at place `63`. -/
def mo (l : List Out) : List Out := l.map fun o => if o.b = 8 then { o with b := 63 } else o

theorem outX_mo {m : Nat} [NeZero m] (x : Nat → Fin m) (l : List Out) : outX x (mo l) = outX x l := by
  funext i
  unfold outX mo
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some o => by_cases h : o.b = 8 <;> simp [h]

def uA' : List Blk := [.lin (mo (Wide.u0O 8 102)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum0 8 SLOTS), .mul, .lin (mo (Wide.u1O 8 102)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum1 8 SLOTS), .mul]
def uB' : List Blk := [.lin (mo (Wide.u2O 8 102)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum2 8 SLOTS), .mul, .lin (mo (Wide.u3O 8 102)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum3 8 SLOTS), .mul,
  .lin (mo (Wide.u4O 8)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum4 8 SLOTS), .mul]

/-- Between the sum's two parts: `[U₁, S₁, U₂, S₂]`'s products, `U₁` and `S₁` in slot `ST`, and `P` and `R` in slot `SE`. -/
def uMA : List EntA := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩, ⟨126, 0, 1, 0⟩, ⟨126, 1, 1, 0⟩, ⟨102, 0, 1, 1⟩, ⟨102, 1, 1, 1⟩]

theorem uA_run : RunA parG 8 63 7 40 Avx2.zones accK uA' uMA := by decide +kernel
theorem uB_run : RunA parG 8 63 7 40 Avx2.zones (uMA ++ [⟨63, 1, 1, 0⟩]) uB' one4A := by decide +kernel

theorem seqX_uA {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x uA' = seqX x (Wide.uA 8 102 SLOTS) := by
  simp only [uA', Wide.uA, seqX, Blk.val, outX_mo]
theorem seqX_uB {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x uB' = seqX x (Wide.uB 8 102 SLOTS) := by
  simp only [uB', Wide.uB, seqX, Blk.val, outX_mo]

end VG.Proof.Fe48.X86_64.P384.Avx2.HComb4
