module

-- separate module: the comb's proof, apart from the signature's (VerifiedAvx2), whose literal and checks it need not rebuild

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Avx2N
import VerifiedGarbage.Proof.Fe48.X86_64.P384SelT4
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4Avx2
import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Weierstrass.HambTwo
public import VerifiedGarbage.Proof.Weierstrass.HambFour
public import VerifiedGarbage.Proof.P384.HComb64
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombAvx2
import VerifiedGarbage.Proof.Fe48.X86_64.Joint
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Syms
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN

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
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb4 (g0 g1 g2 g3 g4 g5 d0 d1 d2 d3 d4 d5 acc ixc copyUp)
open VG.Spec.P384 (p)
open VG.Proof.Weierstrass.OddComb (J3)
open VG.Proof.Fe48.X86_64.Comb (t1)

attribute [local irreducible] VG.Spec.P384.p

/-! ## The step -/

/-- The blocks' parameters: the products' constants, and stores to the slots from `SE` to `ST`, from `U0` to `U3`, and the
products' own. -/
def parG : Par := { parN with zs := (4096, 1024) :: (par0 .avx2).zs }

theorem parG_sub : SubZ parG.zs Avx2.zones := by decide

theorem prodsG : ProdsA parG p 8 63 U 7 Avx2.zones Avx2N.sqN Avx2N.mlN := prodsN parG_sub

/-- The accumulators `[ZZ, ZZZ, Y, X]` in slots `SA` and `SB`. -/
def accK : List EntN := [⟨110, 0, 1, 0⟩, ⟨110, 1, 1, 0⟩, ⟨110, 2, 1, 1⟩, ⟨110, 3, 1, 3⟩, ⟨118, 0, 1, 0⟩, ⟨118, 1, 1, 0⟩, ⟨118, 2, 1, 1⟩, ⟨118, 3, 1, 3⟩]
/-- The entries `(x, y)` of chain A in slot `SE` and of chain B in slot `U3`, and the accumulators. -/
def stK : List EntN := [⟨102, 0, 1, 0⟩, ⟨102, 1, 1, 1⟩, ⟨184, 0, 1, 0⟩, ⟨184, 1, 1, 1⟩] ++ accK

def g0O : List Out := [⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨8, 1, false⟩]⟩, ⟨0, 3, [⟨9, 1, false⟩]⟩, ⟨63, 0, [⟨0, 1, false⟩]⟩, ⟨63, 1, [⟨1, 1, false⟩]⟩, ⟨63, 2, [⟨2, 1, false⟩]⟩, ⟨63, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩]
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
  match i with
  | 0 => xa
  | 1 => ya
  | 2 => xb
  | 3 => yb
  | i + 4 => accV A B i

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
def dK : List EntN := accK ++ [⟨192, 0, 1, 0⟩]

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

/-- Chain A's accumulator, copied to slot `ST`. -/
def aK : List EntN := [⟨126, 0, 1, 0⟩, ⟨126, 1, 1, 0⟩, ⟨126, 2, 1, 1⟩, ⟨126, 3, 1, 3⟩]

/-- The copy: the accumulators and `1` kept, and chain A's accumulator to slot `ST`. -/
def saveO : List Out := [⟨110, 0, t1 0⟩, ⟨110, 1, t1 1⟩, ⟨110, 2, t1 2⟩, ⟨110, 3, t1 3⟩, ⟨118, 0, t1 4⟩, ⟨118, 1, t1 5⟩, ⟨118, 2, t1 6⟩,
  ⟨118, 3, t1 7⟩, ⟨192, 0, t1 8⟩, ⟨126, 0, t1 0⟩, ⟨126, 1, t1 1⟩, ⟨126, 2, t1 2⟩, ⟨126, 3, t1 3⟩]
def saveB : List Blk := [.lin saveO Impl.Fe48.X86_64.P384.Avx2.HComb4.saveA]

theorem save_run : RunA parG 8 63 7 40 Avx2.zones dK saveB (dK ++ aK) := by decide +kernel

/-- `O`, and the copy of chain A's accumulator, at `j`, kept. -/
def carryO (O : List Out) (j : Nat) : List Out := O ++ [⟨126, 0, t1 j⟩, ⟨126, 1, t1 (j + 1)⟩, ⟨126, 2, t1 (j + 2)⟩, ⟨126, 3, t1 (j + 3)⟩]

/-- The joint doubling, with the copy kept. -/
def dblC : List Blk := [.lin (carryO d0O 9) d0, .mul, .lin (carryO d1O 12) d1, .mul, .lin (carryO d2O 12) d2, .mul, .lin (carryO d3O 12) d3, .mul,
  .lin (carryO d4O 14) d4, .mul, .lin (carryO d5O 10) d5]

theorem dblC_run : RunA parG 8 63 7 40 Avx2.zones (dK ++ aK) dblC (accK ++ aK) := by decide +kernel

/-- Chain A's accumulator back from the copy, and chain B's kept. -/
def restO : List Out := [⟨110, 0, t1 8⟩, ⟨110, 1, t1 9⟩, ⟨110, 2, t1 10⟩, ⟨110, 3, t1 11⟩, ⟨118, 0, t1 4⟩, ⟨118, 1, t1 5⟩, ⟨118, 2, t1 6⟩,
  ⟨118, 3, t1 7⟩]
def restB : List Blk := [.lin restO Impl.Fe48.X86_64.P384.Avx2.HComb4.restA]

theorem rest_run : RunA parG 8 63 7 40 Avx2.zones (accK ++ aK) restB accK := by decide +kernel

/-- The values after the copy. -/
def sV (A B : J3 p) (i : Nat) : Fin p := if i < 9 then dV A B i else accV A B (i - 9)
/-- The values after the joint doubling. -/
def cV (A B : J3 p) (i : Nat) : Fin p := if i < 8 then accV A.dbl B.dbl i else accV A B (i - 8)

theorem saveX (A B : J3 p) : ∀ i < 13, seqX (dV A B) saveB i = sV A B i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [saveB, seqX, Blk.val, outX, saveO, t1, evF, List.getD_cons_zero, List.getD_cons_succ, sV, dV, Bool.cond_false, Nat.reduceLT,
    ite_true, ite_false, Nat.reduceSub, fin1, Fin.zero_add, Fin.one_mul]

theorem dblCX (A B : J3 p) : ∀ i < 12, seqX (sV A B) dblC i = cV A B i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X1, Y1, Z1⟩ := B
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dblC, carryO, t1, List.cons_append, List.nil_append, seqX, Blk.val, outX, d0O, d1O, d2O, d3O, d4O, d5O, evF, ml4,
      List.getD_cons_zero, List.getD_cons_succ, sV, cV, dV, accV, J3.dbl, VG.Proof.Weierstrass.dblJF, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

theorem restX (A B : J3 p) : ∀ i < 8, seqX (cV A B) restB i = accV A B.dbl i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [restB, seqX, Blk.val, outX, restO, t1, evF, List.getD_cons_zero, List.getD_cons_succ, cV, accV, J3.dbl, Bool.cond_false,
    Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, fin1, Fin.zero_add, Fin.one_mul]

/-! ## The first entries -/

def accO : List Out := [⟨118, 0, [⟨2, 1, false⟩]⟩, ⟨118, 1, [⟨2, 1, false⟩]⟩, ⟨118, 2, [⟨1, 1, false⟩]⟩, ⟨118, 3, [⟨0, 1, false⟩]⟩]

/-- An entry `(x, y)` in slot `SE`, and `1`. -/
def eK : List EntN := [⟨102, 0, 1, 0⟩, ⟨102, 1, 1, 1⟩, ⟨192, 0, 1, 0⟩]

theorem acc_chk : linChkA parG 8 40 eK (accO.map fun o => { o with b := 118 }) (acc Impl.Fe48.X86_64.P384.Avx2.HComb4.SB) = some () := by
  decide +kernel
theorem accA_chk : linChkA parG 8 40 eK (accO.map fun o => { o with b := 110 }) (acc Impl.Fe48.X86_64.P384.Avx2.HComb4.SA) = some () := by
  decide +kernel

/-- The first products of a step, `[U₂_A, S₂_A, U₂_B, S₂_B]`, and the accumulators. -/
def tK : List EntN := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 1⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 1⟩] ++ accK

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
def uMA : List EntN := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩, ⟨126, 0, 1, 0⟩, ⟨126, 1, 1, 0⟩, ⟨102, 0, 1, 1⟩, ⟨102, 1, 1, 1⟩]

theorem uA_run : RunA parG 8 63 7 40 Avx2.zones accK uA' uMA := by decide +kernel
theorem uB_run : RunA parG 8 63 7 40 Avx2.zones (uMA ++ [⟨63, 1, 1, 0⟩]) uB' one4A := by decide +kernel

theorem seqX_uA {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x uA' = seqX x (Wide.uA 8 102 SLOTS) := by
  simp only [uA', Wide.uA, seqX, Blk.val, outX_mo]
theorem seqX_uB {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x uB' = seqX x (Wide.uB 8 102 SLOTS) := by
  simp only [uB', Wide.uB, seqX, Blk.val, outX_mo]

/-! ## The working space -/

section
variable {base : Addr}
open VG.Proof.Fe48.X86_64.P384.Avx2.Comb (CR)
open VG.Proof.Mont (word)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Mont.X86_64 (KeepRegs)

/-- The products' constants past `P384CombAvx2.lean`'s: four zero words and `nb`'s. -/
def NbOk (base : Addr) (m : Mem) : Prop := ∀ i < 16, word m base (3520 + 8 * i) = BitVec.ofNat 64 (cstN.getD (28 + i) 0)

/-- `1` in lane 0 of the slot at `ONE`. -/
def OneOk (base : Addr) (m : Mem) : Prop := ∀ i < 8, word m base (5120 + 32 * i) = BitVec.ofNat 64 (if i = 0 then 1 else 0)

theorem OneOk.unch {m m' : Mem} (h : OneOk base m) {W : List (Nat × Nat)} (hU : Unch base W m m') (hW : ∀ w ∈ W, 5376 ≤ w.1 ∨ w.1 + w.2 ≤ 5120) :
    OneOk base m' := fun i hi => by
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega), h i hi]

/-- The masks of `vpshufb` at `MK`. -/
def MkOk (base : Addr) (m : Mem) : Prop := ∀ j < 24, word m base (5376 + 8 * j) = BitVec.ofNat 64 (Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW j)

theorem MkOk.unch {m m' : Mem} (h : MkOk base m) {W : List (Nat × Nat)} (hU : Unch base W m m') (hW : ∀ w ∈ W, 5568 ≤ w.1 ∨ w.1 + w.2 ≤ 5376) :
    MkOk base m' := fun j hj => by
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega), h j hj]

/-- What the blocks need. -/
structure CRN (base : Addr) (s : State) : Prop where
  cr : CR base s
  nb : NbOk base s.mem
  one : OneOk base s.mem
  msk : MkOk base s.mem

theorem NbOk.unch {m m' : Mem} (h : NbOk base m) {W : List (Nat × Nat)} (hU : Unch base W m m') (hW : ∀ w ∈ W, 3648 ≤ w.1 ∨ w.1 + w.2 ≤ 3520) :
    NbOk base m' := fun i hi => by
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega), h i hi]

/-- What the comb's code writes: that of `P384CombAvx2.lean`'s blocks, and the slots from `U0`. -/
def cWN : List (Nat × Nat) := (4096, 1024) :: VG.Proof.Fe48.X86_64.P384.Avx2.Comb.cW

/-- What it keeps. -/
structure CKN (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base cWN s.mem t.mem

theorem CKN.trans {rs : List Reg} {s t u : State} (h : CKN base rs s t) (h' : CKN base rs t u) : CKN base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem CKN.mono {rs rs' : List Reg} {s t : State} (h : CKN base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : CKN base rs' s t := ⟨h.keep.mono hr, h.unch⟩

theorem CKN.regs {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : CKN base rs s t := ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem CKN.of {rs : List Reg} {s t : State} (h : VG.Proof.Fe48.X86_64.P384.Avx2.Comb.CK base rs s t) : CKN base rs s t := ⟨h.keep, h.unch.cover (by decide)⟩

theorem CKN.vs {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs parG s t) : CKN base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

theorem CRN.ck {rs : List Reg} {s t : State} (h : CRN base s) (k : CKN base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CRN base t :=
  ⟨⟨h.cr.scr.of_keepRegs k.keep hr.1, h.cr.kok.unch k.unch (by decide), (k.keep.gpr _ hr.2).trans h.cr.r10⟩, h.nb.unch k.unch (by decide),
    h.one.unch k.unch (by decide), h.msk.unch k.unch (by decide)⟩

theorem CRN.ctx {s : State} (h : CRN base s) : Ctx parG s := by
  have hc := h.cr
  have hs := hc.scr
  have hn := hs.nowrap
  have c0 : Ctx { par0 .avx2 with cst := cstN } s := ctxG_ok (A := .avx2) hs (cst := cstN) (by decide) hc.r10 (fun i hi => by
    have hi : i < 44 := hi
    by_cases h3 : i < 28
    · rw [hc.kok i h3]
      exact congrArg _ (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rcases (by omega : i < 28) with _; simp only [cstN, cst] ; rw [List.getElem?_append_left (by simp only [kwLit2]; omega)])
    · have e := h.nb (i - 28) (by omega)
      rw [show 3520 + 8 * (i - 28) = 3296 + 8 * i by omega, show 28 + (i - 28) = i by omega] at e
      exact e) (by decide) (by decide)
  refine ⟨c0.win, c0.small, c0.rd, fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), c0.crd, fun d hd z hz => ?_, c0.cst, c0.cb⟩
  rcases List.mem_cons.1 hz with rfl | hz
  · have hd' : d + 32 ≤ 8 * 44 := hd
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + BitVec.ofNat 64 4096) 1024
    rw [hc.r10, hs.rdi, Offset.add_add]
    exact Offset.sep base (Or.inl (by omega)) (by omega) (by omega)
  · exact c0.csep d hd z hz

end

/-! ## The entries -/

section
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Weierstrass.OddComb (sgn)

/-- An entry's limbs in the registers' lanes 0 and 1: `x`'s in `[0, 2^48)` and `y`'s within `±2^48`. -/
def pK : List EntN := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 1⟩]

theorem limbs_holdN {m : Mem} {A : Addr} {b : Bool} {t : State} (h : ∀ i < 8, ∀ k < 4, qv t (v i) k = limL m A b i k) :
    HoldsA U 0 8 t pK (e4 (Fin.ofNat p (wordsVal m A 0 6)) (sgn b (Fin.ofNat p (wordsVal m A 48 6)))) := by
  have e (i : Nat) (hi : i < 8) (k : Nat) (hk : k < 4) : (envOf t).v (0 + i) k = (limL m A b i k).toInt := by
    rw [Nat.zero_add, ← h i hi k hk]; rfl
  have lt (o i : Nat) : (rawL m A o i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat < 2 ^ 48 := by rw [and48]; exact Nat.mod_lt _ (by decide)
  have e0 (i : Nat) : (limL m A b i 0).toInt = ((rawL m A 0 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) := toInt48 (lt 0 i)
  have e1 (i : Nat) : (limL m A b i 1).toInt = if b then -((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) else
      ((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) := sg_int (lt 48 i) b
  have hU : (2 ^ 48 : Nat) ≤ U := by unfold U; omega
  intro i hi
  have hi : i < 2 := hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine (hdA_reg (by decide)).2 ⟨fun j hj => by rw [e j hj 0 (by decide), e0]; have := lt 0 j; omega, ?_⟩
    have hs : nR 8 t 0 0 = (wordsVal m A 0 6 : Nat) := sum_limbs (wordsVal_lt m A 0 6) _ fun i hi => by
      rw [e i hi 0 (by decide), e0, rawL_val m A 0 hi]
    rw [hs, ofI_natCast]; rfl
  · refine (hdA_reg (by decide)).2 ⟨fun j hj => by rw [e j hj 1 (by decide), e1]; have := lt 48 j; split <;> omega, ?_⟩
    have hs := sum_limbs (wordsVal_lt m A 48 6) (fun i => ((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int)) fun i hi => by
      rw [rawL_val m A 48 hi]
    cases b with
    | false =>
      have h1 : nR 8 t 0 1 = (wordsVal m A 48 6 : Nat) := by
        rw [← hs]; exact sumL_congr fun j hj => by rw [e j (List.mem_range.1 hj) 1 (by decide), e1]; rfl
      rw [h1, ofI_natCast]; rfl
    | true =>
      have h1 : nR 8 t 0 1 = 0 + (-1) * (wordsVal m A 48 6 : Nat) := by
        rw [← hs]
        have := sumL_lin (fun _ => 0) (fun i => ((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int)) (-1) (wds 8) (List.range 8)
        refine Eq.trans ?_ this
        exact sumL_congr fun j hj => by rw [e j (List.mem_range.1 hj) 1 (by decide), e1]; simp only [ite_true]; omega
      rw [h1, show (0 : Int) + (-1) * (wordsVal m A 48 6 : Nat) = 0 - (wordsVal m A 48 6 : Nat) by omega, ofI_sub, ofI_natCast]
      show ofI p 0 - _ = -_
      rw [ofI_zero]
      grind

variable {base T : Addr}
open VG.Proof.Fe48.X86_64.Comb (words_eq sub_in Far t1)
open VG.Proof.Fe48.X86_64.P384.Avx2.Comb (CR CK ptR index_ok wv_off)
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb4 (K4)

/-- The form of the table's coordinates: as they are. -/
def tenc : Fin p := 1

/-- `n` words `256` bytes apart from `T + d`: a coordinate of an entry of the tables stored by columns. -/
def colsVal (m : Mem) (T : Addr) (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (m.readW (T + BitVec.ofNat 64 d) 64).toNat + 2 ^ 64 * colsVal m T (d + 256) k

theorem colsVal_congr {m m' : Mem} {T : Addr} : ∀ (n d : Nat), (∀ i < n, m'.readW (T + BitVec.ofNat 64 (d + 256 * i)) 64 =
    m.readW (T + BitVec.ofNat 64 (d + 256 * i)) 64) → colsVal m' T d n = colsVal m T d n
  | 0, _, _ => rfl
  | n + 1, d, h => by
    simp only [colsVal]
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    have h1 : ∀ i < n, m'.readW (T + BitVec.ofNat 64 (d + 256 + 256 * i)) 64 = m.readW (T + BitVec.ofNat 64 (d + 256 + 256 * i)) 64 :=
      fun i hi => by have := h (i + 1) (by omega); rw [show d + 256 * (i + 1) = d + 256 + 256 * i by omega] at this; exact this
    rw [h0, colsVal_congr n (d + 256) h1]

theorem words_cols {m m' : Mem} {B T : Addr} : ∀ (n o d : Nat), (∀ i < n, Mont.word m B (o + 8 * i) =
    m'.readW (T + BitVec.ofNat 64 (d + 256 * i)) 64) → wordsVal m B o n = colsVal m' T d n
  | 0, _, _, _ => rfl
  | n + 1, o, d, h => by
    simp only [wordsVal, colsVal]
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    have h1 : ∀ i < n, Mont.word m B (o + 8 + 8 * i) = m'.readW (T + BitVec.ofNat 64 (d + 256 + 256 * i)) 64 := fun i hi => by
      have := h (i + 1) (by omega)
      rw [show o + 8 * (i + 1) = o + 8 + 8 * i by omega, show d + 256 * (i + 1) = d + 256 + 256 * i by omega] at this
      exact this
    rw [h0, words_cols n (o + 8) (d + 256) h1]

/-- The tables, by columns: comb `c`'s entry `e` has its word `j` at `3072 c + 256 j + 8 e`, and is `xy c e`. -/
structure HTab4 (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P384_HCOMB64" = T
  rd : InRegions (s.rd ++ s.wr) T 49152
  far : Far base T 49152
  val : ∀ c < 16, ∀ e < 32, xy c e = (Fin.ofNat p (colsVal s.mem T (3072 * c + 8 * e) 6) * tenc,
    Fin.ofNat p (colsVal s.mem T (3072 * c + 8 * e + 1536) 6) * tenc)

theorem HTab4.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : HTab4 base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) {a : Nat} (ha : a + 8 ≤ 49152) : m.readW (T + BitVec.ofNat 64 a) 64 = s.mem.readW (T + BitVec.ofNat 64 a) 64 :=
  h.far.word hU hW ha

theorem HTab4.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : HTab4 base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)}
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hs : t.syms = s.syms) : HTab4 base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [colsVal_congr 6 _ fun i hi => h.word hU hW (by omega), colsVal_congr 6 _ fun i hi => h.word hU hW (by omega)]
    exact h.val j hj e he⟩

/-- Digit `j`'s point: comb `j mod 16`'s entry, negated where its top tooth is clear. -/
def hpt4 (xy : Nat → Nat → Fin p × Fin p) (X j : Nat) : Fin p × Fin p :=
  ((xy (j % 16) (hIdx X 6 4 j 0)).1, sgn (!hTop X 6 4 j 0) (xy (j % 16) (hIdx X 6 4 j 0)).2)

/-- What making an entry needs: the tables, and the bits of `X` at `TB`. -/
structure HEnt4 (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (X : Nat) (s : State) : Prop where
  tab : HTab4 base T xy s
  bits : ∀ q < 1536, s.mem (off base (6272 + q)) = if X.testBit q then 1 else 0

theorem kw4 : K4.w = 6 := rfl
theorem kb4 : K4.bits = 6272 := rfl

theorem bm_sg (b : Bool) : bmask b = sg b := by cases b <;> rfl

theorem mov9_ok (s : State) : WP isa (.block [.mov .r9 (.reg .rcx)]) s fun t => (t.gpr .r9 = s.gpr .rcx ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem xor63_ok (s : State) {i : Nat} (hi : i < 64) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .xor .rbx (.imm 63)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (63 - i) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (63 : BitVec 32) = BitVec.ofNat 64 63 := by decide
  have e : ∀ i < 64, BitVec.ofNat 64 i ^^^ BitVec.ofNat 64 63 = BitVec.ofNat 64 (63 - i) := by decide
  xrun [hb, e6, e i hi]

/-- The digit's comb's table. -/
theorem table4_ok {s : State} {j : Nat} (hj : j < 64) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.table) s fun t =>
      (t.gpr .rdx = s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (3072 * (j % 16)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold Impl.Fe48.X86_64.P384.Avx2.HComb4.table
  xrun [hb]
  have s15 : BitVec.signExtend 64 (15 : BitVec 32) = BitVec.ofNat 64 (2 ^ 4 - 1) := by decide
  have w : (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 := by decide
  have e : (BitVec.ofNat 64 j &&& BitVec.signExtend 64 (15 : BitVec 32)).toNat * (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 * (j % 16) := by
    rw [BitVec.toNat_and, s15, w, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 ^ 4 - 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]
  rw [e]
  rfl

/-- What the code of `point` has done when it stores the entry. -/
structure PG4 (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (X i : Nat) (s g : State) : Prop where
  ck : CK base (.rbx :: ptR) s g
  rbx : g.gpr .rbx = BitVec.ofNat 64 (63 - i)
  ent : ∃ x y, HoldsA U 0 8 g pK (e4 x y) ∧ x * tenc = (hpt4 xy X (63 - i)).1 ∧ y * tenc = (hpt4 xy X (63 - i)).2
  ue : Unch base [(3648, 96)] s.mem g.mem

theorem pointG4_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CR base s) (hk : MkOk base s.mem) (hI : HEnt4 base T xy X s) {i : Nat} (hi : i < 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {Q : State → Prop}
    (hQ : ∀ g, PG4 base xy X i s g → WP isa (.block (saveE .avx2 ++ ([.alu .xor .rbx (.imm 63)] : List Instr))) g Q) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.pointCode) s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have hT := hI.tab
  have hj : 63 - i < 64 := by omega
  have he : hIdx X 6 4 (63 - i) 0 < 32 := hIdx_lt X 6 4 _ 0
  unfold Impl.Fe48.X86_64.P384.Avx2.HComb4.pointCode
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (xor63_ok s hi hb) fun a0 ⟨⟨a0b, a0m⟩, ka0⟩ sa0 => ?_
  have ha0 := hs.of_keepRegs ka0 (by decide)
  have bits0 : ∀ q < 1536, a0.mem (off base (6272 + q)) = if X.testBit q then 1 else 0 := by rw [a0m]; exact hI.bits
  rw [WP.block_append_iff]
  refine WP.mono_syms (hsignMask_ok K4 ha0 (B := X) (st := 4) (i := 0) (c := 63 - i) (N := 1536) (by decide) (by decide) (by decide) (by rw [kw4]; omega)
    (by decide) a0b bits0) fun a ⟨a1, ka⟩ sa => ?_
  have ha := ha0.of_keepRegs (VG.Proof.Mont.X86_64.Keeps.regs ka) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (mov9_ok a) fun b ⟨⟨b9, bm⟩, kb⟩ sb => ?_
  have hb' := ha.of_keepRegs kb (by decide)
  have bbx : b.gpr .rbx = BitVec.ofNat 64 (63 - i) := by rw [kb.gpr _ (by decide), ka.1 _ (by decide), a0b]
  rw [WP.block_append_iff]
  refine WP.mono_syms (hdigit_ok K4 hb' (B := X) (st := 4) (i := 0) (c := 63 - i) (N := 1536) (by decide) (by decide) (by decide) (by decide)
    (by rw [kw4]; omega) (by decide) bbx (by rw [bm, ka.2.1]; exact bits0)) fun c ⟨c1, c8, kc⟩ sc => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (index_ok (m := hIdx X 6 4 (63 - i) 0 + 1) (by omega) c1) fun d ⟨⟨d8, d12, dm⟩, kd⟩ sd => ?_
  rw [decide_eq_false (by omega)] at d12
  rw [WP.block_append_iff]
  refine WP.mono_syms (table4_ok hj (by rw [kd.gpr _ (by decide), kc.1 _ (by decide), bbx])) fun f ⟨⟨fd, fm⟩, kf⟩ sf => ?_
  have k0 : KeepRegs (.rbx :: ptR) s f := ((((ka0.mono (by decide)).trans ((VG.Proof.Mont.X86_64.Keeps.regs ka).mono (by decide))).trans (kb.mono (by decide))).trans
    (((VG.Proof.Mont.X86_64.Keeps.regs kc).mono (by decide)).trans (kd.mono (by decide)))).trans (kf.mono (by decide))
  have m0 : f.mem = s.mem := fm.trans (dm.trans (kc.2.1.trans (bm.trans (ka.2.1.trans a0m))))
  have hc' := hs.of_keepRegs k0 (by decide)
  rw [sd, sc, sb, sa, sa0, hT.sym] at fd
  have o32 : 3072 * ((63 - i) % 16) + 3072 ≤ 49152 := by have := Nat.mod_lt (63 - i) (show 16 > 0 by decide); omega
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Fe48.X86_64.P384.Avx2.SelT4.sel_ok f hc' (X := T + BitVec.ofNat 64 (3072 * ((63 - i) % 16)))
    (a := hIdx X 6 4 (63 - i) 0 + 1) (by decide) (by omega) (by omega) (by rw [kf.gpr _ (by decide)]; exact d8) fd
    (sub_in (by rw [k0.rd, k0.wr]; exact hT.rd) o32) fun j hj => by
      have := hT.far (3072 * ((63 - i) % 16) + j) (by omega)
      rw [Offset.add_add]; exact Nat.le_trans (by decide) this) fun g ⟨hv, O, kg⟩ => ?_
  rw [m0] at hv
  have hg := hc'.of_keepRegs kg (by decide)
  have k1 : CK base (.rbx :: ptR) s g := ⟨k0.trans (kg.mono (by decide)), by rw [← m0]; exact O.unch.mono (by decide)⟩
  have mg : ∀ j < 24, g.mem.readW (off base (Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 8 * j)) 64 =
      BitVec.ofNat 64 (Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW j) := fun j hj => by
    show word g.mem base (5376 + 8 * j) = _
    rw [O.unch.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; show _ ∨ 3648 + 96 ≤ _; omega) (by omega), m0]
    exact hk j hj
  have tv := hT.val ((63 - i) % 16) (Nat.mod_lt _ (by decide)) _ he
  have wv (o : Nat) (ho : o = 0 ∨ o = 6) : wordsVal g.mem (base + BitVec.ofNat 64 Impl.Fe48.X86_64.P384.Avx2.HComb4.EN) (8 * o) 6 =
      colsVal s.mem T (3072 * ((63 - i) % 16) + 8 * hIdx X 6 4 (63 - i) 0 + 256 * o) 6 := by
    rw [wv_off]
    refine words_cols 6 _ _ fun k hk => ?_
    have h := hv (o + k) (by omega)
    rw [Nat.add_sub_cancel, Offset.add_add] at h
    show g.mem.readW (off base _) 64 = _
    rw [show Impl.Fe48.X86_64.P384.Avx2.HComb4.EN + 8 * o + 8 * k = Impl.Fe48.X86_64.P384.Avx2.HComb4.EN + 8 * (o + k) by omega, h]
    exact congrArg (fun x => s.mem.readW (T + BitVec.ofNat 64 x) 64) (by omega)
  have w0 : wordsVal g.mem (base + BitVec.ofNat 64 Impl.Fe48.X86_64.P384.Avx2.HComb4.EN) 0 6 =
      colsVal s.mem T (3072 * ((63 - i) % 16) + 8 * hIdx X 6 4 (63 - i) 0) 6 := wv 0 (Or.inl rfl)
  have w1 : wordsVal g.mem (base + BitVec.ofNat 64 Impl.Fe48.X86_64.P384.Avx2.HComb4.EN) 48 6 =
      colsVal s.mem T (3072 * ((63 - i) % 16) + 8 * hIdx X 6 4 (63 - i) 0 + 1536) 6 := wv 6 (Or.inr rfl)
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Fe48.X86_64.P384.Avx2.SelT4.conv_ok g hg (by decide) (by decide) (b := !hTop X 6 4 (63 - i) 0) ?_ mg)
    fun g' ⟨⟨gg, gm, gr, gw⟩, hl⟩ => ?_
  · rw [kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), kc.1 _ (by decide), b9, a1, bm_sg, kw4]
  have lg : CK base [] g g' := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  have k2 := k1.trans (lg.mono (by simp))
  refine hQ g' ⟨k2, ?_, ⟨_, _, limbs_holdN hl, ?_, ?_⟩, ?_⟩
  · rw [gg, kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), kc.1 _ (by decide), kb.gpr _ (by decide),
      ka.1 _ (by decide), a0b]
  · rw [w0]; unfold hpt4; rw [tv]
  · rw [w1, sgn_mul]; unfold hpt4; rw [tv]
  · rw [gm, ← m0]; exact O.unch.mono (by decide)

theorem hdA_unch {s t : State} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hU : Unch base W s.mem t.mem) {a : EntN} (ha : 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20 ∧ a.k < 4) {x : Fin p}
    (hW : ∀ w ∈ W, ∀ j < 8, 32 * (a.b + j - 32) + 8 * a.k + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (a.b + j - 32) + 8 * a.k)
    (h : HdA U 0 8 s a x) : HdA U 0 8 t a x := by
  have e : ∀ j < 8, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j hj => by
    rw [pl_slot hs (by omega), pl_slot ht (by omega), hU.word (fun w hw => hW w hw j hj) (by omega)]
  refine ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, ?_⟩
  rw [← h.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- The entry in slot `SE`. -/
def eKN : List EntN := [⟨102, 0, 1, 0⟩, ⟨102, 1, 1, 1⟩]

/-- `saveE`'s elements: the entry, then the others kept. -/
def selON (K : List EntN) : List Out :=
  [⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩] ++ (List.range K.length).map fun j => ⟨(K.getD j .zero).b, (K.getD j .zero).k, t1 (2 + j)⟩

/-- An entry `(x, y)` before the values `f`. -/
def sxy (x y : Fin p) (f : Nat → Fin p) (j : Nat) : Fin p := if j < 2 then e4 x y j else f (j - 2)

theorem selON_x (K : List EntN) (x : Nat → Fin p) {j : Nat} (hj : j < K.length + 2) : outX x (selON K) j = x j := by
  unfold outX selON
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < 2
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact one_term _ _
  · rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega), List.getElem?_map,
      List.getElem?_range (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Option.map_some, Option.getD_some]
    show evF x [⟨2 + (j - 2), 1, false⟩] = _
    rw [one_term]; congr 1; omega

/-- The entry of digit `63 - i` into slot `SE`, before elements `K` in slots that it keeps. -/
theorem sel4_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CRN base s) (hI : HEnt4 base T xy X s) {i : Nat} (hi : i < 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {K : List EntN}
    (hK : ∀ a ∈ K, 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20 ∧ a.k < 4 ∧ (32 * (a.b - 32) + 256 ≤ 3648 ∨ 3744 ≤ 32 * (a.b - 32)))
    (hl : linChkA parG 8 40 (pK ++ K) (selON K) (saveE .avx2) = some ()) (hle : LeKA (outKA (pK ++ K) (selON K)) (eKN ++ K))
    {f : Nat → Fin p} (hH : HoldsA U 0 8 s K f) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.pointCode) s fun t => CKN base (.rbx :: ptR) s t ∧ t.gpr .rbx = s.gpr .rbx ∧
      ∃ x y, HoldsA U 0 8 t (eKN ++ K) (sxy x y f) ∧ x * tenc = (hpt4 xy X (63 - i)).1 ∧ y * tenc = (hpt4 xy X (63 - i)).2 :=
  pointG4_ok hc.cr hc.msk hI hi hb fun g h => by
    have hgN : CRN base g := hc.ck (.of h.ck) (by decide)
    have hg := hgN.cr
    obtain ⟨x, y, hE, ex, ey⟩ := h.ent
    have mem {j : Nat} (hj : j < K.length) : K.getD j .zero ∈ K := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem _
    have Hg : HoldsA U 0 8 g K f := fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := hK _ (mem hj)
      exact hdA_unch hc.cr.scr.rdi hg.scr.rdi h.ue ⟨h1, h2, h3⟩ (fun w hw l hl => by
        simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (hH j hj)
    rw [WP.block_append_iff]
    refine WP.mono (lin_okA (P := parG) (X := 40) (by unfold U; omega) (by decide) hgN.ctx (HoldsA.mk hE Hg) hl) fun u ⟨⟨_, r⟩, hu⟩ => ?_
    have lu : CKN base [] g u := .vs hg.scr.rdi (r.vs hgN.ctx.small)
    have k3 := (CKN.of h.ck).trans (lu.mono (by simp))
    have Hu : HoldsA U 0 8 u (eKN ++ K) (sxy x y f) := holds_leA hu hle fun j hj => by
      have hj' : j < K.length + 2 := by simp only [List.length_append, eKN, List.length_cons, List.length_nil] at hj; omega
      rw [selON_x _ _ hj']
      unfold sxy
      by_cases h2 : j < 2
      · rw [ite_eq_left h2, ite_eq_left (show j < pK.length by simp only [pK, List.length_cons, List.length_nil]; omega)]
      · rw [ite_eq_right h2, ite_eq_right (show ¬ j < pK.length by simp only [pK, List.length_cons, List.length_nil]; omega)]
        rfl
    have hu := (hc.ck k3 (by decide)).cr.scr.rdi
    refine WP.mono (xor63_ok u (by omega) ((lu.keep.gpr _ (by decide)).trans h.rbx)) fun t ⟨⟨tb, tm⟩, kt⟩ =>
      ⟨k3.trans (.regs (kt.mono (by decide)) tm), by rw [tb, hb]; congr 1; omega, x, y, fun j hj => ?_, ex, ey⟩
    have ha : 32 ≤ ((eKN ++ K).getD j .zero).b ∧ ((eKN ++ K).getD j .zero).b + 8 ≤ 2 ^ 20 ∧ ((eKN ++ K).getD j .zero).k < 4 := by
      by_cases h2 : j < 2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [eKN, List.length_cons, List.length_nil]; omega)]
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [eKN, List.length_cons, List.length_nil]; omega),
          ← List.getD_eq_getElem?_getD]
        have := hK _ (mem (j := j - eKN.length) (by simp only [List.length_append, eKN, List.length_cons, List.length_nil] at hj ⊢; omega))
        exact ⟨this.1, this.2.1, this.2.2.1⟩
    exact hdA_unch hu ((kt.gpr _ (by decide)).trans hu) (W := []) (by rw [tm]; exact Unch.refl _ _ _) ha (by simp) (Hu j hj)

/-! ## `rbx` -/

theorem se_ofNat {k : Nat} (hk : k < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [BitVec.toNat_ofNat]; omega)),
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem addRbx_ok (s : State) {i k : Nat} (hk : k < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 k))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (i + k) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 i + BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 (i + k) := by rw [se_ofNat hk, BitVec.ofNat_add]
  xrun [hb, e]

theorem subRbx_ok (s : State) {i k : Nat} (hk : k < 2 ^ 31) (hi : k ≤ i) (hi' : i < 2 ^ 64) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 k))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (i - k) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 i - BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 (i - k) := by
    rw [se_ofNat hk]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  xrun [hb, e]

theorem cmpE {i N : Nat} (hi : i < 2 ^ 31) (hN : N < 2 ^ 31) : (BitVec.ofNat 64 i - BitVec.signExtend 64 (BitVec.ofNat 32 N) == 0) = decide (i = N) := by
  rw [se_ofNat hN]
  by_cases h : i = N
  · rw [h, BitVec.sub_self, decide_eq_true rfl]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at this
    omega

theorem cmpRbx_ok (s : State) {i N : Nat} (hi : i < 2 ^ 31) (hN : N < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 N))]) s fun t =>
      (t.zf = some (decide (i = N)) ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧ t.mem = s.mem ∧ t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun [hb, cmpE hi hN, RegUpd.xmm_setFlags, RegUpd.ymmHi_setFlags]

/-! ## The step -/

/-- Chain B's entry in slot `U3`. -/
def u3K : List EntN := [⟨184, 0, 1, 0⟩, ⟨184, 1, 1, 1⟩]

theorem sel1_chk : linChkA parG 8 40 (pK ++ accK) (selON accK) (saveE .avx2) = some () := by decide +kernel
theorem sel1_le : LeKA (outKA (pK ++ accK) (selON accK)) (eKN ++ accK) := by decide +kernel
theorem sel2_chk : linChkA parG 8 40 (pK ++ (u3K ++ accK)) (selON (u3K ++ accK)) (saveE .avx2) = some () := by decide +kernel
theorem sel2_le : LeKA (outKA (pK ++ (u3K ++ accK)) (selON (u3K ++ accK))) (eKN ++ (u3K ++ accK)) := by decide +kernel

/-- `copyB`'s elements: chain B's entry to slot `U3`, and the accumulators kept. -/
def cpO : List Out := [⟨184, 0, t1 0⟩, ⟨184, 1, t1 1⟩] ++ (List.range 8).map fun j => ⟨(accK.getD j .zero).b, (accK.getD j .zero).k, t1 (2 + j)⟩

theorem cp_chk : linChkA parG 8 40 (eKN ++ accK) cpO Impl.Fe48.X86_64.P384.Avx2.HComb4.copyB = some () := by decide +kernel
theorem cp_le : LeKA (outKA (eKN ++ accK) cpO) (u3K ++ accK) := by decide +kernel

theorem tailG_eq : Impl.Fe48.X86_64.P384.Avx2.HComb4.tailG.inlineAll = seqCP Impl.Fe48.X86_64.P384.sqr4n.inlineAll Impl.Fe48.X86_64.P384.mul4n.inlineAll tailB := rfl

theorem hX40 : 40 * U < 2 ^ 63 := by unfold U; omega

/-- Elements in slots, where memory has not changed. -/
theorem holdsA_mem {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hm : t.mem = s.mem) {K : List EntN}
    (hK : ∀ j < K.length, 32 ≤ (K.getD j .zero).b ∧ (K.getD j .zero).b + 8 ≤ 2 ^ 20 ∧ (K.getD j .zero).k < 4) {f : Nat → Fin p}
    (h : HoldsA U 0 8 s K f) : HoldsA U 0 8 t K f := fun j hj =>
  hdA_unch hs ht (W := []) (by rw [hm]; exact Unch.refl _ _ _) (hK j hj) (by simp) (h j hj)

theorem accK_slots : ∀ j < accK.length, 32 ≤ (accK.getD j .zero).b ∧ (accK.getD j .zero).b + 8 ≤ 2 ^ 20 ∧ (accK.getD j .zero).k < 4 := by decide

/-- A step's products from its second, and `rbx` down by one. -/
theorem tail_ok {s : State} (hc : CRN base s) {i : Nat} (h1 : 1 ≤ i) (hi : i < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) {A B : J3 p}
    {ua sa ub sb : Fin p} (hH : HoldsA U 0 8 s tK (tV A B ua sa ub sb)) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.HComb4.tailB.inlineAll s fun t => CKN base [.rbx] s t ∧ CRN base t ∧ t.gpr .rbx = BitVec.ofNat 64 (i - 1) ∧
      HoldsA U 0 8 t accK (accV (A.next (sa - A.Y) (ua - A.X)) (B.next (sb - B.Y) (ub - B.X))) := by
  show WP isa (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.tailG.inlineAll (.block [.alu .sub .rbx (.imm 1)])) s _
  rw [tailG_eq]
  refine WP.seq (WP.mono (seqCP_of Avx2N.sqN_P Avx2N.mlN_P _ _ _ (run_okA prodsG hX40 (by decide) tail_run hc.ctx hH (tailX A B ua sa ub sb)))
    fun a ⟨va, ca, Ha⟩ => ?_)
  have ka : CKN base [.rbx] s a := .vs hc.cr.scr.rdi va
  have hca := hc.ck ka (by decide)
  refine WP.mono (subRbx_ok a (k := 1) (by decide) h1 (by omega) (by rw [va.gpr]; exact hb)) fun t ⟨⟨tb, tm⟩, kt⟩ => ?_
  have k := ka.trans (.regs kt tm)
  have ht := hc.ck k (by decide)
  refine ⟨k, ht, tb, holdsA_mem hca.cr.scr.rdi ht.cr.scr.rdi tm accK_slots Ha⟩

theorem hent4_next {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s t : State} (h : HEnt4 base T xy X s) {rs : List Reg} (k : KeepRegs rs s t)
    {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192 ∧ (7808 ≤ w.1 ∨ w.1 + w.2 ≤ 6272)) (hs : t.syms = s.syms) :
    HEnt4 base T xy X t :=
  ⟨h.tab.next k hU (fun w hw => (hW w hw).1) hs, fun q hq => by
    rw [hU _ (by rw [Wide.ofs_off' base (by omega)]; exact fun w hw => by have := (hW w hw).2; omega)]
    exact h.bits q hq⟩

theorem cWN_hent : ∀ w ∈ cWN, w.1 + w.2 ≤ 8192 ∧ (7808 ≤ w.1 ∨ w.1 + w.2 ≤ 6272) := by decide

/-- The registers that the comb changes. -/
def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

theorem g0_chk : linChkA parG 8 40 stK g0O Impl.Fe48.X86_64.P384.Avx2.HComb4.g0 = some () := by decide +kernel
theorem g0_args : ArgsA parG.al 8 63 7 Avx2.zones 8 (outKA stK g0O) := by decide +kernel
theorem g0_le : LeKA (one4A ++ (outKA stK g0O).drop 8) tK := by decide +kernel

theorem cpO_x (x : Nat → Fin p) {j : Nat} (hj : j < 10) : outX x cpO j = x j := by
  unfold outX cpO
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < 2
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact one_term _ _
  · rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega), List.getElem?_map,
      List.getElem?_range (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Option.map_some, Option.getD_some]
    show evF x [⟨2 + (j - 2), 1, false⟩] = _
    rw [one_term]; congr 1; omega

theorem g0X (A B : J3 p) (xa ya xb yb : Fin p) : ∀ i < 12, (Blk.mul.val (Blk.val (stV A B xa ya xb yb) (.lin g0O Impl.Fe48.X86_64.P384.Avx2.HComb4.g0)) i) =
    tV A B (A.Z * A.Z * xa) (A.Z * A.Z * A.Z * ya) (B.Z * B.Z * xb) (B.Z * B.Z * B.Z * yb) i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X1, Y1, Z1⟩ := B
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Blk.val, outX, g0O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, stV, tV, accV, Bool.cond_false, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

theorem lt_u3 {j : Nat} (hj : j < (u3K ++ accK).length) : j < 10 := by simp only [u3K, accK, List.length_append, List.length_cons, List.length_nil] at hj; omega
theorem lt_tK {j : Nat} (hj : j < tK.length) : j < 12 := by simp only [tK, accK, List.length_append, List.length_cons, List.length_nil] at hj; omega

/-- A step: both chains' entries selected, chain A's of digit `63 - r` and chain B's of digit `79 - r`, and added. -/
theorem step_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CRN base s) (hI : HEnt4 base T xy X s) {r : Nat} (h16 : 16 ≤ r)
    (h64 : r < 64) (hb : s.gpr .rbx = BitVec.ofNat 64 r) {A B : J3 p} (hH : HoldsA U 0 8 s accK (accV A B)) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.HComb4.step.inlineAll s fun t => CKN base lpR s t ∧ CRN base t ∧ HEnt4 base T xy X t ∧
      t.gpr .rbx = BitVec.ofNat 64 (r - 1) ∧ ∃ xa ya xb yb : Fin p, xa * tenc = (hpt4 xy X (63 - r)).1 ∧ ya * tenc = (hpt4 xy X (63 - r)).2 ∧
        xb * tenc = (hpt4 xy X (79 - r)).1 ∧ yb * tenc = (hpt4 xy X (79 - r)).2 ∧
        HoldsA U 0 8 t accK (accV (A.next (A.Z * A.Z * A.Z * ya - A.Y) (A.Z * A.Z * xa - A.X)) (B.next (B.Z * B.Z * B.Z * yb - B.Y) (B.Z * B.Z * xb - B.X))) := by
  have e0 : Impl.Fe48.X86_64.P384.Avx2.HComb4.step.inlineAll = .seq (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 16))])
      (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.pointCode) (.seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 16))])
      (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.copyB) (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.pointCode)
      (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.g0) (.seq Impl.Fe48.X86_64.P384.mul4n.inlineAll Impl.Fe48.X86_64.P384.Avx2.HComb4.tailB.inlineAll)))))) := rfl
  have hs := hc.cr.scr
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq (WP.mono_syms (subRbx_ok s (k := 16) (by decide) h16 (by omega) hb) fun a ⟨⟨ab, am⟩, ka⟩ sa => ?_)
  have la : CKN base lpR s a := .regs (ka.mono (by decide)) am
  have ra := hc.ck la (by decide)
  have Ea := hent4_next hI la.keep la.unch cWN_hent sa
  have Ha := holdsA_mem hs.rdi ra.cr.scr.rdi am accK_slots hH
  refine WP.seq (WP.mono_syms (sel4_ok ra Ea (i := r - 16) (by omega) ab (K := accK) (by decide) sel1_chk sel1_le Ha)
    fun b ⟨kb, bb, xb, yb, Hb, exb, eyb⟩ sb => ?_)
  have lb := kb.mono (show ∀ q ∈ Reg.rbx :: VG.Proof.Fe48.X86_64.P384.Avx2.Comb.ptR, q ∈ lpR by decide)
  have rb := ra.ck lb (by decide)
  refine WP.seq (WP.mono_syms (addRbx_ok b (i := r - 16) (k := 16) (by decide) (by rw [bb]; exact ab)) fun c ⟨⟨cb, cm⟩, kc⟩ sc => ?_)
  have lc : CKN base lpR b c := .regs (kc.mono (by decide)) cm
  have rc := rb.ck lc (by decide)
  have Hc := holdsA_mem rb.cr.scr.rdi rc.cr.scr.rdi cm (by decide) Hb
  refine WP.seq (WP.mono_syms (lin_okA hX40 (by decide) rc.ctx Hc cp_chk) fun d ⟨⟨_, rd'⟩, Hd⟩ sd => ?_)
  have ld0 : CKN base [] c d := .vs rc.cr.scr.rdi (rd'.vs rc.ctx.small)
  have ld : CKN base lpR c d := ld0.mono (by simp)
  have rd := rc.ck ld (by decide)
  have Hd' : HoldsA U 0 8 d (u3K ++ accK) (sxy xb yb (accV A B)) := holds_leA Hd cp_le fun j hj => cpO_x _ (lt_u3 hj)
  have Ed := hent4_next Ea ((lb.trans lc).trans ld).keep ((lb.trans lc).trans ld).unch cWN_hent (sd.trans (sc.trans sb))
  have db : d.gpr .rbx = BitVec.ofNat 64 r := by rw [ld0.keep.gpr _ (by decide), cb]; congr 1; omega
  refine WP.seq (WP.mono_syms (sel4_ok rd Ed (i := r) (by omega) db (K := u3K ++ accK) (by decide) sel2_chk sel2_le Hd')
    fun e ⟨ke, eb, xa, ya, He, exa, eya⟩ sE => ?_)
  have le := ke.mono (show ∀ q ∈ Reg.rbx :: VG.Proof.Fe48.X86_64.P384.Avx2.Comb.ptR, q ∈ lpR by decide)
  have re := rd.ck le (by decide)
  have He' : HoldsA U 0 8 e stK (stV A B xa ya xb yb) := He.congr fun j hj => by
    have hj : j < 12 := hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine WP.seq (WP.mono_syms (blk_okA prodsG hX40 (by decide) re.ctx He' (b := .lin g0O Impl.Fe48.X86_64.P384.Avx2.HComb4.g0) g0_chk)
    fun f ⟨vf, cf, Hf⟩ sf => ?_)
  refine WP.seq (WP.mono_syms (Avx2N.mlN_P _ _ (blk_okA prodsG hX40 (by decide) cf Hf (b := .mul) g0_args)) fun g ⟨vg, cg, Hg⟩ sg => ?_)
  have lf0 : CKN base [] e g := .vs re.cr.scr.rdi (vf.trans vg)
  have lf : CKN base lpR e g := lf0.mono (by simp)
  have rg := re.ck lf (by decide)
  have Hg' : HoldsA U 0 8 g tK (tV A B (A.Z * A.Z * xa) (A.Z * A.Z * A.Z * ya) (B.Z * B.Z * xb) (B.Z * B.Z * B.Z * yb)) :=
    holds_leA Hg g0_le fun j hj => g0X A B xa ya xb yb j (lt_tK hj)
  have gb : g.gpr .rbx = BitVec.ofNat 64 r := by rw [lf0.keep.gpr _ (by decide), eb, db]
  refine WP.mono_syms (tail_ok rg (by omega) (by omega) gb Hg') fun t ⟨kt, rt, tb, Ht⟩ st => ?_
  have lt := kt.mono (show ∀ q ∈ [Reg.rbx], q ∈ lpR by decide)
  have L : CKN base lpR s t := ((((la.trans lb).trans lc).trans ld).trans ((le.trans lf).trans lt))
  refine fun _ => ⟨L, rt, hent4_next hI L.keep L.unch cWN_hent (st.trans (sg.trans (sf.trans (sE.trans (sd.trans (sc.trans (sb.trans sa))))))),
    tb, xa, ya, xb, yb, exa, eya, ?_, ?_, Ht⟩
  · rw [show 79 - r = 63 - (r - 16) by omega]; exact exb
  · rw [show 79 - r = 63 - (r - 16) by omega]; exact eyb

/-- The element `1` in lane 0 of the slot at `ONE`. -/
theorem one_hold {s : State} (hc : CRN base s) : HdA U 0 8 s ⟨192, 0, 1, 0⟩ (1 : Fin p) := by
  have hv : ∀ j < 8, pl 0 s (192 + j) 0 = ((1 : Nat) / 2 ^ (48 * j) % 2 ^ 48 : Nat) := fun j hj => by
    rw [pl_slot hc.cr.scr.rdi (by omega), show 32 * (192 + j - 32) + 8 * 0 = 5120 + 32 * j by omega, hc.one j hj]
    rcases (by omega : j = 0 ∨ 0 < j) with rfl | h
    · decide
    · rw [ite_eq_right (by omega), Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; decide
  refine ⟨fun j hj => ?_, ?_⟩
  · show -(0 * U : Nat) ≤ pl 0 s (192 + j) 0 ∧ pl 0 s (192 + j) 0 ≤ (1 * U : Nat)
    rw [hv j hj]; have := Nat.mod_lt (1 / 2 ^ (48 * j)) (show 0 < 2 ^ 48 by decide)
    have : 1 / 2 ^ (48 * j) ≤ 1 := Nat.div_le_self _ _
    unfold U; omega
  · show ofI p (numL (fun j => pl 0 s (192 + j) 0) 8) = 1
    rw [sum_limbs (by decide) _ hv, ofI_natCast]; rfl

theorem holdsA_dK {s : State} (hc : CRN base s) {A B : J3 p} (h : HoldsA U 0 8 s accK (accV A B)) : HoldsA U 0 8 s dK (dV A B) := by
  intro i hi
  have hi : i < 9 := hi
  by_cases h8 : i < 8
  · have := h i h8
    unfold dV; rw [ite_eq_left h8]
    rw [show dK.getD i .zero = accK.getD i .zero by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, dK, List.getElem?_append_left (by simp only [accK, List.length_cons, List.length_nil]; omega)]]
    exact this
  · obtain rfl : i = 8 := by omega
    exact one_hold hc

theorem dbl2_eq : Impl.Fe48.X86_64.P384.Avx2.HComb4.dbl2.inlineAll = seqCP Impl.Fe48.X86_64.P384.sqr4n.inlineAll Impl.Fe48.X86_64.P384.mul4n.inlineAll dblB := rfl
theorem dbl3_eq : Impl.Fe48.X86_64.P384.Avx2.HComb4.dbl3.inlineAll =
    .seq (seqCP Impl.Fe48.X86_64.P384.sqr4n.inlineAll Impl.Fe48.X86_64.P384.mul4n.inlineAll saveB) (.seq (seqCP Impl.Fe48.X86_64.P384.sqr4n.inlineAll Impl.Fe48.X86_64.P384.mul4n.inlineAll dblC) (seqCP Impl.Fe48.X86_64.P384.sqr4n.inlineAll Impl.Fe48.X86_64.P384.mul4n.inlineAll restB)) := rfl

/-- Both accumulators doubled. -/
theorem dbl2_ok {s : State} (hc : CRN base s) {A B : J3 p} (hH : HoldsA U 0 8 s accK (accV A B)) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.HComb4.dbl2.inlineAll s fun t => CKN base [] s t ∧ CRN base t ∧ HoldsA U 0 8 t accK (accV A.dbl B.dbl) := by
  rw [dbl2_eq]
  refine WP.mono (seqCP_of Avx2N.sqN_P Avx2N.mlN_P _ _ _ (run_okA prodsG hX40 (by decide) dbl_run hc.ctx (holdsA_dK hc hH) (dblX A B)))
    fun t ⟨vt, _, Ht⟩ => ?_
  have k : CKN base [] s t := .vs hc.cr.scr.rdi vt
  exact ⟨k, hc.ck k (by decide), Ht⟩

/-- The second accumulator doubled. -/
theorem dbl3_ok {s : State} (hc : CRN base s) {A B : J3 p} (hH : HoldsA U 0 8 s accK (accV A B)) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.HComb4.dbl3.inlineAll s fun t => CKN base [] s t ∧ CRN base t ∧ HoldsA U 0 8 t accK (accV A B.dbl) := by
  rw [dbl3_eq]
  refine WP.seq (WP.mono (seqCP_of Avx2N.sqN_P Avx2N.mlN_P _ _ _ (run_okA prodsG hX40 (by decide) save_run hc.ctx (holdsA_dK hc hH) (saveX A B)))
    fun a ⟨va, _, Ha⟩ => ?_)
  have ka : CKN base [] s a := .vs hc.cr.scr.rdi va
  have hca := hc.ck ka (by decide)
  refine WP.seq (WP.mono (seqCP_of Avx2N.sqN_P Avx2N.mlN_P _ _ _ (run_okA prodsG hX40 (by decide) dblC_run hca.ctx Ha (dblCX A B)))
    fun b ⟨vb, _, Hb⟩ => ?_)
  have kb : CKN base [] a b := .vs hca.cr.scr.rdi vb
  have hcb := hca.ck kb (by decide)
  refine WP.mono (seqCP_of Avx2N.sqN_P Avx2N.mlN_P _ _ _ (run_okA prodsG hX40 (by decide) rest_run hcb.ctx Hb (restX A B)))
    fun t ⟨vt, _, Ht⟩ => ?_
  have k : CKN base [] s t := (ka.trans kb).trans (.vs hcb.cr.scr.rdi vt)
  exact ⟨k, hc.ck k (by decide), Ht⟩
end

/-! ## The sum, and `R` -/

section
variable {base : Addr}
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Comb (t1)
open VG.Proof.Fe48.X86_64.P384.Comb (rho MP tm tm_rho slots6 unitR ops1 rho_mul)
open VG.Proof.Fe48.X86_64.P384.Avx2.Comb (CR oW lane_ok)
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)

/-- Elements in `[0, U]`, as `Fld.lean`'s of one unit. -/
theorem holds_of_A {s : State} {x : Nat → Fin p} (h : HoldsA U 0 8 s one4A x) : Holds 0 8 s one4 x := fun i hi => by
  have hi : i < 4 := hi
  have hA := h i hi
  have e : (one4A.getD i .zero).b = (one4.getD i .zero).b ∧ (one4A.getD i .zero).k = (one4.getD i .zero).k ∧ (one4A.getD i .zero).hi = 1 ∧
      (one4A.getD i .zero).lo = 0 ∧ (one4.getD i .zero).u = 1 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  refine ⟨fun j hj => ?_, by rw [← e1, ← e2]; exact hA.val⟩
  have := hA.bd j hj
  rw [e1, e2, e3, e4] at this
  rw [e5]
  have : U ≤ un 8 := by unfold U un; decide
  have : (1 - nn 8) * un 8 = un 8 := rfl
  omega

/-- `2^384 mod p`, a factor of one in Montgomery's form. -/
theorem r1 : ∃ c, c = 2 ^ 384 % p ∧ c < p ∧ ∀ v, toM p (2 ^ (64 * 6)) v * toM p (2 ^ (64 * 6)) c = toM p (2 ^ (64 * 6)) v := by
  have hR := unitR
  have h : rInv * 2 ^ (64 * 6) % p = 1 % p := by decide +kernel
  refine ⟨_, rfl, by decide +kernel, fun v => ?_⟩
  rw [rho_mul hR h (2 ^ 384 % p), show (Fin.ofNat p (2 ^ 384 % p) * rho : Fin p) = 1 by decide +kernel, Fin.mul_one]

/-- Word `rcx` of the words at `d`. -/
theorem ea_ixc {s : State} (hb : s.gpr .rdi = base) {t : Nat} (ht : s.gpr .rcx = BitVec.ofNat 64 t) (d : Nat) :
    s.ea (ixc d) = off base (d + t) := by
  simp only [State.ea, ixc, hb, ht, BitVec.ofInt_natCast]
  rw [BitVec.mul_one, Offset.add_add, Nat.add_comm]

/-- A word from word `rcx` of the words at `a` to that of the words at `o`. -/
theorem cuPair_ok {s : State} (hs : Scr s base 8192) {t : Nat} (ht : s.gpr .rcx = BitVec.ofNat 64 t) {a o : Nat}
    (ha : a + t + 8 ≤ 8192) (ho : o + t + 8 ≤ 8192) :
    WP isa (.block [.mov .rax (.mem (ixc a)), .store (ixc o) .rax]) s
      fun s₁ => s₁.mem = s.mem.writeW (off base (o + t)) (word s.mem base (a + t)) ∧ KeepRegs [.rax] s s₁ := by
  have hn := hs.nowrap
  rw [show [Instr.mov .rax (.mem (ixc a)), .store (ixc o) .rax] = [Instr.mov .rax (.mem (ixc a))] ++ [.store (ixc o) .rax] from rfl,
    WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.mov .rax (.mem (ixc a))]) s (fun s₁ =>
      s₁.gpr .rax = word s.mem base (a + t) ∧ s₁.mem = s.mem ∧ KeepRegs [.rax] s s₁) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some,
      State.load64, ea_ixc hs.rdi ht, ld_sc hs (d := a + t) ha, ite_true, Option.some.injEq, exists_eq_left',
      RegUpd.gpr_setReg_self, RegUpd.mem_setReg]
    refine ⟨trivial, trivial, ⟨fun r hr => ?_, rfl, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s₁ ⟨a₁, m₁, k₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  have ht₁ : s₁.gpr .rcx = BitVec.ofNat 64 t := by rw [k₁.gpr _ (by decide), ht]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.store64, ea_ixc hs₁.rdi ht₁, st_sc hs₁ (d := o + t) ho, ite_true,
    Option.some.injEq, exists_eq_left', a₁, m₁]
  exact ⟨trivial, ⟨k₁.gpr, k₁.rd, k₁.wr⟩⟩

/-- `rcx` up a word, and the flags of the last. -/
theorem cuStep_ok {s : State} {k n : Nat} (hk : k < n) (hn : 8 * n < 2 ^ 31) (hb : s.gpr .rcx = BitVec.ofNat 64 (8 * k)) :
    WP isa (.block [.alu .add .rcx (.imm 8), .alu .cmp .rcx (.imm (BitVec.ofNat 32 (8 * n)))]) s fun t =>
      (t.gpr .rcx = BitVec.ofNat 64 (8 * (k + 1)) ∧ t.zf = some (decide (k + 1 = n)) ∧ t.mem = s.mem) ∧ KeepRegs [.rcx] s t := by
  have e1 : BitVec.ofNat 64 (8 * k) + 8 = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega]
  have e2 := cmp_eq (i := 8 * k + 7) (N := 8 * n) (by omega) hn
  rw [show 8 * k + 7 + 1 = 8 * (k + 1) by omega] at e2
  have e3 : decide (8 * (k + 1) = 8 * n) = decide (k + 1 = n) := decide_eq_decide.mpr (by omega)
  refine wpk _ ?_ rfl
  xrun [hb, e1, e2, e3]

/-- `copyUp`'s loop invariant, after `k` words. -/
structure CInv (base : Addr) (o a : Nat) (s₀ s : State) (k : Nat) : Prop where
  scr : Scr s base 8192
  rcx : s.gpr .rcx = BitVec.ofNat 64 (8 * k)
  keep : KeepRegs [.rax, .rcx] s₀ s
  out : Outside base o (8 * k) s₀.mem s.mem
  w : ∀ j < k, word s.mem base (o + 8 * j) = word s₀.mem base (a + 8 * j)

/-- A round of `copyUp`. -/
theorem cuBody_ok {s₀ s : State} {n o a k : Nat} (hk : k < n) (hn : 8 * n < 2 ^ 31) (ho : o + 8 * n ≤ 8192) (ha : a + 8 * n ≤ 8192)
    (hsep : o ≤ a ∨ a + 8 * n ≤ o) (I : CInv base o a s₀ s k) :
    WP isa (.block [.mov .rax (.mem (ixc a)), .store (ixc o) .rax, .alu .add .rcx (.imm 8), .alu .cmp .rcx (.imm (BitVec.ofNat 32 (8 * n)))]) s
      fun t => CInv base o a s₀ t (k + 1) ∧ t.zf = some (decide (k + 1 = n)) := by
  have hnw := I.scr.nowrap
  rw [show [Instr.mov .rax (.mem (ixc a)), .store (ixc o) .rax, .alu .add .rcx (.imm 8), .alu .cmp .rcx (.imm (BitVec.ofNat 32 (8 * n)))] =
    [Instr.mov .rax (.mem (ixc a)), .store (ixc o) .rax] ++ [.alu .add .rcx (.imm 8), .alu .cmp .rcx (.imm (BitVec.ofNat 32 (8 * n)))] from rfl,
    WP.block_append_iff]
  refine WP.mono (cuPair_ok I.scr I.rcx (a := a) (o := o) (by omega) (by omega)) fun s₁ ⟨m₁, k₁⟩ => ?_
  have hs₁ := I.scr.of_keepRegs k₁ (by decide)
  have b₁ : s₁.gpr .rcx = BitVec.ofNat 64 (8 * k) := by rw [k₁.gpr _ (by decide), I.rcx]
  refine WP.mono (cuStep_ok hk hn b₁) fun t ⟨⟨bt, zt, mt⟩, kt⟩ => ?_
  have O₁ : Outside base (o + 8 * k) 8 s.mem t.mem := by rw [mt, m₁]; exact writeW_outside _ _ _ (by omega)
  have ra : word s.mem base (a + 8 * k) = word s₀.mem base (a + 8 * k) := I.out.word (by omega) (by omega)
  refine ⟨⟨hs₁.of_keepRegs kt (by decide), bt, I.keep.trans ((k₁.mono (by decide)).trans (kt.mono (by decide))), fun x hx => ?_, fun j hj => ?_⟩, zt⟩
  · rw [O₁ x (by omega), I.out x (by omega)]
  · rcases Nat.lt_or_ge j k with h | h
    · rw [O₁.word (by omega) (by omega), I.w j h]
    · obtain rfl : j = k := by omega
      rw [mt, m₁, word_writeW_self, ra]

theorem cuLoop_ok {s₀ : State} {n o a : Nat} (hn : 8 * n < 2 ^ 31) (ho : o + 8 * n ≤ 8192) (ha : a + 8 * n ≤ 8192)
    (hsep : o ≤ a ∨ a + 8 * n ≤ o) : ∀ k s, k < n → CInv base o a s₀ s k →
    WP isa (.loop (.block [.mov .rax (.mem (ixc a)), .store (ixc o) .rax, .alu .add .rcx (.imm 8),
      .alu .cmp .rcx (.imm (BitVec.ofNat 32 (8 * n)))]) .ne) s fun t => CInv base o a s₀ t n := by
  intro k s hk I
  refine WP.loop (M := isa) (c := .ne) (Q := fun t => CInv base o a s₀ t n)
    (fun m (s : State) => ∃ k, m = n - k ∧ k < n ∧ CInv base o a s₀ s k) ?_ (n - k) s ⟨k, rfl, hk, I⟩
  rintro m s ⟨k, rfl, hk, I⟩
  refine WP.mono (cuBody_ok hk hn ho ha hsep I) fun t ⟨It, zt⟩ => ?_
  simp only [eval, zt, Option.map_some]
  rcases Nat.lt_or_ge (k + 1) n with h | h
  · exact .inr ⟨by simp only [decide_eq_false (by omega : ¬k + 1 = n), Bool.not_false], n - (k + 1), by omega, k + 1, rfl, h, It⟩
  · have h' : k + 1 = n := by omega
    exact .inl ⟨by simp only [h', decide_true, Bool.not_true], h' ▸ It⟩

/-- `copyUp n o a`: the words at `a` to `o`. -/
theorem copyUp_ok {s : State} (hs : Scr s base 8192) {n o a : Nat} (hn0 : 0 < n) (hn : 8 * n < 2 ^ 31) (ho : o + 8 * n ≤ 8192)
    (ha : a + 8 * n ≤ 8192) (hsep : o ≤ a ∨ a + 8 * n ≤ o) :
    WP isa (copyUp n o a) s fun t => (∀ j < n, word t.mem base (o + 8 * j) = word s.mem base (a + 8 * j)) ∧ KeepRegs [.rax, .rcx] s t ∧
      Outside base o (8 * n) s.mem t.mem := by
  refine WP.seq (WP.mono (show WP isa (.block [.alu32 .xor .rcx (.reg .rcx)]) s (fun t => CInv base o a s t 0) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32_xor_self, Option.some.injEq, exists_eq_left']
    refine ⟨⟨hs.rdi, hs.wr, hs.nowrap⟩, rfl, ⟨fun r hr => ?_, rfl, rfl⟩, Outside.refl _ _ _ _, fun j hj => absurd hj (by omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.2, ite_false]) fun s₁ h₁ => ?_)
  exact WP.mono (cuLoop_ok hn ho ha hsep 0 s₁ hn0 h₁) fun t It => ⟨It.w, It.keep, It.out⟩

theorem packZ_eq (M : Impl.Mont.Mod) : (Impl.Fe48.X86_64.P384.Avx2.HComb4.packZ M).inlineAll =
    .seq (copyUp 12 736 784) (.seq (.block (pack M 0 832)) (copyUp 31 3008 3016)) := by
  simp only [Impl.Fe48.X86_64.P384.Avx2.HComb4.packZ, Code.inlineAll]; rfl

/-- `packZ`: `R`'s `Y` and `Z` to its `X` and `Y`, lane 0 of slot `ST` reduced into its `Z`, and the slot's lanes down one. -/
theorem packZ_ok {M : Impl.Mont.Mod} (h : MP M) {s t : State} (F : Fr base 8192 VG.Proof.Fe48.X86_64.P384.Avx2.Comb.oW s t)
    (hM : ModOkW M 8192 p s.mem base) (hb : ln base t.mem 0 < 2 * p) :
    WP isa (Impl.Fe48.X86_64.P384.Avx2.HComb4.packZ M).inlineAll t fun u => Fr base 8192 VG.Proof.Fe48.X86_64.P384.Avx2.Comb.oW s u ∧
      wordsVal u.mem base 736 6 = wordsVal t.mem base 784 6 ∧ wordsVal u.mem base 784 6 = wordsVal t.mem base 832 6 ∧
      wordsVal u.mem base 832 6 = ln base t.mem 0 % p ∧ ∀ l < 3, ln base u.mem l = ln base t.mem (l + 1) := by
  have hn := F.scr.nowrap
  rw [packZ_eq]
  refine WP.seq (WP.mono (copyUp_ok F.scr (n := 12) (o := 736) (a := 784) (by decide) (by decide) (by decide) (by decide) (.inl (by decide)))
    fun a ⟨wa, ka, Oa⟩ => ?_)
  have Fa := F.next ka (by decide) Oa.unch fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; exact ⟨(736, 192), by simp [VG.Proof.Fe48.X86_64.P384.Avx2.Comb.oW], by decide, by decide⟩
  have la (l : Nat) (hl : l < 4) : ln base a.mem l = ln base t.mem l := ln_eq Oa.unch (by decide) hl
  refine WP.seq (WP.mono (lane_ok h Fa hM (l := 0) (o := 832) (by decide) (by decide) (by rw [la 0 (by decide)]; exact hb)) fun b ⟨vb, Fb, Ub⟩ => ?_)
  have lb (l : Nat) (hl : l < 4) : ln base b.mem l = ln base a.mem l := ln_eq Ub (by decide) hl
  refine WP.mono (copyUp_ok Fb.scr (n := 31) (o := 3008) (a := 3016) (by decide) (by decide) (by decide) (by decide) (.inl (by decide)))
    fun u ⟨wu, ku, Ou⟩ => ?_
  have Fu := Fb.next ku (by decide) Ou.unch fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; exact ⟨(2240, 1056), by simp [VG.Proof.Fe48.X86_64.P384.Avx2.Comb.oW], by decide, by decide⟩
  have uR (d : Nat) (hd : d = 736 ∨ d = 784) : wordsVal u.mem base d 6 = wordsVal a.mem base d 6 := by
    rw [Ou.wordsVal (by omega) (by omega), Ub.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega) (by omega)]
  refine ⟨Fu, ?_, ?_, ?_, fun l hl => ?_⟩
  · rw [uR 736 (.inl rfl)]
    exact VG.Proof.Fe48.X86_64.Comb.words_eq 6 736 784 fun j hj => wa j (by omega)
  · rw [uR 784 (.inr rfl)]
    exact VG.Proof.Fe48.X86_64.Comb.words_eq 6 784 832 fun j hj => by
      rw [show 784 + 8 * j = 736 + 8 * (j + 6) by omega, show 832 + 8 * j = 784 + 8 * (j + 6) by omega]; exact wa (j + 6) (by omega)
  · rw [Ou.wordsVal (by omega) (by omega), vb, la 0 (by decide)]
  · have e (i : Nat) (hi : i < 8) : lw base u.mem l i = lw base b.mem (l + 1) i := by
      unfold lw
      have := wu (4 * i + l) (by omega)
      rwa [show 3008 + 8 * (4 * i + l) = 3008 + 32 * i + 8 * l by omega, show 3016 + 8 * (4 * i + l) = 3008 + 32 * i + 8 * (l + 1) by omega] at this
    rw [← la (l + 1) (by omega), ← lb (l + 1) (by omega)]
    unfold ln
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]

theorem toR4_ok {M : Impl.Mont.Mod} (h : MP M) (hI : (fprogB M [.mul 832 832 880]).InlineOk = true) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {x : Nat → Fin p} (hH : Holds 0 8 s one4 x) :
    WP isa (Impl.Fe48.X86_64.P384.Avx2.HComb4.toR M).inlineAll s fun t => Fr base 8192 VG.Proof.Fe48.X86_64.P384.Avx2.Comb.oW s t ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧ tm base t.mem 736 = x 0 * rho ∧ tm base t.mem 784 = x 1 * rho ∧
      tm base t.mem 832 = x 2 * rho := by
  have e0 : (Impl.Fe48.X86_64.P384.Avx2.HComb4.toR M).inlineAll = .seq (.block (carE .avx2 ++ save Impl.Fe48.X86_64.ST .avx2 ++
      ([.vop .vzeroupper] : List Instr))) (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb4.packZ M).inlineAll
      (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb4.packZ M).inlineAll (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb4.packZ M).inlineAll
      (.seq (.block (setConst 6 880 (2 ^ 384 % Spec.P384.p))) (fprogB M [.mul 832 832 880]).inline)))) := by
    rw [← (Code.inlineOkN_of_inlineOk hI).2]; rfl
  have hn := hc.scr.nowrap
  have hp0 : 0 < p := by decide +kernel
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (ln_ok (A := .avx2) hc.ctxp hc.scr.rdi (by decide) hH) fun a ⟨va, ha⟩ => ?_
  have Fa : Fr base 8192 VG.Proof.Fe48.X86_64.P384.Avx2.Comb.oW s a := (Fr.refl hc.scr).vs va (mem_xz (by simp))
  refine WP.mono (vz_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by decide) bm
  rw [← bm] at ha
  refine WP.seq (WP.mono (packZ_ok h Fb hM (ha 0 (by decide)).1) fun c ⟨Fc, _, c2, c3, lc⟩ => ?_)
  refine WP.seq (WP.mono (packZ_ok h Fc hM (by rw [lc 0 (by decide)]; exact (ha 1 (by decide)).1)) fun d ⟨Fd, _, d2, d3, ld⟩ => ?_)
  refine WP.seq (WP.mono (packZ_ok h Fd hM (by rw [ld 0 (by decide), lc 1 (by decide)]; exact (ha 2 (by decide)).1)) fun e ⟨Fe, e1, e2, e3, _⟩ => ?_)
  have E0 : wordsVal e.mem base 736 6 = ln base b.mem 0 % p := by rw [e1, d2, c3]
  have E1 : wordsVal e.mem base 784 6 = ln base b.mem 1 % p := by rw [e2, d3, lc 0 (by decide)]
  have E2 : wordsVal e.mem base 832 6 = ln base b.mem 2 % p := by rw [e3, ld 0 (by decide), lc 1 (by decide)]
  obtain ⟨c2, hc2, hl2, hm2⟩ := r1
  refine WP.seq (WP.mono (setConst_ok Fe.scr (n := 6) (o := 880) (x := 2 ^ 384 % Spec.P384.p) (by decide) (by decide +kernel)) fun f ⟨f1, kf, Of⟩ => ?_)
  rw [← hc2] at f1
  have Uf := Of.unch
  have Ff := Fe.next kf (by decide) Uf (by decide)
  have g0 := (Uf.wordsVal (d := 736) (k := 6) (by decide) (by omega)).trans E0
  have g1 := (Uf.wordsVal (d := 784) (k := 6) (by decide) (by omega)).trans E1
  have g2 := (Uf.wordsVal (d := 832) (k := 6) (by decide) (by omega)).trans E2
  have hM' := hM.unch Ff.unch (by rw [h.n, h.mo]; decide) hn
  have lt (a : Nat) : a % p < p := Nat.mod_lt _ hp0
  refine WP.mono (fprogB_ok (slots6 h) (by rw [h.n]; exact unitR) [.mul 832 832 880] (V := [736, 784, 832, 880]) (E := tm base f.mem)
    ⟨Ff.scr, hM', fun _ hx => hx, by
      rw [h.n]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [g0, g1, g2, f1]
      exact ⟨lt _, lt _, lt _, hl2⟩, by rw [h.n]; exact fun _ _ => rfl⟩ (by decide) (by decide)) fun t ⟨k, I⟩ => ?_
  have kr : KeepRegs (clob 6) f t := by rw [← h.n]; exact ⟨k.gpr, k.rd, k.wr⟩
  have hU := k.unch
  rw [h.n, h.tmp] at hU
  have Ft := Ff.next kr (by decide) (W' := [(832, 48), (4048, 48)]) hU (by decide)
  have V (a : Nat) (ha : a ∈ [736, 784, 832]) := And.intro (I.lt a (by revert a; decide)) (I.val a (by revert a; decide))
  rw [h.n] at V
  have o (l : Nat) : Fin.ofNat p (l % p) = Fin.ofNat p l := ofNat_mod l
  have q0 : tm base f.mem 736 = x 0 * rho := by rw [tm_rho, g0, o, (ha 0 (by decide)).2]
  have q1 : tm base f.mem 784 = x 1 * rho := by rw [tm_rho, g1, o, (ha 1 (by decide)).2]
  have q2 : tm base f.mem 832 = x 2 * rho := by rw [tm_rho, g2, o, (ha 2 (by decide)).2]
  refine ⟨Ft, I.mod, fun a ha => (V a ha).1, (V 736 (by decide)).2.trans ((ops1 _).1.trans q0), (V 784 (by decide)).2.trans ((ops1 _).2.1.trans q1),
    (V 832 (by decide)).2.trans ((ops1 _).2.2.trans ?_)⟩
  rw [← q2]
  unfold tm
  rw [f1, hm2]

/-- `1` in lane 1 of the second factors, and the elements kept. -/
def riOO : List Out := ((List.range 8).map fun j => ⟨(uMA.getD j .zero).b, (uMA.getD j .zero).k, t1 j⟩) ++ [⟨63, 1, t1 8⟩]

theorem riO_chk : linChkA parG 8 40 (uMA ++ [⟨192, 0, 1, 0⟩]) riOO Impl.Fe48.X86_64.P384.Avx2.HComb4.riO = some () := by decide +kernel
theorem riO_le : LeKA (outKA (uMA ++ [⟨192, 0, 1, 0⟩]) riOO) (uMA ++ [⟨63, 1, 1, 0⟩]) := by decide +kernel

theorem riOO_x (x : Nat → Fin p) {j : Nat} (hj : j < 9) : outX x riOO j = x j := by
  unfold outX riOO
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < 8
  · rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega), List.getElem?_map, List.getElem?_range h]
    exact one_term _ _
  · obtain rfl : j = 8 := by omega
    exact one_term _ _

theorem sumA_eq : (Code.seq (.block (Impl.Fe48.X86_64.P384.Avx2.HComb.sum0 8 SLOTS)) (.seq (.block Avx2N.mlN)
    (.seq (.block (Impl.Fe48.X86_64.P384.Avx2.HComb.sum1 8 SLOTS)) (.block Avx2N.mlN))) : Prog isa) = seqC Avx2N.sqN Avx2N.mlN uA' := rfl

theorem sum_eq4 : Impl.Fe48.X86_64.P384.Avx2.HComb4.sum.inlineAll = .seq (seqCP Impl.Fe48.X86_64.P384.sqr4n.inlineAll Impl.Fe48.X86_64.P384.mul4n.inlineAll uA')
    (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.riO) (seqCP Impl.Fe48.X86_64.P384.sqr4n.inlineAll Impl.Fe48.X86_64.P384.mul4n.inlineAll uB')) := rfl

/-- The sum of the accumulators, in projective coordinates (`Wide.lean`'s with `ρ = 1`). -/
theorem sum4_ok {s : State} (hc : CRN base s) {A B : J3 p} (hH : HoldsA U 0 8 s accK (accV A B)) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.HComb4.sum.inlineAll s fun t => CKN base [] s t ∧ CRN base t ∧ HoldsA U 0 8 t one4A (Wide.sX 1 (A.add B)) := by
  have hU : HoldsA U 0 8 s accK (Wide.uX 1 A B) := hH.congr fun i hi => by
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [accV, Wide.uX, VG.Proof.Fe48.X86_64.Comb.cX, Fin.mul_one]
  rw [sum_eq4]
  refine WP.seq (WP.mono (seqCP_of Avx2N.sqN_P Avx2N.mlN_P _ _ _ (run_okA prodsG hX40 (by decide) uA_run hc.ctx hU (y := seqX (Wide.uX 1 A B) uA') fun _ _ => rfl))
    fun a ⟨va, _, Ha⟩ => ?_)
  have la : CKN base [] s a := .vs hc.cr.scr.rdi va
  have ra := hc.ck la (by decide)
  refine WP.seq (WP.mono (lin_okA hX40 (by decide) ra.ctx (HoldsA.mk Ha (K' := [⟨192, 0, 1, 0⟩]) (y := fun _ => (1 : Fin p)) fun i hi => by
    have hi : i = 0 := by simpa using hi
    subst hi; exact one_hold ra) riO_chk) fun b ⟨⟨_, rb'⟩, Hb⟩ => ?_)
  have lb : CKN base [] a b := .vs ra.cr.scr.rdi (rb'.vs ra.ctx.small)
  have rb := ra.ck lb (by decide)
  have Hb' := holds_leA Hb riO_le fun j hj => riOO_x _ (by simp only [uMA, List.length_append, List.length_cons, List.length_nil] at hj; omega)
  refine WP.mono (seqCP_of Avx2N.sqN_P Avx2N.mlN_P _ _ _ (run_okA prodsG hX40 (by decide) uB_run rb.ctx Hb' (y := Wide.sX 1 (A.add B)) fun i hi => by
    rw [seqX_uB]
    refine Wide.sumX 8 102 SLOTS 1 A B (fun j hj => ?_) ?_ i hi
    · rw [ite_eq_left (show j < uMA.length by simp only [uMA, List.length_cons, List.length_nil]; omega), ← seqX_uA]
    · rw [ite_eq_right (show ¬ 8 < uMA.length by decide)])) fun t ⟨vt, _, Ht⟩ => ?_
  have lt : CKN base [] b t := .vs rb.cr.scr.rdi vt
  exact ⟨(la.trans lb).trans lt, rb.ck lt (by decide), Ht⟩
end

/-! ## The first entries, at the state -/

section
variable {base T : Addr}
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Comb (t1)
open VG.Proof.Weierstrass.OddComb (sgn)

theorem movRbx_ok (s : State) {k : Nat} (hk : k < 2 ^ 31) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 k))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 k ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 k := BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  xrun [e]

/-- Chain B's first entry, digit 48, into slot `SE` alone. -/
theorem sel0_chk : linChkA parG 8 40 (pK ++ []) (selON []) (saveE .avx2) = some () := by decide +kernel
theorem sel0_le : LeKA (outKA (pK ++ []) (selON [])) (eKN ++ []) := by decide +kernel

/-- Chain B's accumulator, slot `SB`. -/
def sbK : List EntN := [⟨118, 0, 1, 0⟩, ⟨118, 1, 1, 0⟩, ⟨118, 2, 1, 1⟩, ⟨118, 3, 1, 0⟩]

theorem accB_le : LeKA (outKA eK (accO.map fun o => { o with b := 118 })) sbK := by decide +kernel

/-- The entry, `1`, and slot `SB`: chain A's accumulator into slot `SA`, and slot `SB` kept. -/
def accAO : List Out := [⟨110, 0, t1 6⟩, ⟨110, 1, t1 6⟩, ⟨110, 2, t1 1⟩, ⟨110, 3, t1 0⟩, ⟨118, 0, t1 2⟩, ⟨118, 1, t1 3⟩, ⟨118, 2, t1 4⟩, ⟨118, 3, t1 5⟩]

theorem accAB_chk : linChkA parG 8 40 ((eKN ++ sbK) ++ [⟨192, 0, 1, 0⟩]) accAO (Impl.Fe48.X86_64.P384.Avx2.HComb4.acc Impl.Fe48.X86_64.P384.Avx2.HComb4.SA) = some () := by
  decide +kernel
theorem accAB_le : LeKA (outKA ((eKN ++ sbK) ++ [⟨192, 0, 1, 0⟩]) accAO) accK := by decide +kernel

theorem sel3_chk : linChkA parG 8 40 (pK ++ sbK) (selON sbK) (saveE .avx2) = some () := by decide +kernel
theorem sel3_le : LeKA (outKA (pK ++ sbK) (selON sbK)) (eKN ++ sbK) := by decide +kernel

theorem acc_eq : Impl.Fe48.X86_64.P384.Avx2.HComb4.start.inlineAll = .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 15))])
    (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.pointCode)
    (.seq (.block (Impl.Fe48.X86_64.P384.Avx2.HComb4.acc Impl.Fe48.X86_64.P384.Avx2.HComb4.SB ++ ([.mov32 .rbx (.imm (BitVec.ofNat 32 31))] : List Instr)))
    (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.pointCode)
    (.seq (.block (Impl.Fe48.X86_64.P384.Avx2.HComb4.acc Impl.Fe48.X86_64.P384.Avx2.HComb4.SA ++ ([.mov32 .rbx (.imm (BitVec.ofNat 32 30))] : List Instr)))
    Impl.Fe48.X86_64.P384.Avx2.HComb4.step.inlineAll)))) := rfl

/-- The point `(x, y)`, with `Z = 1`. -/
def jp (x y : Fin p) : J3 p := ⟨x, y, 1⟩

/-- The first phase's first entries as the accumulators, and its second entries added. -/
theorem start_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CRN base s) (hI : HEnt4 base T xy X s) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.HComb4.start.inlineAll s fun t => CKN base lpR s t ∧ CRN base t ∧ HEnt4 base T xy X t ∧
      t.gpr .rbx = BitVec.ofNat 64 29 ∧ ∃ xa ya xb yb xa' ya' xb' yb' : Fin p,
        xa * tenc = (hpt4 xy X 32).1 ∧ ya * tenc = (hpt4 xy X 32).2 ∧ xb * tenc = (hpt4 xy X 48).1 ∧ yb * tenc = (hpt4 xy X 48).2 ∧
        xa' * tenc = (hpt4 xy X 33).1 ∧ ya' * tenc = (hpt4 xy X 33).2 ∧ xb' * tenc = (hpt4 xy X 49).1 ∧ yb' * tenc = (hpt4 xy X 49).2 ∧
        HoldsA U 0 8 t accK (accV ((jp xa ya).next (ya' - ya) (xa' - xa)) ((jp xb yb).next (yb' - yb) (xb' - xb))) := by
  have hs := hc.cr.scr
  refine WP.of_syms ?_
  rw [acc_eq]
  -- chain B's first entry
  refine WP.seq (WP.mono_syms (movRbx_ok s (k := 15) (by decide)) fun a ⟨⟨ab, am⟩, ka⟩ sa => ?_)
  have la : CKN base lpR s a := .regs (ka.mono (by decide)) am
  have ra := hc.ck la (by decide)
  have Ea := hent4_next hI la.keep la.unch cWN_hent sa
  refine WP.seq (WP.mono_syms (sel4_ok ra Ea (i := 15) (by decide) ab (K := []) (by simp) sel0_chk sel0_le (f := fun _ => 0) (fun _ h => absurd h (by simp)))
    fun b ⟨kb, bb, xb, yb, Hb, exb, eyb⟩ sb => ?_)
  have lb := kb.mono (show ∀ q ∈ Reg.rbx :: VG.Proof.Fe48.X86_64.P384.Avx2.Comb.ptR, q ∈ lpR by decide)
  have rb := ra.ck lb (by decide)
  -- its accumulator
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (lin_okA hX40 (by decide) rb.ctx (HoldsA.mk Hb (K' := [⟨192, 0, 1, 0⟩]) (y := fun _ => (1 : Fin p)) fun i hi => by
    have hi : i = 0 := by simpa using hi
    subst hi; exact one_hold rb) acc_chk) fun c ⟨⟨_, rc'⟩, Hc⟩ sc => ?_
  have lc0 : CKN base [] b c := .vs rb.cr.scr.rdi (rc'.vs rb.ctx.small)
  have lc : CKN base lpR b c := lc0.mono (by simp)
  have rc := rb.ck lc (by decide)
  have Hc' : HoldsA U 0 8 c sbK (fun i => accV (jp 0 0) (jp xb yb) (4 + i)) := holds_leA Hc accB_le fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [outX, accO, evF, sxy, e4, accV, jp, eKN, fin1, Fin.mul_one, Fin.one_mul, Fin.zero_add]
  refine WP.mono_syms (movRbx_ok c (k := 31) (by decide)) fun d ⟨⟨db, dm⟩, kd⟩ sd => ?_
  have ld : CKN base lpR c d := .regs (kd.mono (by decide)) dm
  have rd := rc.ck ld (by decide)
  have Hd := holdsA_mem rc.cr.scr.rdi rd.cr.scr.rdi dm (by decide) Hc'
  have Ed := hent4_next Ea ((lb.trans lc).trans ld).keep ((lb.trans lc).trans ld).unch cWN_hent (sd.trans (sc.trans sb))
  -- chain A's first entry, and its accumulator
  refine WP.seq (WP.mono_syms (sel4_ok rd Ed (i := 31) (by decide) db (K := sbK) (by decide) sel3_chk sel3_le Hd)
    fun e ⟨ke, eb, xa, ya, He, exa, eya⟩ sE => ?_)
  have le := ke.mono (show ∀ q ∈ Reg.rbx :: VG.Proof.Fe48.X86_64.P384.Avx2.Comb.ptR, q ∈ lpR by decide)
  have re := rd.ck le (by decide)
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (lin_okA hX40 (by decide) re.ctx (HoldsA.mk He (K' := [⟨192, 0, 1, 0⟩]) (y := fun _ => (1 : Fin p)) fun i hi => by
    have hi : i = 0 := by simpa using hi
    subst hi; exact one_hold re) accAB_chk) fun f ⟨⟨_, rf'⟩, Hf⟩ sf => ?_
  have lf0 : CKN base [] e f := .vs re.cr.scr.rdi (rf'.vs re.ctx.small)
  have lf : CKN base lpR e f := lf0.mono (by simp)
  have rf := re.ck lf (by decide)
  have Hf' : HoldsA U 0 8 f accK (accV (jp xa ya) (jp xb yb)) := holds_leA Hf accAB_le fun i hi => by
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [outX, accAO, evF, sxy, e4, accV, jp, eKN, sbK, fin1, Fin.mul_one, Fin.one_mul, Fin.zero_add, t1]
  refine WP.mono_syms (movRbx_ok f (k := 30) (by decide)) fun g ⟨⟨gb, gm⟩, kg⟩ sg => ?_
  have lg : CKN base lpR f g := .regs (kg.mono (by decide)) gm
  have rg := rf.ck lg (by decide)
  have Hg := holdsA_mem rf.cr.scr.rdi rg.cr.scr.rdi gm accK_slots Hf'
  have Eg := hent4_next Ed ((le.trans lf).trans lg).keep ((le.trans lf).trans lg).unch cWN_hent (sg.trans (sf.trans sE))
  -- the second entries, added by a step
  refine WP.mono_syms (step_ok rg Eg (r := 30) (by decide) (by decide) gb Hg)
    fun t ⟨lt, rt, Et, tb, xa', ya', xb', yb', exa', eya', exb', eyb', Ht⟩ st => ?_
  have L : CKN base lpR s t := ((((la.trans lb).trans lc).trans ld).trans ((le.trans lf).trans lg)).trans lt
  simp only [jp, Fin.one_mul] at Ht
  exact fun _ => ⟨L, rt, hent4_next hI L.keep L.unch cWN_hent (st.trans (sg.trans (sf.trans (sE.trans (sd.trans (sc.trans
    (sb.trans sa))))))), by rw [tb], xa, ya, xb, yb, xa', ya', xb', yb', exa, eya, exb, eyb, exa', eya', exb', eyb', Ht⟩

end

/-! ## The set-up -/

section
variable {base : Addr}
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Weierstrass.X86_64 (addConst_ok bits_ok setConst_ok ea_tbl)
open VG.Impl.Fe48.X86_64.P384.HComb (c0)
open VG.Impl.Weierstrass.X86_64 (setConst tbl)
open VG.Proof.Fe48.X86_64.P384.Avx2.Comb (CR)

/-- `B mod 2^w`, and above it `⌊B / 2^r⌋ mod 2^w` for `r = 1, 2, 3`. -/
def hXw (B w : Nat) : Nat := 2 ^ w * (2 ^ w * (2 ^ w * (B / 8 % 2 ^ w) + B / 4 % 2 ^ w) + B / 2 % 2 ^ w) + B % 2 ^ w

theorem hXw_bit (B w : Nat) {q : Nat} (hq : q < 4 * w) : (hXw B w).testBit q =
    if q < w then B.testBit q else if q < 2 * w then B.testBit (q - w + 1) else if q < 3 * w then B.testBit (q - 2 * w + 2)
    else B.testBit (q - 3 * w + 3) := by
  have l (x : Nat) : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold hXw
  rw [Nat.testBit_two_pow_mul_add _ (l B)]
  by_cases h0 : q < w
  · rw [ite_eq_left h0, ite_eq_left h0, Nat.testBit_mod_two_pow, decide_eq_true h0, Bool.true_and]
  rw [ite_eq_right h0, ite_eq_right h0, Nat.testBit_two_pow_mul_add _ (l _)]
  by_cases h1 : q - w < w
  · rw [ite_eq_left h1, ite_eq_left (by omega : q < 2 * w), Nat.testBit_mod_two_pow, decide_eq_true h1, Bool.true_and,
      Nat.testBit_div_two_pow (n := 1)]
  rw [ite_eq_right h1, ite_eq_right (by omega : ¬ q < 2 * w), Nat.testBit_two_pow_mul_add _ (l _)]
  by_cases h2 : q - w - w < w
  · rw [ite_eq_left h2, ite_eq_left (by omega : q < 3 * w), Nat.testBit_mod_two_pow, decide_eq_true h2, Bool.true_and,
      show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_div_two_pow, show q - w - w + 2 = q - 2 * w + 2 by omega]
  rw [ite_eq_right h2, ite_eq_right (by omega : ¬ q < 3 * w), Nat.testBit_mod_two_pow, decide_eq_true (by omega : q - w - w - w < w), Bool.true_and,
    show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_div_two_pow, show q - w - w - w + 3 = q - 3 * w + 3 by omega]

/-- Digit `16 r + c` of `hX4 B` is digit `c` of round `r` of `B`. -/
def hX4 (B : Nat) : Nat := hXw B 384

theorem hX4_bit (B : Nat) {q : Nat} (hq : q < 1536) : (hX4 B).testBit q = B.testBit (q % 384 + q / 384) := by
  unfold hX4
  rw [hXw_bit B 384 (by omega)]
  by_cases h0 : q < 384
  · rw [ite_eq_left h0, Nat.mod_eq_of_lt h0, Nat.div_eq_of_lt h0, Nat.add_zero]
  rw [ite_eq_right h0]
  by_cases h1 : q < 2 * 384
  · rw [ite_eq_left h1, show q % 384 + q / 384 = q - 384 + 1 by omega]
  rw [ite_eq_right h1]
  by_cases h2 : q < 3 * 384
  · rw [ite_eq_left h2, show q % 384 + q / 384 = q - 2 * 384 + 2 by omega]
  rw [ite_eq_right h2, show q % 384 + q / 384 = q - 3 * 384 + 3 by omega]

/-- Byte `b` of a word. -/
theorem byte_word (m : Mem) (base : Addr) (d : Nat) {b : Nat} (hb : b < 8) : m (off base (d + b)) = (word m base d).extractLsb' (8 * b) 8 := by
  show m (base + BitVec.ofNat 64 (d + b)) = (m.readW (base + BitVec.ofNat 64 d) 64).extractLsb' (8 * b) 8
  rw [← Offset.add_add, ← Mem.extractLsb'_read m _ (n := 8) hb]
  rfl

/-- Byte `i` of words that a copy made. -/
theorem copy_byte {m m' : Mem} {o a n : Nat} (h : wordsVal m' base o n = wordsVal m base a n) {i : Nat} (hi : i < 8 * n) :
    m' (off base (o + i)) = m (off base (a + i)) := by
  have hw : word m' base (o + 8 * (i / 8)) = word m base (a + 8 * (i / 8)) :=
    BitVec.eq_of_toNat_eq (by rw [← wordsVal_word (j := i / 8) (n := n) (by omega), ← wordsVal_word (j := i / 8) (n := n) (by omega), h])
  have e (x : Nat) : x + i = x + 8 * (i / 8) + i % 8 := by omega
  rw [e o, e a, byte_word m' base _ (Nat.mod_lt i (by decide)), byte_word m base _ (Nat.mod_lt i (by decide)), hw]

theorem ub {m m' : Mem} {W : List (Nat × Nat)} (h : Unch base W m m') {x : Nat} (hx : x < 8192) (hW : ∀ w ∈ W, x < w.1 ∨ w.1 + w.2 ≤ x) :
    m' (off base x) = m (off base x) :=
  h _ (by rw [Wide.ofs_off' base (by omega)]; exact hW)

theorem ptr4_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.HComb4.KC))]) s
    fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.HComb4.KC).signExtend 64 = BitVec.ofNat 64 3296 := by decide
  xrun [i1]

theorem c0_lt7 : c0 < 2 ^ (64 * (6 + 1)) := by decide +kernel
theorem k_c0 {w : Nat} (hw : w < 2 ^ (64 * 6)) : w + c0 < 2 ^ (64 * (6 + 1)) := by
  have : c0 < 2 ^ (64 * 6) := by decide +kernel
  have : 2 * 2 ^ (64 * 6) ≤ 2 ^ (64 * (6 + 1)) := by decide +kernel
  omega

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(3296, 352), (3776, 56), (5120, 256), (5376, 192), (6272, 1536)]

theorem knumN_words : ∀ i < 44, Avx2.knumN / 2 ^ (64 * i) % 2 ^ 64 = cstN.getD i 0 := by decide +kernel
theorem knumN_lt : Avx2.knumN < 2 ^ (64 * 44) := by decide +kernel
theorem mkNum_words : ∀ j < 24, Impl.Fe48.X86_64.P384.Avx2.HComb4.mkNum / 2 ^ (64 * j) % 2 ^ 64 =
    Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW j % 2 ^ 64 := by decide +kernel
theorem mkNum_lt : Impl.Fe48.X86_64.P384.Avx2.HComb4.mkNum < 2 ^ (64 * 24) := by decide +kernel

/-- `rbx` down a word. -/
theorem sub8_eq : ∀ i < 48, BitVec.ofNat 64 (8 * (i + 1)) - 8 = BitVec.ofNat 64 (8 * i) ∧
    (BitVec.ofNat 64 (8 * (i + 1)) - 8 == 0) = decide (i = 0) := by decide

/-- A word from byte `rbx` of the table at `d` to that at `o`. -/
theorem shPair_ok {s : State} (hs : Scr s base 8192) {t : Nat} (ht : s.gpr .rbx = BitVec.ofNat 64 t) {d o : Nat}
    (hd : d + t + 8 ≤ 8192) (ho : o + t + 8 ≤ 8192) :
    WP isa (.block [.mov .rax (.mem (tbl d)), .store (tbl o) .rax]) s
      fun s₁ => s₁.mem = s.mem.writeW (off base (o + t)) (word s.mem base (d + t)) ∧ KeepRegs [.rax] s s₁ := by
  have hn := hs.nowrap
  rw [show [Instr.mov .rax (.mem (tbl d)), .store (tbl o) .rax] = [Instr.mov .rax (.mem (tbl d))] ++ [.store (tbl o) .rax] from rfl,
    WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.mov .rax (.mem (tbl d))]) s (fun s₁ =>
      s₁.gpr .rax = word s.mem base (d + t) ∧ s₁.mem = s.mem ∧ KeepRegs [.rax] s s₁) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some,
      State.load64, ea_tbl hs.rdi ht, ld_sc hs (d := d + t) hd, ite_true, Option.some.injEq, exists_eq_left',
      RegUpd.gpr_setReg_self, RegUpd.mem_setReg]
    refine ⟨trivial, trivial, ⟨fun r hr => ?_, rfl, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s₁ ⟨a₁, m₁, k₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  have ht₁ : s₁.gpr .rbx = BitVec.ofNat 64 t := by rw [k₁.gpr _ (by decide), ht]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.store64, ea_tbl hs₁.rdi ht₁, st_sc hs₁ (d := o + t) ho, ite_true,
    Option.some.injEq, exists_eq_left', a₁, m₁]
  exact ⟨trivial, ⟨k₁.gpr, k₁.rd, k₁.wr⟩⟩

theorem shSub_ok {s : State} {i : Nat} (hi : i < 48) (hb : s.gpr .rbx = BitVec.ofNat 64 (8 * (i + 1))) :
    WP isa (.block [.alu .sub .rbx (.imm 8)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (8 * i) ∧ t.zf = some (decide (i = 0)) ∧ t.mem = s.mem) ∧
      KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun [hb]
  exact sub8_eq i hi

/-- `shifts`' loop invariant, `rbx = 8 i`: the words from `i` on of each copy made. -/
structure SInv (base : Addr) (s₀ s : State) (i : Nat) : Prop where
  scr : Scr s base 8192
  rbx : s.gpr .rbx = BitVec.ofNat 64 (8 * i)
  keep : KeepRegs [.rax, .rbx] s₀ s
  unch : Unch base [(6656 + 8 * i, 384 - 8 * i), (7040 + 8 * i, 384 - 8 * i), (7424 + 8 * i, 384 - 8 * i)] s₀.mem s.mem
  v1 : wordsVal s.mem base (6656 + 8 * i) (48 - i) = wordsVal s₀.mem base (6273 + 8 * i) (48 - i)
  v2 : wordsVal s.mem base (7040 + 8 * i) (48 - i) = wordsVal s₀.mem base (6274 + 8 * i) (48 - i)
  v3 : wordsVal s.mem base (7424 + 8 * i) (48 - i) = wordsVal s₀.mem base (6275 + 8 * i) (48 - i)

/-- `shBody`, as three copies and the step of `rbx`. -/
theorem shBody_eq : Impl.Fe48.X86_64.P384.Avx2.HComb4.shBody = ([.mov .rax (.mem (tbl 6265)), .store (tbl 6648) .rax] : List Instr) ++
    (([.mov .rax (.mem (tbl 6266)), .store (tbl 7032) .rax] : List Instr) ++ (([.mov .rax (.mem (tbl 6267)), .store (tbl 7416) .rax] : List Instr) ++
    ([.alu .sub .rbx (.imm 8)] : List Instr))) := rfl

/-- A round of `shifts`. -/
theorem shStep_ok {s₀ s : State} {i : Nat} (hi : i < 48) (I : SInv base s₀ s (i + 1)) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.shBody) s fun t => SInv base s₀ t i ∧ t.zf = some (decide (i = 0)) := by
  have hn := I.scr.nowrap
  rw [shBody_eq, WP.block_append_iff]
  refine WP.mono (shPair_ok I.scr I.rbx (d := 6265) (o := 6648) (by omega) (by omega)) fun s₁ ⟨m₁, k₁⟩ => ?_
  have hs₁ := I.scr.of_keepRegs k₁ (by decide)
  have b₁ : s₁.gpr .rbx = BitVec.ofNat 64 (8 * (i + 1)) := by rw [k₁.gpr _ (by decide), I.rbx]
  rw [WP.block_append_iff]
  refine WP.mono (shPair_ok hs₁ b₁ (d := 6266) (o := 7032) (by omega) (by omega)) fun s₂ ⟨m₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  have b₂ : s₂.gpr .rbx = BitVec.ofNat 64 (8 * (i + 1)) := by rw [k₂.gpr _ (by decide), b₁]
  rw [WP.block_append_iff]
  refine WP.mono (shPair_ok hs₂ b₂ (d := 6267) (o := 7416) (by omega) (by omega)) fun s₃ ⟨m₃, k₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  have b₃ : s₃.gpr .rbx = BitVec.ofNat 64 (8 * (i + 1)) := by rw [k₃.gpr _ (by decide), b₂]
  refine WP.mono (shSub_ok hi b₃) fun t ⟨⟨bt, zt, mt⟩, kt⟩ => ?_
  rw [show 6648 + 8 * (i + 1) = 6656 + 8 * i by omega, show 6265 + 8 * (i + 1) = 6273 + 8 * i by omega] at m₁
  rw [show 7032 + 8 * (i + 1) = 7040 + 8 * i by omega, show 6266 + 8 * (i + 1) = 6274 + 8 * i by omega] at m₂
  rw [show 7416 + 8 * (i + 1) = 7424 + 8 * i by omega, show 6267 + 8 * (i + 1) = 6275 + 8 * i by omega] at m₃
  have O₁ : Outside base (6656 + 8 * i) 8 s.mem s₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega)
  have O₂ : Outside base (7040 + 8 * i) 8 s₁.mem s₂.mem := by rw [m₂]; exact writeW_outside _ _ _ (by omega)
  have O₃ : Outside base (7424 + 8 * i) 8 s₂.mem t.mem := by rw [mt, m₃]; exact writeW_outside _ _ _ (by omega)
  have O : Unch base [(6656 + 8 * i, 8), (7040 + 8 * i, 8), (7424 + 8 * i, 8)] s.mem t.mem :=
    (O₁.unch.trans O₂.unch).trans O₃.unch
  -- The words written, from `s₀`'s.
  have w₁ : word t.mem base (6656 + 8 * i) = word s₀.mem base (6273 + 8 * i) := by
    rw [O₃.word (by omega) (by omega), O₂.word (by omega) (by omega), m₁, word_writeW_self,
      I.unch.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega)
        (by omega)]
  have w₂ : word t.mem base (7040 + 8 * i) = word s₀.mem base (6274 + 8 * i) := by
    rw [O₃.word (by omega) (by omega), m₂, word_writeW_self, O₁.word (by omega) (by omega),
      I.unch.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega)
        (by omega)]
  have w₃ : word t.mem base (7424 + 8 * i) = word s₀.mem base (6275 + 8 * i) := by
    rw [mt, m₃, word_writeW_self, O₂.word (by omega) (by omega), O₁.word (by omega) (by omega),
      I.unch.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega)
        (by omega)]
  have e48 : 48 - i = 48 - (i + 1) + 1 := by omega
  refine ⟨⟨hs₃.of_keepRegs kt (by decide), bt, I.keep.trans ((((k₁.trans k₂).trans k₃).mono (by decide)).trans (kt.mono (by decide))), ?_, ?_, ?_, ?_⟩,
    zt⟩
  · refine (I.unch.trans O).cover fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_self .., by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by dsimp only; omega, by dsimp only; omega⟩
  · rw [e48, wordsVal, wordsVal, w₁, show 6656 + 8 * i + 8 = 6656 + 8 * (i + 1) by omega, show 6273 + 8 * i + 8 = 6273 + 8 * (i + 1) by omega,
      O.wordsVal (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega)
        (by omega), I.v1]
  · rw [e48, wordsVal, wordsVal, w₂, show 7040 + 8 * i + 8 = 7040 + 8 * (i + 1) by omega, show 6274 + 8 * i + 8 = 6274 + 8 * (i + 1) by omega,
      O.wordsVal (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega)
        (by omega), I.v2]
  · rw [e48, wordsVal, wordsVal, w₃, show 7424 + 8 * i + 8 = 7424 + 8 * (i + 1) by omega, show 6275 + 8 * i + 8 = 6275 + 8 * (i + 1) by omega,
      O.wordsVal (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega)
        (by omega), I.v3]

theorem shLoop_ok {s₀ : State} : ∀ i s, i < 48 → SInv base s₀ s (i + 1) →
    WP isa (.loop (.block Impl.Fe48.X86_64.P384.Avx2.HComb4.shBody) .ne) s fun t => SInv base s₀ t 0 := by
  intro i s hi I
  refine WP.loop (M := isa) (body := .block Impl.Fe48.X86_64.P384.Avx2.HComb4.shBody) (c := .ne)
    (Q := fun t => SInv base s₀ t 0) (fun m (s : State) => m < 48 ∧ SInv base s₀ s (m + 1)) ?_ i s ⟨hi, I⟩
  rintro m s ⟨hm, I⟩
  refine WP.mono (shStep_ok hm I) fun t ⟨It, zt⟩ => ?_
  simp only [eval, zt, Option.map_some]
  rcases m with _ | m
  · exact .inl ⟨rfl, It⟩
  · exact .inr ⟨rfl, m, by omega, by omega, It⟩

/-- The three copies of the table of bits. -/
theorem shifts_ok {s : State} (hs : Scr s base 8192) : WP isa Impl.Fe48.X86_64.P384.Avx2.HComb4.shifts s fun t =>
    wordsVal t.mem base 6656 48 = wordsVal s.mem base 6273 48 ∧ wordsVal t.mem base 7040 48 = wordsVal s.mem base 6274 48 ∧
    wordsVal t.mem base 7424 48 = wordsVal s.mem base 6275 48 ∧ KeepRegs [.rax, .rbx] s t ∧ Outside base 6656 1152 s.mem t.mem := by
  refine WP.seq (WP.mono (show WP isa (.block [.mov32 .rbx (.imm 384)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 384 ∧ t.mem = s.mem) ∧
      KeepRegs [.rbx] s t from wpk _ (by xrun) rfl) fun a ⟨⟨ra, ma⟩, ka⟩ => ?_)
  have I : SInv base s a (47 + 1) := ⟨hs.of_keepRegs ka (by decide), ra, ka.mono (by decide), fun x _ => by rw [ma], rfl, rfl, rfl⟩
  refine WP.mono (shLoop_ok 47 a (by decide) I) fun t It => ⟨It.v1, It.v2, It.v3, It.keep, It.unch.outside (by decide)⟩

theorem knumLo_lt : VG.Impl.Fe48.X86_64.P384.knum .avx2 < 2 ^ (64 * 28) := by decide +kernel
theorem knumLo_words : ∀ i < 28, VG.Impl.Fe48.X86_64.P384.knum .avx2 / 2 ^ (64 * i) % 2 ^ 64 = cstN.getD i 0 := by decide +kernel
theorem knumHi_lt : Impl.Fe48.X86_64.P384.Avx2.HComb4.knumHi < 2 ^ (64 * 16) := by decide +kernel
theorem knumHi_words : ∀ j < 16, Impl.Fe48.X86_64.P384.Avx2.HComb4.knumHi / 2 ^ (64 * j) % 2 ^ 64 = cstN.getD (28 + j) 0 := by decide +kernel

theorem init_eq : Impl.Fe48.X86_64.P384.Avx2.HComb4.init.inlineAll =
    .seq (.block (setConst 28 3296 (VG.Impl.Fe48.X86_64.P384.knum .avx2))) Impl.Fe48.X86_64.P384.Avx2.HComb4.initR := rfl

theorem init4_ok {s : State} (hs : Scr s base 8192) : WP isa Impl.Fe48.X86_64.P384.Avx2.HComb4.init.inlineAll s fun t => CRN base t ∧
    KeepRegs [.rax, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∀ q < 1536, t.mem (off base (6272 + q)) = if (hX4 (wordsVal s.mem base 1552 6 + c0)).testBit q then 1 else 0 := by
  have hn := hs.nowrap
  rw [init_eq]
  refine WP.seq (WP.mono (setConst_ok hs (n := 28) (o := 3296) (x := VG.Impl.Fe48.X86_64.P384.knum .avx2) (by decide) knumLo_lt)
    fun k0 ⟨cv, kk, Ok⟩ => ?_)
  have hk0 := hs.of_keepRegs kk (by decide)
  have e1552 : wordsVal k0.mem base 1552 6 = wordsVal s.mem base 1552 6 := Ok.wordsVal (by omega) (by omega)
  unfold Impl.Fe48.X86_64.P384.Avx2.HComb4.initR
  refine WP.seq (WP.mono (addConst_ok hk0 (n := 6) (src := 1552) (dst := 3776) (c := c0) (by decide) (by decide) (by decide) (by decide)
    c0_lt7 (k_c0 (wordsVal_lt k0.mem base 1552 6))) fun a ⟨av, ka, Oa⟩ => ?_)
  have ha := hk0.of_keepRegs ka (by decide)
  refine WP.seq (WP.mono (bits_ok ha (n := 7) (src := 3776) (dst := 6272) (by decide) (by decide) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_)
  rw [av, e1552] at bv
  have hb := ha.of_keepRegs kb (by decide)
  refine WP.seq (WP.mono (shifts_ok hb) fun f ⟨v1, v2, v3, kf, Of⟩ => ?_)
  have hf := hb.of_keepRegs kf (by decide)
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hf (n := 32) (o := 5120) (x := 1) (by decide) (by decide)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := hf.of_keepRegs kg (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg (n := 16) (o := 3520) (x := Impl.Fe48.X86_64.P384.Avx2.HComb4.knumHi) (by decide) knumHi_lt) fun h ⟨hv, kh, Oh⟩ => ?_
  have hh := hg.of_keepRegs kh (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hh (n := 24) (o := 5376) (x := Impl.Fe48.X86_64.P384.Avx2.HComb4.mkNum) (by decide) mkNum_lt)
    fun h2 ⟨mv, kh2, Oh2⟩ => ?_
  have hh2 := hh.of_keepRegs kh2 (by decide)
  refine WP.mono (ptr4_ok h2) fun t ⟨⟨t10, tm⟩, kt⟩ => ?_
  have K : KeepRegs [.rax, .rdx, .r8, .r10, .rbx] s t := ((((kk.mono (by decide)).trans (ka.mono (by decide))).trans (kb.mono (by decide))).trans
    ((kf.mono (by decide)).trans ((kg.mono (by decide)).trans (kh.mono (by decide))))).trans
    ((kh2.mono (by decide)).trans (kt.mono (by decide)))
  have kw (i : Nat) (hi : i < 44) : word t.mem base (3296 + 8 * i) = BitVec.ofNat 64 (cstN.getD i 0) := by
    apply BitVec.eq_of_toNat_eq
    have : cstN.getD i 0 < 2 ^ 64 := by revert i; decide
    rw [tm, Oh2.unch.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
    rcases Nat.lt_or_ge i 28 with h28 | h28
    · have U := ((Oa.unch.trans Ob.unch).trans Of.unch).trans (Og.unch.trans Oh.unch)
      rw [U.word (fun w hw => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) (by omega),
        ← wordsVal_word (o := 3296) (n := 28) h28, cv, BitVec.toNat_ofNat, knumLo_words i h28]
      omega
    · rw [show 3296 + 8 * i = 3520 + 8 * (i - 28) by omega, ← wordsVal_word (o := 3520) (n := 16) (j := i - 28) (by omega), hv,
        BitVec.toNat_ofNat, knumHi_words (i - 28) (by omega), show 28 + (i - 28) = i by omega]
      omega
  have ow (i : Nat) (hi : i < 8) : word t.mem base (5120 + 32 * i) = BitVec.ofNat 64 (if i = 0 then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [tm, Oh2.unch.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega),
      Oh.unch.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega),
      show 5120 + 32 * i = 5120 + 8 * (4 * i) by omega, ← wordsVal_word (o := 5120) (n := 32) (j := 4 * i) (by omega), gv]
    rcases (by omega : i = 0 ∨ 0 < i) with rfl | h
    · decide
    · rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)), ite_eq_right (by omega)]; decide
  have mk : MkOk base t.mem := fun j hj => by
    apply BitVec.eq_of_toNat_eq
    rw [tm, ← wordsVal_word (o := 5376) (n := 24) hj, mv, BitVec.toNat_ofNat, mkNum_words j hj]
  have len28 : (cst .avx2).length = 28 := by decide
  have k28 : ∀ i < 28, cstN.getD i 0 = (cst .avx2).getD i 0 := by decide
  refine ⟨⟨⟨hs.of_keepRegs K (by decide), fun i hi => (kw i (by omega)).trans (congrArg _ (k28 i (len28 ▸ hi))), by rw [t10, hh2.rdi]⟩,
    fun i hi => ?_, ow, mk⟩, K, ?_, fun q hq => ?_⟩
  · rw [show 3520 + 8 * i = 3296 + 8 * (28 + i) by omega]; exact kw _ (by omega)
  · rw [tm]; exact (((Ok.unch.trans (Oa.unch.trans Ob.unch)).trans Of.unch).trans ((Og.unch.trans Oh.unch).trans Oh2.unch)).cover
      (by decide)
  · have Ugh := (Og.unch.trans Oh.unch).trans Oh2.unch
    have tq : t.mem (off base (6272 + q)) = f.mem (off base (6272 + q)) := by
      rw [tm]; exact ub Ugh (by omega) fun w hw => by simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with (rfl | rfl) | rfl <;> dsimp only <;> omega
    have bq (x : Nat) (hx : x < 448) : b.mem (off base (6272 + x)) = if (wordsVal s.mem base 1552 6 + c0).testBit x then 1 else 0 := bv x (by omega)
    rw [tq, hX4_bit _ hq]
    by_cases h1 : q < 384
    · rw [ub Of.unch (by omega) (by simp; omega), bq q (by omega), Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1, Nat.add_zero]
    by_cases h2 : q < 768
    · have := copy_byte (base := base) v1 (i := q - 384) (by omega)
      rw [show 6656 + (q - 384) = 6272 + q by omega, show 6273 + (q - 384) = 6272 + (q - 384 + 1) by omega] at this
      rw [this, bq _ (by omega), show q % 384 + q / 384 = q - 384 + 1 by omega]
    by_cases h3 : q < 1152
    · have := copy_byte (base := base) v2 (i := q - 768) (by omega)
      rw [show 7040 + (q - 768) = 6272 + q by omega, show 6274 + (q - 768) = 6272 + (q - 768 + 2) by omega] at this
      rw [this, bq _ (by omega), show q % 384 + q / 384 = q - 768 + 2 by omega]
    · have := copy_byte (base := base) v3 (i := q - 1152) (by omega)
      rw [show 7424 + (q - 1152) = 6272 + q by omega, show 6275 + (q - 1152) = 6272 + (q - 1152 + 3) by omega] at this
      rw [this, bq _ (by omega), show q % 384 + q / 384 = q - 1152 + 3 by omega]
end

/-! ## The digits -/

section
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb

/-- Digit `16 r + c` of `hX4 B` is digit `c` of round `r` of `B`. -/
theorem bits4 {B r c : Nat} (hr : r < 4) (hc : c < 16) :
    hLow (hX4 B) 6 4 (16 * r + c) 0 = hLow B 6 4 c r ∧ hTop (hX4 B) 6 4 (16 * r + c) 0 = hTop B 6 4 c r := by
  refine ⟨hornerS_congr fun j hj => ?_, ?_⟩
  · have hj : j < 5 := hj
    unfold hBitN
    rw [hX4_bit _ (by omega), show ((16 * r + c) * 6 * 4 + 0 + j * 4) % 384 + ((16 * r + c) * 6 * 4 + 0 + j * 4) / 384 =
      c * 6 * 4 + r + j * 4 by omega]
  · unfold hTop
    rw [hX4_bit _ (by omega), show ((16 * r + c) * 6 * 4 + 0 + (6 - 1) * 4) % 384 + ((16 * r + c) * 6 * 4 + 0 + (6 - 1) * 4) / 384 =
      c * 6 * 4 + r + (6 - 1) * 4 by omega]

theorem hpt4_eq (xy : Nat → Nat → Fin p × Fin p) {B r c : Nat} (hr : r < 4) (hc : c < 16) :
    hpt4 xy (hX4 B) (16 * r + c) = ((xy c (hIdx B 6 4 c r)).1, sgn (!hTop B 6 4 c r) (xy c (hIdx B 6 4 c r)).2) := by
  obtain ⟨l, t⟩ := bits4 (B := B) hr hc
  unfold hpt4 hIdx; rw [l, t, show (16 * r + c) % 16 = c by omega]

variable {P : Point Cv} {xy : Nat → Nat → Fin p × Fin p}

/-- A digit's point, from its comb's entry. -/
theorem dig_rep4 (hent : ∀ c < 16, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P)) {B c : Nat} (i : Nat) (hc : c < 16) :
    Rep Cv (xy c (hIdx B 6 4 c i)).1 (sgn (!hTop B 6 4 c i) (xy c (hIdx B 6 4 c i)).2) 1 (zmul (hDig B 6 4 c i) P) := by
  have r := hent c hc _ (hIdx_lt B 6 4 c i)
  rw [hDig_eq (by decide)]
  cases hTop B 6 4 c i
  · simp only [sgn, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul]
    rw [zmul_neg]
    exact r.negY
  · simp only [sgn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    exact r

/-- An entry the step read, as the point of its digit. -/
theorem ent_rep (hent : ∀ c < 16, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P)) {B r c : Nat} (hr : r < 4) (hc : c < 16)
    {x y : Fin p} (ex : x * tenc = (hpt4 xy (hX4 B) (16 * r + c)).1) (ey : y * tenc = (hpt4 xy (hX4 B) (16 * r + c)).2) :
    Rep Cv x y 1 (zmul (hDig B 6 4 c r) P) := by
  rw [tenc, Fin.mul_one] at ex ey
  rw [ex, ey, hpt4_eq xy hr hc]
  exact dig_rep4 hent r hc

/-- The mixed addition of `(x, y)`. -/
def nxt (A : J3 p) (x y : Fin p) : J3 p := A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X)

/-- A mixed addition of the point of `u + d`, where neither `u` nor `u - d` is a multiple of `n`. -/
theorem madd4 {C : Curve} {Q : Point C} (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C) (hP : onCurve C Q = true) (hP0 : Q ≠ .infinity)
    {u d : Int} (u0 : ¬ (C.n : Int) ∣ u) (u1 : ¬ (C.n : Int) ∣ u - d)
    {A : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul u Q)) {x y : Fe C} (he : Rep C x y 1 (zmul d Q)) :
    let A' := A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X); InvJ C A'.X A'.Y A'.Z (zmul (u + d) Q) := by
  intro A'
  have r := rep1 hC he
  have ne : zmul u Q ≠ .affine x y := fun e => by
    rw [← r] at e
    exact u1 (Window5.zmul_dvd hC hO hP hP0 e)
  have on : onCurve C (Point.affine x y) = true := by rw [← r]; exact hC.onCurve_zmul hP _
  have := InvJ.madd hC ha (hC.onCurve_zmul hP _) on hA (hz_ne hC hO hP hP0 u0 hA) ne
  have e' := J3.next_eq A x y
  rw [← e', ← r, hC.add_zmul hP] at this
  exact this

/-- A doubling. -/
theorem dbl4 {C : Curve} {Q : Point C} (hC : Law C) (ha : AM3 C) (hP : onCurve C Q = true) {u : Int}
    {A : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul u Q)) : InvJ C A.dbl.X A.dbl.Y A.dbl.Z (zmul (2 * u) Q) := by
  have := InvJ.dbl hC ha (hC.onCurve_zmul hP u) hA
  rw [hC.add_zmul hP, ← Int.two_mul] at this
  exact this

theorem n4 : 2 ^ (16 * 6 * 4) < 2 * Cv.n := by decide +kernel

/-- Rounds 2 and 3, before the quadrupling: the addition of comb `j`'s entry (`1 ≤ j < 16`). -/
theorem nx1 (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (hent : ∀ c < 16, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P)) (B : Nat) {r : Nat} (hr : r < 4)
    {j : Nat} (hj1 : 1 ≤ j) (hj : j < 16) {A : J3 p} (hA : InvJ Cv A.X A.Y A.Z (zmul (hLoS B 6 4 r j) P)) {x y : Fin p}
    (ex : x * tenc = (hpt4 xy (hX4 B) (16 * r + j)).1) (ey : y * tenc = (hpt4 xy (hX4 B) (16 * r + j)).2) :
    InvJ Cv (nxt A x y).X (nxt A x y).Y (nxt A x y).Z (zmul (hLoS B 6 4 r (j + 1)) P) := by
  obtain ⟨u0, u1⟩ := hamb4_up1 (B := B) (by decide) (by decide) n4 r hj1 (Nat.le_of_lt hj)
  rw [hLoS_succ]
  exact madd4 hC ha hO hP hP0 u0 (u1 hj) hA (ent_rep hent hr hj ex ey)

/-- Rounds 0 and 1, after it: the addition of comb `j`'s entry (`j < 16`). -/
theorem nx2 (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (hent : ∀ c < 16, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P)) (B : Nat) {r : Nat} (hr : r < 2)
    {j : Nat} (hj : j < 16) {A : J3 p} (hA : InvJ Cv A.X A.Y A.Z (zmul (4 * hRound B 6 4 16 (r + 2) + hLoS B 6 4 r j) P)) {x y : Fin p}
    (ex : x * tenc = (hpt4 xy (hX4 B) (16 * r + j)).1) (ey : y * tenc = (hpt4 xy (hX4 B) (16 * r + j)).2) :
    InvJ Cv (nxt A x y).X (nxt A x y).Y (nxt A x y).Z (zmul (4 * hRound B 6 4 16 (r + 2) + hLoS B 6 4 r (j + 1)) P) := by
  obtain ⟨u0, u1⟩ := hamb4_up2 (B := B) (by decide) (by decide) n4 (r + 2) r (Nat.le_of_lt hj)
  rw [hLoS_succ, ← Int.add_assoc]
  exact madd4 hC ha hO hP hP0 u0 (u1 hj) hA (ent_rep hent (by omega) hj ex ey)
end

/-! ## The loops -/

section
variable {base T : Addr}
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb

/-- Before step `j` of a loop whose `rbx` counts down from `top`: chain A's point is `fA j`'s and chain B's `fB j`'s. -/
structure LI4 (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (X : Nat) (P : Point Cv) (top : Nat) (fA fB : Nat → Int)
    (s : State) (j : Nat) (t : State) : Prop where
  rdy : CRN base t
  ent : HEnt4 base T xy X t
  rbx : t.gpr .rbx = BitVec.ofNat 64 (top - j)
  keep : CKN base lpR s t
  acc : ∃ A B : J3 p, HoldsA U 0 8 t accK (accV A B) ∧ InvJ Cv A.X A.Y A.Z (zmul (fA j) P) ∧ InvJ Cv B.X B.Y B.Z (zmul (fB j) P)

/-- The additions of a loop's steps from `j₀` on: digit `63 - (top - j)` to chain A, `79 - (top - j)` to chain B. -/
def NxF (xy : Nat → Nat → Fin p × Fin p) (X : Nat) (P : Point Cv) (top j₀ : Nat) (fA fB : Nat → Int) : Prop :=
  ∀ j, j₀ ≤ j → j < 16 →
    (∀ A : J3 p, InvJ Cv A.X A.Y A.Z (zmul (fA j) P) → ∀ x y : Fin p, x * tenc = (hpt4 xy X (63 - (top - j))).1 →
      y * tenc = (hpt4 xy X (63 - (top - j))).2 → InvJ Cv (nxt A x y).X (nxt A x y).Y (nxt A x y).Z (zmul (fA (j + 1)) P)) ∧
    (∀ A : J3 p, InvJ Cv A.X A.Y A.Z (zmul (fB j) P) → ∀ x y : Fin p, x * tenc = (hpt4 xy X (79 - (top - j))).1 →
      y * tenc = (hpt4 xy X (79 - (top - j))).2 → InvJ Cv (nxt A x y).X (nxt A x y).Y (nxt A x y).Z (zmul (fB (j + 1)) P))

theorem pstep_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {P : Point Cv} {top j₀ N : Nat} {fA fB : Nat → Int}
    (hN : NxF xy X P top j₀ fA fB) (htop : 31 ≤ top) (htop' : top < 64) (hNt : N + 16 = top) {s t : State} {j : Nat} (hj0 : j₀ ≤ j)
    (hj : j < 16) (I : LI4 base T xy X P top fA fB s j t) :
    WP isa (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.step.inlineAll (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 N))])) t
      fun u => LI4 base T xy X P top fA fB s (j + 1) u ∧ u.zf = some (decide (j + 1 = 16)) := by
  obtain ⟨A, B, H, hA, hB⟩ := I.acc
  refine WP.seq (WP.mono (step_ok I.rdy I.ent (r := top - j) (by omega) (by omega) I.rbx H)
    fun a ⟨ka, ra, ea, ba, xa, ya, xb, yb, exa, eya, exb, eyb, Ha⟩ => ?_)
  refine WP.mono_syms (cmpRbx_ok a (i := top - j - 1) (N := N) (by omega) (by omega) ba) fun u ⟨⟨zu, bu, mu, _, _⟩, ku⟩ su => ?_
  have k : CKN base lpR a u := .regs (ku.mono (by decide)) mu
  have hu := ra.ck k (by decide)
  obtain ⟨nA, nB⟩ := hN j hj0 hj
  refine ⟨⟨hu, hent4_next ea ku (W := []) (by rw [mu]; exact Unch.refl _ _ _) (fun _ h => absurd h (List.not_mem_nil)) su,
    by rw [bu, Nat.sub_sub], I.keep.trans (ka.trans k), nxt A xa ya, nxt B xb yb,
    holdsA_mem ra.cr.scr.rdi hu.cr.scr.rdi mu accK_slots Ha, nA A hA xa ya exa eya, nB B hB xb yb exb eyb⟩,
    by rw [zu]; exact congrArg some (decide_eq_decide.2 (by omega))⟩

theorem phase_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {P : Point Cv} {top j₀ N : Nat} {fA fB : Nat → Int}
    (hN : NxF xy X P top j₀ fA fB) (htop : 31 ≤ top) (htop' : top < 64) (hNt : N + 16 = top) (hj0 : j₀ < 16) {s t : State}
    (I : LI4 base T xy X P top fA fB s j₀ t) :
    WP isa (.loop (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.step.inlineAll (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 N))])) .ne) t
      (LI4 base T xy X P top fA fB s 16) :=
  VG.Proof.Weierstrass.X86_64.countLoop_ok (Q := LI4 base T xy X P top fA fB s 16) (Inv := fun r u => LI4 base T xy X P top fA fB s (16 - r) u)
    (n := 16 - j₀)
    (fun r u h1 h2 hi => WP.mono (pstep_ok hN htop htop' hNt (j := 16 - r) (by omega) (by omega) hi) fun v ⟨hv, zv⟩ =>
      ⟨by rw [show 16 - (r - 1) = 16 - r + 1 by omega]; exact hv, by rw [zv]; exact congrArg some (decide_eq_decide.2 (by omega))⟩)
    (fun _ h => by rw [Nat.sub_zero] at h; exact h) (by omega) (by rw [show 16 - (16 - j₀) = j₀ by omega]; exact I)
end

/-! ## The comb -/

section
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv}
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Weierstrass.X86_64 (powClob)
open VG.Impl.Fe48.X86_64.P384.HComb (c0 k1)
open VG.Impl.Weierstrass.X86_64 (fprogB)
open VG.Proof.Fe48.X86_64.P384.Comb (MP rho tm)

/-- What the comb writes. -/
def fW4 : List (Nat × Nat) := iW ++ cWN ++ VG.Proof.Fe48.X86_64.P384.Avx2.Comb.oW

theorem rho_ne : rho ≠ 0 := by decide +kernel
theorem c0_eq : c0 = VG.Proof.P384.hc64 := by decide +kernel
theorem k1_eq : k1 = VG.Proof.P384.hk64 := by decide +kernel
theorem n_odd4 : Cv.n % 2 = 1 := by decide +kernel

theorem hLoS_zero4 (B t s i : Nat) : hLoS B t s i 0 = 0 := rfl

theorem n_le4 : Cv.n ≤ 2 ^ (16 * 6 * 4) := by
  have := VG.Proof.P384.hcn64
  show Spec.P384.curve.n ≤ _
  generalize 2 ^ (16 * 6 * 4) = X at this ⊢
  generalize Spec.P384.curve.n = n at this ⊢
  omega

theorem c0_form : c0 = (2 ^ (16 * 6 * 4) - 1 - Cv.n) / 2 := by
  have := VG.Proof.P384.hcn64
  generalize 2 ^ (16 * 6 * 4) = X at this ⊢
  generalize Spec.P384.curve.n = n at this ⊢
  rw [c0_eq]
  omega

theorem nxt_jp (x y x' y' : Fin p) : nxt (jp x y) x' y' = (jp x y).next (y' - y) (x' - x) := by
  simp only [nxt, jp, Fin.one_mul]

theorem keep0 (s : State) : CKN base lpR s s := .regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl

/-- `ρ (X Z³, Y Z², Z⁵)` of the comb's sum. -/
theorem one8 (v : Fin p) : 1 * 1 * 1 * 1 * (1 * 1 * 1 * 1) * v * rho = rho * v := by
  simp only [Fin.one_mul]; exact Fin.mul_comm _ _

theorem one9 (v : Fin p) : 1 * (1 * 1 * 1 * 1 * (1 * 1 * 1 * 1)) * v * rho = rho * v := by
  simp only [Fin.one_mul]; exact Fin.mul_comm _ _

/-- The comb's sum, for `k` but `k₁` and `n - k₁`. -/
theorem sum4_rep (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (h2 : Spec.Weierstrass.add P P = G Cv) (hn : mul Cv.n P = .infinity) {k : Nat} (h0 : 0 < k) (h1 : k < Cv.n) (hk1 : k ≠ k1)
    (hk2 : k ≠ Cv.n - k1) {A0 A1 : J3 p}
    (hA : InvJ Cv A0.X A0.Y A0.Z (zmul (4 * hRound (k + c0) 6 4 16 2 + hLoS (k + c0) 6 4 0 16) P))
    (hB : InvJ Cv A1.X A1.Y A1.Z (zmul (4 * hRound (k + c0) 6 4 16 3 + hLoS (k + c0) 6 4 1 16) P)) :
    InvJ Cv (A0.add A1.dbl).X (A0.add A1.dbl).Y (A0.add A1.dbl).Z (mul k (G Cv)) ∧ mul k (G Cv) ≠ .infinity := by
  have e2 : (4 * hRound (k + c0) 6 4 16 2 + hLoS (k + c0) 6 4 0 16) + 2 * (4 * hRound (k + c0) 6 4 16 3 + hLoS (k + c0) 6 4 1 16) =
      hHi (k + c0) 6 4 16 0 := by
    rw [← hamb4_two, hLoS_round, hLoS_round]; rfl
  have e3 : (4 * hRound (k + c0) 6 4 16 2 + hLoS (k + c0) 6 4 0 16) - 2 * (4 * hRound (k + c0) 6 4 16 3 + hLoS (k + c0) 6 4 1 16) =
      hHalf (k + VG.Proof.P384.hc64) 6 16 0 - 2 * hHalf (k + VG.Proof.P384.hc64) 6 16 1 := by
    rw [hLoS_round, hLoS_round, ← c0_eq]; rfl
  have eh : hHi (k + c0) 6 4 16 0 = 2 * (k : Int) - Cv.n :=
    hHi_zero_eq h1 n_le4 n_odd4 (by decide) (by rw [c0_form])
  have h4 : ¬ (Cv.n : Int) ∣ (4 * hRound (k + c0) 6 4 16 2 + hLoS (k + c0) 6 4 0 16) +
      2 * (4 * hRound (k + c0) 6 4 16 3 + hLoS (k + c0) 6 4 1 16) := fun d => by
    rw [e2, eh] at d
    have d' : (Cv.n : Int) ∣ 2 * k := by
      have := Int.dvd_add d (Int.dvd_refl (Cv.n : Int)); rwa [Int.sub_add_cancel] at this
    obtain ⟨m, hm⟩ := hdvd_two n_odd4 d'
    have : (0 : Int) < m := by
      rcases Int.lt_or_le 0 m with h | h
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg Cv.n); omega
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ m by omega) (Int.natCast_nonneg Cv.n)
    omega
  have h3 : ¬ (Cv.n : Int) ∣ (4 * hRound (k + c0) 6 4 16 2 + hLoS (k + c0) 6 4 0 16) -
      2 * (4 * hRound (k + c0) 6 4 16 3 + hLoS (k + c0) 6 4 1 16) := by
    rw [e3]; exact VG.Proof.P384.hdiff64 h1 (by rw [← k1_eq]; exact hk1) (by rw [← k1_eq]; exact hk2)
  have hs := hamb2_sum hC ha hO hP hP0 n_odd4 (hamb4_up2 (B := k + c0) (by decide) (by decide) n4 2 0 (Nat.le_refl 16)).1
    (hamb4_up2 (B := k + c0) (by decide) (by decide) n4 3 1 (Nat.le_refl 16)).1 h3 h4 hA hB
  have hf : zmul ((4 * hRound (k + c0) 6 4 16 2 + hLoS (k + c0) 6 4 0 16) + 2 * (4 * hRound (k + c0) 6 4 16 3 + hLoS (k + c0) 6 4 1 16)) P =
      mul k (G Cv) := by
    have hfin := hamb_final hC hP h2 hn h1 n_le4 (by decide) n_odd4
    rw [← c0_form] at hfin
    rw [e2, hHi_zero]
    exact hfin
  refine ⟨hf ▸ hs, fun e => h4 ?_⟩
  have := Window5.zmul_dvd hC hO hP hP0 ((hf.trans e).trans (zmul_zero' P).symm)
  rwa [Int.sub_zero] at this

theorem comb4_ok {M : Impl.Mont.Mod} (h : MP M) (hI : (fprogB M [.mul 832 832 880]).InlineOk = true) {s : State} (hs : Scr s base 8192)
    (hM : ModOkW M 8192 p s.mem base) (hT : HTab4 base T xy s)
    (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) (h2 : Spec.Weierstrass.add P P = G Cv)
    (hn : mul Cv.n P = .infinity) (hent : ∀ c < 16, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P)) {k : Nat}
    (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (Impl.Fe48.X86_64.P384.Avx2.HComb4.comb M).inlineAll s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW4 s.mem t.mem ∧
      ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Cv.n → k ≠ k1 → k ≠ Cv.n - k1 → Rep Cv (tm base t.mem 736) (tm base t.mem 784) (tm base t.mem 832) (mul k (G Cv))) := by
  have e0 : (Impl.Fe48.X86_64.P384.Avx2.HComb4.comb M).inlineAll = .seq Impl.Fe48.X86_64.P384.Avx2.HComb4.init.inlineAll
      (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.start.inlineAll
      (.seq (.loop (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.step.inlineAll (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 15))])) .ne)
      (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.dbl2.inlineAll (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.dbl2.inlineAll
      (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 63))])
      (.seq (.loop (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.step.inlineAll (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 47))])) .ne)
      (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.dbl3.inlineAll (.seq Impl.Fe48.X86_64.P384.Avx2.HComb4.sum.inlineAll
        (Impl.Fe48.X86_64.P384.Avx2.HComb4.toR M).inlineAll)))))))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init4_ok hs) fun a ⟨ra, ka, Ua, bits⟩ sa => ?_)
  rw [hk] at bits
  have Ea : HEnt4 base T xy (hX4 (k + c0)) a := ⟨hT.next ka Ua (by decide) sa, bits⟩
  -- the first two combs of rounds 2 and 3
  refine WP.seq (WP.mono (start_ok ra Ea) fun b ⟨kb, rb, eb, bb, xa, ya, xb, yb, xa', ya', xb', yb', exa, eya, exb, eyb, exa', eya', exb', eyb', Hb⟩ => ?_)
  have f0 : ∀ r < 4, ∀ {x y : Fin p}, x * tenc = (hpt4 xy (hX4 (k + c0)) (16 * r + 0)).1 → y * tenc = (hpt4 xy (hX4 (k + c0)) (16 * r + 0)).2 →
      InvJ Cv (jp x y).X (jp x y).Y (jp x y).Z (zmul (hLoS (k + c0) 6 4 r 1) P) := fun r hr x y ex ey => by
    have e : hLoS (k + c0) 6 4 r 1 = hDig (k + c0) 6 4 0 r := by rw [hLoS_succ]; exact Int.zero_add _
    rw [e, rep1 hC (ent_rep hent hr (by decide) ex ey)]
    exact InvJ.affine hC _ _
  have hA1 := nx1 hC ha hO hP hP0 hent (k + c0) (r := 2) (by decide) (j := 1) (Nat.le_refl 1) (by decide) (f0 2 (by decide) exa eya) exa' eya'
  have hB1 := nx1 hC ha hO hP hP0 hent (k + c0) (r := 3) (by decide) (j := 1) (Nat.le_refl 1) (by decide) (f0 3 (by decide) exb eyb) exb' eyb'
  rw [nxt_jp] at hA1 hB1
  have I1 : LI4 base T xy (hX4 (k + c0)) P 31 (fun j => hLoS (k + c0) 6 4 2 j) (fun j => hLoS (k + c0) 6 4 3 j) b 2 b :=
    ⟨rb, eb, bb, keep0 b, _, _, Hb, hA1, hB1⟩
  have N1 : NxF xy (hX4 (k + c0)) P 31 2 (fun j => hLoS (k + c0) 6 4 2 j) (fun j => hLoS (k + c0) 6 4 3 j) := fun j hj0 hj =>
    ⟨fun A hA x y ex ey => nx1 hC ha hO hP hP0 hent (k + c0) (r := 2) (by decide) (by omega) hj hA
        (by rw [show 16 * 2 + j = 63 - (31 - j) by omega]; exact ex) (by rw [show 16 * 2 + j = 63 - (31 - j) by omega]; exact ey),
      fun A hA x y ex ey => nx1 hC ha hO hP hP0 hent (k + c0) (r := 3) (by decide) (by omega) hj hA
        (by rw [show 16 * 3 + j = 79 - (31 - j) by omega]; exact ex) (by rw [show 16 * 3 + j = 79 - (31 - j) by omega]; exact ey)⟩
  -- rounds 2 and 3, combs 2 to 15
  refine WP.seq (WP.mono (phase_ok N1 (by decide) (by decide) (N := 15) rfl (by decide) I1) fun d Id => ?_)
  obtain ⟨A0, A1, Hd, hA0, hB0⟩ := Id.acc
  -- quadrupled
  refine WP.seq (WP.mono_syms (dbl2_ok Id.rdy Hd) fun e ⟨ke, re, He⟩ se => ?_)
  refine WP.seq (WP.mono_syms (dbl2_ok re He) fun f ⟨kf, rf, Hf⟩ sf => ?_)
  refine WP.seq (WP.mono_syms (movRbx_ok f (k := 63) (by decide)) fun g ⟨⟨gb, gm⟩, kg⟩ sg => ?_)
  have kg' : CKN base lpR f g := .regs (kg.mono (by decide)) gm
  have rg := rf.ck kg' (by decide)
  have kdg : CKN base lpR d g := ((ke.mono (by decide)).trans (kf.mono (by decide))).trans kg'
  have Eg := hent4_next Id.ent kdg.keep kdg.unch cWN_hent (sg.trans (sf.trans se))
  have q4 : ∀ r < 2, ∀ {A : J3 p}, InvJ Cv A.X A.Y A.Z (zmul (hLoS (k + c0) 6 4 (r + 2) 16) P) →
      InvJ Cv A.dbl.dbl.X A.dbl.dbl.Y A.dbl.dbl.Z (zmul (4 * hRound (k + c0) 6 4 16 (r + 2) + hLoS (k + c0) 6 4 r 0) P) :=
    fun r _ A hA => by
      have e : (2 : Int) * (2 * hLoS (k + c0) 6 4 (r + 2) 16) = 4 * hRound (k + c0) 6 4 16 (r + 2) + hLoS (k + c0) 6 4 r 0 := by
        rw [hLoS_round, hLoS_zero4]; generalize hRound (k + c0) 6 4 16 (r + 2) = X; omega
      rw [← e]
      exact dbl4 hC ha hP (dbl4 hC ha hP hA)
  have I2 : LI4 base T xy (hX4 (k + c0)) P 63 (fun j => 4 * hRound (k + c0) 6 4 16 2 + hLoS (k + c0) 6 4 0 j)
      (fun j => 4 * hRound (k + c0) 6 4 16 3 + hLoS (k + c0) 6 4 1 j) g 0 g :=
    ⟨rg, Eg, gb, keep0 g, _, _, holdsA_mem rf.cr.scr.rdi rg.cr.scr.rdi gm accK_slots Hf, q4 0 (by decide) hA0, q4 1 (by decide) hB0⟩
  have N2 : NxF xy (hX4 (k + c0)) P 63 0 (fun j => 4 * hRound (k + c0) 6 4 16 2 + hLoS (k + c0) 6 4 0 j)
      (fun j => 4 * hRound (k + c0) 6 4 16 3 + hLoS (k + c0) 6 4 1 j) := fun j _ hj =>
    ⟨fun A hA x y ex ey => nx2 hC ha hO hP hP0 hent (k + c0) (r := 0) (by decide) hj hA
        (by rw [show 16 * 0 + j = 63 - (63 - j) by omega]; exact ex) (by rw [show 16 * 0 + j = 63 - (63 - j) by omega]; exact ey),
      fun A hA x y ex ey => nx2 hC ha hO hP hP0 hent (k + c0) (r := 1) (by decide) hj hA
        (by rw [show 16 * 1 + j = 79 - (63 - j) by omega]; exact ex) (by rw [show 16 * 1 + j = 79 - (63 - j) by omega]; exact ey)⟩
  -- rounds 0 and 1
  refine WP.seq (WP.mono (phase_ok N2 (by decide) (by decide) (N := 47) rfl (by decide) I2) fun i Ii => ?_)
  obtain ⟨A0', A1', Hi, hA0', hB0'⟩ := Ii.acc
  refine WP.seq (WP.mono (dbl3_ok Ii.rdy Hi) fun j ⟨kj, rj, Hj⟩ => ?_)
  refine WP.seq (WP.mono (sum4_ok rj Hj) fun l ⟨kl, rl, Hl⟩ => ?_)
  have K : CKN base lpR a l := ((((kb.trans Id.keep).trans kdg).trans Ii.keep).trans (kj.mono (by decide))).trans (kl.mono (by decide))
  have U : Unch base fW4 s.mem l.mem := (Ua.trans K.unch).cover (by decide)
  refine WP.mono (toR4_ok h hI rl.cr (hM.unch U (by rw [h.n, h.mo]; decide) nw) (holds_of_A Hl)) fun t ⟨F, Mt, lt, ex, ey, ez⟩ => ?_
  refine ⟨(ka.mono (by decide)).trans ((K.keep.mono (by decide)).trans F.keep), (U.trans F.unch).cover (by decide), Mt, lt,
    fun h0 h1 hk1 hk2 => ?_⟩
  obtain ⟨hJ, hne⟩ := sum4_rep hC ha hO hP hP0 h2 hn h0 h1 hk1 hk2 hA0' hB0'
  exact out_rep hC rho_ne hJ hne (ex.trans (one8 _)) (ey.trans (one8 _)) (ez.trans (one9 _))
end

end VG.Proof.Fe48.X86_64.P384.Avx2.HComb4
