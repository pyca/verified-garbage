module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Mul8n
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Weierstrass.HambTwo

/-!
# P-384 on x86-64 with AVX512_IFMA: the blocks of products and additions

The doubling, the entry's `R` and `P` after it, and the addition of
`Impl/Fe48/X86_64/P384HComb4.lean` on `ymm` registers, as each half of the
`zmm` registers runs them (`Wide.lean`, with the slots of `geo4`): the elements
their blocks leave (`dO1`–`dO4`, `pO1`, `pO2`, `mO1`–`mO4`), which the kernel
checks (`Runu`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Quad

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.HComb4
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Spec.P384 (p)

/-- The slots of the accumulators' elements, from `W4`, each half of each element's limbs in a slot of its own. -/
def geo4 : Wide.Geo := ⟨4096, 1536, 4096, 3296⟩

/-- The slot of a half of a limb. -/
def hsl (m : MemOp) : MemOp := at_ .rdi (4096 + (m.disp.toNat - 4096) / 2)

/-- The same instruction on `ymm` registers, with a half of each slot. -/
def narG : Instr → Instr
  | .e5op o => match Wide.narO o with | some o' => .eop o' | none => .e5op o
  | .e5Broadcast d m => .evLoad d m
  | .e5Load d m => .evLoad d (if m.base = .rdi then hsl m else m)
  | .e5Store m r => .evStore (hsl m) r
  | i => i

/-- What each half of the quadrupling's blocks runs. -/
def nY (l : List Instr) : List Instr := l.map narG

theorem nar_madd1 : Wide.nar geo4 madd1N = some (nY madd1N) := by kernel_rfl
theorem nar_stSE : Wide.nar geo4 stSE = some (nY stSE) := by kernel_rfl
theorem nar_madd2 : Wide.nar geo4 madd2L = some (nY madd2L) := by kernel_rfl
theorem nar_madd3 : Wide.nar geo4 (Comb.madd3 8 W4 true) = some (nY (Comb.madd3 8 W4 true)) := by kernel_rfl
theorem nar_madd4 : Wide.nar geo4 (Comb.madd4 8 W4 true) = some (nY (Comb.madd4 8 W4 true)) := by kernel_rfl

/-- A mask's words. -/
def sgN (b : Bool) : Nat := if b then 2 ^ 64 - 1 else 0

/-- The blocks' parameters: the constants at `r10` while the masks are `a` and `b`, and the slots. -/
def parQ (a b : Nat) : Par := ⟨.r10, cstM a b, fun _ => 0, 5632, [(4096, 1536)], 0⟩

/-! ## The addition's blocks -/

/-- The elements at an addition's start: the accumulator, `R` and `P`, and the entry. -/
def mK0 : List Ent := [⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 4⟩, ⟨176, 2, 3⟩, ⟨176, 3, 5⟩, ⟨192, 0, 1⟩, ⟨192, 1, 1⟩]
def mO1 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨5, 1, false⟩]⟩, ⟨8, 0, [⟨6, 1, false⟩]⟩, ⟨8, 1, [⟨7, 1, false⟩]⟩, ⟨8, 2, [⟨4, 1, false⟩]⟩, ⟨8, 3, [⟨5, 1, false⟩]⟩, ⟨168, 0, [⟨0, 1, false⟩]⟩, ⟨168, 1, [⟨1, 1, false⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩]⟩, ⟨176, 2, [⟨4, 1, false⟩]⟩, ⟨176, 3, [⟨5, 1, false⟩]⟩]
def mOS : List Out := [⟨160, 0, [⟨0, 1, false⟩]⟩, ⟨160, 1, [⟨1, 1, false⟩]⟩, ⟨160, 2, [⟨2, 1, false⟩]⟩, ⟨160, 3, [⟨3, 1, false⟩]⟩, ⟨168, 0, [⟨4, 1, false⟩]⟩, ⟨168, 1, [⟨5, 1, false⟩]⟩, ⟨168, 2, [⟨6, 1, false⟩]⟩, ⟨168, 3, [⟨7, 1, false⟩]⟩, ⟨176, 2, [⟨8, 1, false⟩]⟩, ⟨176, 3, [⟨9, 1, false⟩]⟩]
/-- The elements after the first products, all in slots. -/
def mKA : List Ent := [⟨160, 0, 1⟩, ⟨160, 1, 1⟩, ⟨160, 2, 1⟩, ⟨160, 3, 1⟩, ⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 4⟩, ⟨176, 2, 3⟩, ⟨176, 3, 5⟩]
def mO2 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨4, 1, false⟩]⟩, ⟨0, 2, [⟨7, 1, false⟩]⟩, ⟨0, 3, [⟨9, 1, false⟩]⟩, ⟨8, 0, [⟨3, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩]⟩, ⟨8, 2, [⟨3, 1, false⟩]⟩, ⟨8, 3, [⟨3, 1, false⟩]⟩, ⟨160, 0, [⟨0, 1, false⟩]⟩, ⟨160, 1, [⟨1, 1, false⟩]⟩, ⟨160, 2, [⟨2, 1, false⟩]⟩, ⟨168, 0, [⟨4, 1, false⟩]⟩, ⟨168, 1, [⟨5, 1, false⟩]⟩, ⟨168, 2, [⟨6, 1, false⟩]⟩, ⟨168, 3, [⟨7, 1, false⟩]⟩, ⟨176, 2, [⟨8, 1, false⟩]⟩]
def mO3 : List Out := [⟨0, 0, [⟨8, 1, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨11, 1, false⟩]⟩, ⟨0, 3, [⟨9, 1, false⟩]⟩, ⟨8, 0, [⟨3, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩]⟩, ⟨8, 2, [⟨2, 3, false⟩, ⟨3, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨8, 3, [⟨3, 1, false⟩]⟩, ⟨160, 0, [⟨4, 1, false⟩]⟩, ⟨160, 1, [⟨5, 1, false⟩]⟩, ⟨168, 0, [⟨7, 1, false⟩]⟩, ⟨168, 1, [⟨8, 1, false⟩]⟩, ⟨168, 2, [⟨9, 1, false⟩]⟩, ⟨168, 3, [⟨10, 1, false⟩]⟩, ⟨184, 0, [⟨0, 1, false⟩]⟩, ⟨184, 1, [⟨1, 1, false⟩]⟩, ⟨184, 2, [⟨2, 2, true⟩, ⟨3, 1, true⟩, ⟨6, 1, false⟩]⟩]
def mK4 : List Ent := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩, ⟨160, 0, 1⟩, ⟨160, 1, 1⟩, ⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 4⟩, ⟨184, 0, 1⟩, ⟨184, 1, 1⟩, ⟨184, 2, 4⟩]
/-- The elements after the addition, or of the accumulator kept. -/
def mO4 (k : Bool) : List Out := if k then [⟨168, 0, [⟨6, 1, false⟩]⟩, ⟨168, 1, [⟨7, 1, false⟩]⟩, ⟨168, 2, [⟨8, 1, false⟩]⟩, ⟨168, 3, [⟨9, 1, false⟩]⟩, ⟨176, 2, [⟨5, 1, false⟩, ⟨8, 1, true⟩]⟩, ⟨176, 3, [⟨4, 1, false⟩, ⟨9, 1, true⟩]⟩] else [⟨168, 0, [⟨11, 1, false⟩]⟩, ⟨168, 1, [⟨0, 1, false⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩, ⟨3, 1, true⟩]⟩, ⟨168, 3, [⟨12, 1, false⟩]⟩, ⟨176, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨176, 3, [⟨10, 1, false⟩, ⟨12, 1, true⟩]⟩]
/-- The accumulator, and `R` and `P` for the next entry. -/
def mKF : List Ent := [⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 4⟩, ⟨176, 2, 3⟩, ⟨176, 3, 5⟩]

def mBA : List NBlk := [.lin mO1 (nY madd1N), .mul, .lin mOS (nY stSE)]
def mBB : List NBlk := [.lin mO2 (nY madd2L), .mul, .lin mO3 (nY (Comb.madd3 8 W4 true)), .mul]

theorem mrunA (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] mK0 mBA mKA) = true := by kernel_rfl
theorem mrunB (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] mKA mBB mK4) = true := by kernel_rfl
theorem mrun4 (k : Bool) (b : Nat) : linChku (parQ (if k then 2 ^ 64 - 1 else 0) b) 8 U8 mK4 (mO4 k) (nY (Comb.madd4 8 W4 true)) = some () := by
  cases k <;> kernel_rfl
def mBBk (k : Bool) : List NBlk := mBB ++ [.lin (mO4 k) (nY (Comb.madd4 8 W4 true))]
theorem mrunBk (k : Bool) (b : Nat) : decide (Runu (parQ (sgN k) b) 8 8 U8 [] mKA (mBBk k) mKF) = true := by
  cases k <;> kernel_rfl
theorem mle4 (k : Bool) : LeK (outK mK4 (mO4 k) 0) mKF := by cases k <;> decide

/-! ## Slot `SN` kept through the second halves

The next entry is written to `SN` between an addition's (or before the entry's) two
halves, so the second half keeps its elements (`keepB`). -/

/-- Slot `SN`'s elements. -/
def sn2 : List Ent := [⟨192, 0, 1⟩, ⟨192, 1, 1⟩]

theorem mrunBk2 (k : Bool) (b : Nat) : decide (Runu (parQ (sgN k) b) 8 8 U8 [] (mKA ++ sn2) (keepB 192 10 (mBBk k)) (mKF ++ sn2)) = true := by
  cases k <;> kernel_rfl
theorem mwf (k : Bool) : WfB 10 (mBBk k) = true ∧ lenB 10 (mBBk k) = 6 := by cases k <;> decide
theorem mrunA2 (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] (mK0 ++ sn2) (keepB 192 8 mBA) (mKA ++ sn2)) = true := by kernel_rfl
theorem mawf : WfB 8 mBA = true ∧ lenB 8 mBA = 10 := by decide

/-! ## The accumulators' start

From the first points `(x, y)` in slot `ST` and `(x', y')` in slot `SE`:
`[x', y', y, x]` (`start1`), then with one in the second vector, `(1, 1, y, x)`
into slot `SA` and `R` and `P` into `SB` (`start2`). The masks for the
additions are not yet written, so the constants are only the first thirty
words (`parS`). -/

def parS : Par := ⟨.r10, VG.Proof.Fe48.X86_64.P384.kwLit, fun _ => 0, 5632, [(4096, 1536)], 0⟩

theorem nar_start1 : Wide.nar geo4 (Comb.start1 8 W4) = some (nY (Comb.start1 8 W4)) := by kernel_rfl
theorem nar_start2 : Wide.nar geo4 (Comb.start2 8 W4) = some (nY (Comb.start2 8 W4)) := by kernel_rfl

def sK0 : List Ent := [⟨184, 0, 1⟩, ⟨184, 1, 1⟩, ⟨160, 0, 1⟩, ⟨160, 1, 1⟩]
def sO1 : List Out := [⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨1, 1, false⟩]⟩, ⟨0, 3, [⟨0, 1, false⟩]⟩]
def sK1 : List Ent := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩, ⟨8, 0, 1⟩, ⟨8, 1, 1⟩, ⟨8, 2, 1⟩, ⟨8, 3, 1⟩]
def sO2 : List Out := [⟨168, 0, [⟨4, 1, false⟩]⟩, ⟨168, 1, [⟨5, 1, false⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩]⟩,
  ⟨176, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩]⟩, ⟨176, 3, [⟨0, 1, false⟩, ⟨3, 1, true⟩]⟩]

theorem srun1 : linChku parS 8 U8 sK0 sO1 (nY (Comb.start1 8 W4)) = some () := by kernel_rfl
theorem srun2 : linChku parS 8 U8 sK1 sO2 (nY (Comb.start2 8 W4)) = some () := by kernel_rfl
theorem sle1 : LeK (outK sK0 sO1 U8.d) (sK1.take 4) := by decide
theorem sle2 : LeK (outK sK1 sO2 U8.d) mKF := by decide

/-! ## What the blocks compute -/

section
variable {m : Nat} [NeZero m]

theorem nseqX_append (x : Nat → Fin m) : ∀ l l' : List NBlk, nseqX x (l ++ l') = nseqX (nseqX x l) l'
  | [], _ => rfl
  | b :: l, l' => nseqX_append (b.val x) l l'

open VG.Proof.Weierstrass in
/-- A doubling, as the doubling's products have it. -/
theorem dbl_eq (X Y Z : Fin m) :
    (OddComb.J3.dbl ⟨X, Y, Z⟩).X = 3 * ((X - Z * Z) * (X + Z * Z)) * (3 * ((X - Z * Z) * (X + Z * Z))) - 2 * (X * (2 * Y * (2 * Y))) ∧
    (OddComb.J3.dbl ⟨X, Y, Z⟩).Y = 3 * ((X - Z * Z) * (X + Z * Z)) * (3 * (X * (2 * Y * (2 * Y))) - 3 * ((X - Z * Z) * (X + Z * Z)) * (3 * ((X - Z * Z) * (X + Z * Z))))
      - 2 * Y * (2 * Y * (2 * Y)) * Y ∧
    (OddComb.J3.dbl ⟨X, Y, Z⟩).Z * (OddComb.J3.dbl ⟨X, Y, Z⟩).Z = Z * Z * (2 * Y * (2 * Y)) ∧
    (OddComb.J3.dbl ⟨X, Y, Z⟩).Z * (OddComb.J3.dbl ⟨X, Y, Z⟩).Z * (OddComb.J3.dbl ⟨X, Y, Z⟩).Z = 2 * Y * (2 * Y * (2 * Y)) * (Z * Z * Z) := by
  simp only [OddComb.J3.dbl, VG.Proof.Weierstrass.dblJF]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

open VG.Proof.Weierstrass in

set_option linter.unusedSimpArgs false in
theorem msA (ZZ ZZZ Y X R P x y : Fin m) : nseqX (fun i => [ZZ, ZZZ, Y, X, R, P, x, y].getD i 0) mBA =
    fun i => [ZZ * x, ZZZ * y, R * R, P * P, ZZ, ZZZ, Y, X, R, P].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, mBA, mO1, mOS, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, mBA, mO1, mOS]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem msB1 (is : List Instr) (a b c d ZZ ZZZ Y X R P : Fin m) : (NBlk.val (NBlk.val (fun i => [a, b, c, d, ZZ, ZZZ, Y, X, R, P].getD i 0) (.lin mO2 is)) .mul) =
    fun i => [a * d, ZZ * d, X * d, P * d, a, b, c, ZZ, ZZZ, Y, X, R].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, mO2, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, mO2]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem msB2 (is : List Instr) (e f g h a b c ZZ ZZZ Y X R : Fin m) : (NBlk.val (NBlk.val (fun i => [e, f, g, h, a, b, c, ZZ, ZZZ, Y, X, R].getD i 0) (.lin mO3 is)) .mul) =
    fun i => [ZZZ * h, b * h, R * (3 * g + h - c), Y * h, a, b, ZZ, ZZZ, Y, X, e, f, c - 2 * g - h].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, mO3, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, mO3]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ms4f (is : List Instr) (u v w t a b ZZ ZZZ Y X e f g : Fin m) : (NBlk.val (fun i => [u, v, w, t, a, b, ZZ, ZZZ, Y, X, e, f, g].getD i 0) (.lin (mO4 false) is)) =
    fun i => [f, u, w - t, g, v - w + t, e - g].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, mO4, evF, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, mO4]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ms4t (is : List Instr) (u v w t a b ZZ ZZZ Y X e f g : Fin m) : (NBlk.val (fun i => [u, v, w, t, a, b, ZZ, ZZZ, Y, X, e, f, g].getD i 0) (.lin (mO4 true) is)) =
    fun i => [ZZ, ZZZ, Y, X, b - Y, a - X].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, mO4, evF, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, mO4]) <;> grind -lia

open VG.Proof.Weierstrass in
/-- An addition of the point for which `R` and `P` are, or none, and `R` and `P` for the next entry `(x, y)`. -/
theorem madd_val (is : List Instr) (A : OddComb.J3 m) (R P x y : Fin m) (k : Bool) :
    NBlk.val (nseqX (nseqX (fun i => [A.Z * A.Z, A.Z * A.Z * A.Z, A.Y, A.X, R, P, x, y].getD i 0) mBA) mBB) (.lin (mO4 k) is) =
      fun i => [(if k then A else A.next R P).Z * (if k then A else A.next R P).Z,
        (if k then A else A.next R P).Z * (if k then A else A.next R P).Z * (if k then A else A.next R P).Z,
        (if k then A else A.next R P).Y, (if k then A else A.next R P).X,
        (if k then A else A.next R P).Z * (if k then A else A.next R P).Z * (if k then A else A.next R P).Z * y - (if k then A else A.next R P).Y,
        (if k then A else A.next R P).Z * (if k then A else A.next R P).Z * x - (if k then A else A.next R P).X].getD i 0 := by
  rw [msA]
  simp only [mBB, nseqX]
  rw [msB1, msB2]
  obtain ⟨X, Y, Z⟩ := A
  cases k
  · rw [ms4f]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, OddComb.J3.next,
      Bool.false_eq_true, ↓reduceIte] <;> grind -lia
  · rw [ms4t]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, ↓reduceIte] <;> grind -lia

end
/-! ## The doubling run twice, and the entry's `R` and `P` -/

theorem nar_dbl1 : Wide.nar geo4 dbl1 = some (nY dbl1) := by kernel_rfl
theorem nar_dbl2 : Wide.nar geo4 dbl2 = some (nY dbl2) := by kernel_rfl
theorem nar_dbl3 : Wide.nar geo4 dbl3 = some (nY dbl3) := by kernel_rfl
theorem nar_dbl4 : Wide.nar geo4 dbl4 = some (nY dbl4) := by kernel_rfl
theorem nar_prep1 : Wide.nar geo4 prep1 = some (nY prep1) := by kernel_rfl
theorem nar_prep2 : Wide.nar geo4 prep2 = some (nY prep2) := by kernel_rfl

/-- At a doubling's start and end: `[ZZ, ZZZ, Y, X]` in slot `SA`, and the entry `(x, y)` in slot `SE`. -/
def dK0 : List Ent := [⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 4⟩, ⟨160, 0, 1⟩, ⟨160, 1, 1⟩]

def dO1 : List Out := [⟨0, 0, [⟨2, 2, false⟩]⟩, ⟨0, 1, [⟨0, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨2, 2, false⟩]⟩, ⟨0, 3, [⟨2, 2, false⟩]⟩,
  ⟨8, 0, [⟨2, 2, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨3, 1, false⟩]⟩, ⟨8, 2, [⟨2, 2, false⟩]⟩, ⟨8, 3, [⟨2, 2, false⟩]⟩,
  ⟨168, 0, [⟨0, 1, false⟩]⟩, ⟨168, 1, [⟨1, 1, false⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩]⟩,
  ⟨160, 0, [⟨4, 1, false⟩]⟩, ⟨160, 1, [⟨5, 1, false⟩]⟩]
def dO2 : List Out := [⟨0, 0, [⟨6, 2, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨1, 3, false⟩]⟩,
  ⟨8, 0, [⟨0, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, [⟨1, 3, false⟩]⟩,
  ⟨184, 3, [⟨1, 3, false⟩]⟩, ⟨184, 2, [⟨1, 3, false⟩]⟩, ⟨168, 1, [⟨5, 1, false⟩]⟩, ⟨168, 2, [⟨6, 1, false⟩]⟩, ⟨160, 0, [⟨8, 1, false⟩]⟩,
  ⟨160, 1, [⟨9, 1, false⟩]⟩]
def dO3 : List Out := [⟨0, 0, [⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨4, 1, false⟩]⟩,
  ⟨8, 0, [⟨0, 1, false⟩]⟩, ⟨8, 1, [⟨7, 1, false⟩]⟩, ⟨8, 2, [⟨1, 3, false⟩, ⟨3, 1, true⟩]⟩, ⟨8, 3, [⟨1, 3, false⟩, ⟨3, 1, true⟩]⟩,
  ⟨168, 0, [⟨2, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩, ⟨1, 2, true⟩]⟩, ⟨160, 0, [⟨8, 1, false⟩]⟩, ⟨160, 1, [⟨9, 1, false⟩]⟩]
def dO4 : List Out := [⟨168, 0, [⟨4, 1, false⟩]⟩, ⟨168, 1, [⟨0, 1, false⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩, ⟨1, 1, true⟩]⟩, ⟨168, 3, [⟨5, 1, false⟩]⟩,
  ⟨160, 0, [⟨6, 1, false⟩]⟩, ⟨160, 1, [⟨7, 1, false⟩]⟩]

/-- A doubling's blocks. -/
def dB : List NBlk := [.lin dO1 (nY dbl1), .mul, .lin dO2 (nY dbl2), .mul, .lin dO3 (nY dbl3), .mul, .lin dO4 (nY dbl4)]

theorem drun (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] dK0 dB dK0) = true := by kernel_rfl

/-- The doubling of the sum, which keeps nothing in slot `SE`: the same blocks without its elements. -/
def dK0s : List Ent := [⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 4⟩]
def dO1s : List Out := dO1.take 12
def dO2s : List Out := dO2.take 12
def dO3s : List Out := dO3.take 10
def dO4s : List Out := dO4.take 4
def dBs : List NBlk := [.lin dO1s (nY dbl1), .mul, .lin dO2s (nY dbl2), .mul, .lin dO3s (nY dbl3), .mul, .lin dO4s (nY dbl4)]

theorem druns (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] dK0s dBs dK0s) = true := by kernel_rfl

def pO1 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, [⟨1, 1, false⟩]⟩,
  ⟨8, 0, [⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨5, 1, false⟩]⟩, ⟨8, 2, [⟨4, 1, false⟩]⟩, ⟨8, 3, [⟨5, 1, false⟩]⟩,
  ⟨168, 0, [⟨0, 1, false⟩]⟩, ⟨168, 1, [⟨1, 1, false⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩]⟩]
def pO2 : List Out := [⟨168, 0, [⟨4, 1, false⟩]⟩, ⟨168, 1, [⟨5, 1, false⟩]⟩, ⟨168, 2, [⟨6, 1, false⟩]⟩, ⟨168, 3, [⟨7, 1, false⟩]⟩,
  ⟨176, 2, [⟨1, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨176, 3, [⟨0, 1, false⟩, ⟨7, 1, true⟩]⟩]

/-- The entry's blocks. -/
def pB : List NBlk := [.lin pO1 (nY prep1), .mul, .lin pO2 (nY prep2)]

theorem prun2 (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] (dK0 ++ sn2) (keepB 192 6 pB) (mKF ++ sn2)) = true := by kernel_rfl
theorem pwf : WfB 6 pB = true ∧ lenB 6 pB = 6 := by decide

section
variable {m : Nat} [NeZero m]

set_option linter.unusedSimpArgs false in
theorem ds1 (is : List Instr) (ZZ ZZZ Y X ex ey : Fin m) : (NBlk.val (NBlk.val (fun i => [ZZ, ZZZ, Y, X, ex, ey].getD i 0) (.lin dO1 is)) .mul) =
    fun i => [2 * Y * (2 * Y), (X - ZZ) * (X + ZZ), 2 * Y * (2 * Y), 2 * Y * (2 * Y), ZZ, ZZZ, Y, X, ex, ey].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, dO1, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, dO1]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ds2 (is : List Instr) (V Q a b ZZ ZZZ Y X ex ey : Fin m) : (NBlk.val (NBlk.val (fun i => [V, Q, a, b, ZZ, ZZZ, Y, X, ex, ey].getD i 0) (.lin dO2 is)) .mul) =
    fun i => [2 * Y * V, X * V, ZZ * V, 3 * Q * (3 * Q), 3 * Q, 3 * Q, ZZZ, Y, ex, ey].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, dO2, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, dO2]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ds3 (is : List Instr) (W S Z1 MM M M' ZZZ Y ex ey : Fin m) : (NBlk.val (NBlk.val (fun i => [W, S, Z1, MM, M, M', ZZZ, Y, ex, ey].getD i 0) (.lin dO3 is)) .mul) =
    fun i => [ZZZ * W, W * Y, M' * (3 * S - MM), M * (3 * S - MM), Z1, MM - 2 * S, ex, ey].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, dO3, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, dO3]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ds4 (is : List Instr) (a b c d Z1 X1 ex ey : Fin m) : (NBlk.val (fun i => [a, b, c, d, Z1, X1, ex, ey].getD i 0) (.lin dO4 is)) =
    fun i => [Z1, a, c - b, X1, ex, ey].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, dO4, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, dO4]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ps1 (is : List Instr) (ZZ ZZZ Y X ex ey : Fin m) : (NBlk.val (NBlk.val (fun i => [ZZ, ZZZ, Y, X, ex, ey].getD i 0) (.lin pO1 is)) .mul) =
    fun i => [ZZ * ex, ZZZ * ey, ZZ * ex, ZZZ * ey, ZZ, ZZZ, Y, X].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, pO1, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, pO1]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ps2 (is : List Instr) (a b c d ZZ ZZZ Y X : Fin m) : (NBlk.val (fun i => [a, b, c, d, ZZ, ZZZ, Y, X].getD i 0) (.lin pO2 is)) =
    fun i => [ZZ, ZZZ, Y, X, b - Y, a - X].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, pO2, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, pO2]) <;> grind -lia

open VG.Proof.Weierstrass in
/-- A doubling: `A` to `2 A`, the entry kept. -/
theorem dbl_val (A : OddComb.J3 m) (ex ey : Fin m) :
    nseqX (fun i => [A.Z * A.Z, A.Z * A.Z * A.Z, A.Y, A.X, ex, ey].getD i 0) dB =
      fun i => [A.dbl.Z * A.dbl.Z, A.dbl.Z * A.dbl.Z * A.dbl.Z, A.dbl.Y, A.dbl.X, ex, ey].getD i 0 := by
  simp only [dB, nseqX]
  rw [ds1, ds2, ds3, ds4]
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨e1, e2, e3, e4⟩ := dbl_eq X Y Z
  generalize hD : OddComb.J3.dbl ⟨X, Y, Z⟩ = D at *
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  · rw [e3]
  · rw [e4]; grind -lia
  · rw [e2]
  · rw [e1]

set_option linter.unusedSimpArgs false in
theorem ds1s (is : List Instr) (ZZ ZZZ Y X : Fin m) : (NBlk.val (NBlk.val (fun i => [ZZ, ZZZ, Y, X].getD i 0) (.lin dO1s is)) .mul) =
    fun i => [2 * Y * (2 * Y), (X - ZZ) * (X + ZZ), 2 * Y * (2 * Y), 2 * Y * (2 * Y), ZZ, ZZZ, Y, X].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, dO1s, dO1, List.take, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, dO1s, dO1]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ds2s (is : List Instr) (V Q a b ZZ ZZZ Y X : Fin m) : (NBlk.val (NBlk.val (fun i => [V, Q, a, b, ZZ, ZZZ, Y, X].getD i 0) (.lin dO2s is)) .mul) =
    fun i => [2 * Y * V, X * V, ZZ * V, 3 * Q * (3 * Q), 3 * Q, 3 * Q, ZZZ, Y].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, dO2s, dO2, List.take, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, dO2s, dO2]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ds3s (is : List Instr) (W S Z1 MM M M' ZZZ Y : Fin m) : (NBlk.val (NBlk.val (fun i => [W, S, Z1, MM, M, M', ZZZ, Y].getD i 0) (.lin dO3s is)) .mul) =
    fun i => [ZZZ * W, W * Y, M' * (3 * S - MM), M * (3 * S - MM), Z1, MM - 2 * S].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, dO3s, dO3, List.take, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, dO3s, dO3]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem ds4s (is : List Instr) (a b c d Z1 X1 : Fin m) : (NBlk.val (fun i => [a, b, c, d, Z1, X1].getD i 0) (.lin dO4s is)) =
    fun i => [Z1, a, c - b, X1].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, dO4s, dO4, List.take, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, dO4s, dO4]) <;> grind -lia

open VG.Proof.Weierstrass in
theorem dbl_vals (A : OddComb.J3 m) :
    nseqX (fun i => [A.Z * A.Z, A.Z * A.Z * A.Z, A.Y, A.X].getD i 0) dBs =
      fun i => [A.dbl.Z * A.dbl.Z, A.dbl.Z * A.dbl.Z * A.dbl.Z, A.dbl.Y, A.dbl.X].getD i 0 := by
  simp only [dBs, nseqX]
  rw [ds1s, ds2s, ds3s, ds4s]
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨e1, e2, e3, e4⟩ := dbl_eq X Y Z
  generalize hD : OddComb.J3.dbl ⟨X, Y, Z⟩ = D at *
  funext i
  rcases i with _ | _ | _ | _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  · rw [e3]
  · rw [e4]; grind -lia
  · rw [e2]
  · rw [e1]

/-- The entry's `R` and `P`. -/
theorem prep_val (ZZ ZZZ Y X ex ey : Fin m) :
    nseqX (fun i => [ZZ, ZZZ, Y, X, ex, ey].getD i 0) pB = fun i => [ZZ, ZZZ, Y, X, ZZZ * ey - Y, ZZ * ex - X].getD i 0 := by
  simp only [pB, nseqX]
  rw [ps1, ps2]

end

end VG.Proof.Fe48.X86_64.P384.Quad
