module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Mul8n
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Weierstrass.HambTwo

/-!
# P-384 on x86-64 with AVX512_IFMA: the quadrupling's blocks

The quadrupling of `Impl/Fe48/X86_64/P384HComb4.lean` on `ymm` registers, as each
half of the `zmm` registers runs it (`Wide.lean`, with the slots of `geo4`): the
elements its blocks leave (`qO1`–`qO7`), which the kernel checks (`Runu`).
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
theorem nar_quad1 : Wide.nar geo4 quad1 = some (nY quad1) := by kernel_rfl
theorem nar_stST : Wide.nar geo4 stST = some (nY stST) := by kernel_rfl
theorem nar_quad2 : Wide.nar geo4 quad2 = some (nY quad2) := by kernel_rfl
theorem nar_quad3 : Wide.nar geo4 quad3 = some (nY quad3) := by kernel_rfl
theorem nar_quad4 : Wide.nar geo4 quad4 = some (nY quad4) := by kernel_rfl
theorem nar_quad5 : Wide.nar geo4 quad5 = some (nY quad5) := by kernel_rfl
theorem nar_quad6 : Wide.nar geo4 quad6 = some (nY quad6) := by kernel_rfl
theorem nar_quad7 : Wide.nar geo4 quad7 = some (nY quad7) := by kernel_rfl

/-- A mask's words. -/
def sgN (b : Bool) : Nat := if b then 2 ^ 64 - 1 else 0

/-- The blocks' parameters: the constants at `r10` while the masks are `a` and `b`, and the slots. -/
def parQ (a b : Nat) : Par := ⟨.r10, cstM a b, fun _ => 0, 5632, [(4096, 1536)], 0⟩

/-- The elements at the quadrupling's start: the entry, and the accumulator. -/
def qK0 : List Ent := [⟨160, 0, 1⟩, ⟨160, 1, 1⟩, ⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 4⟩]

def qO1 : List Out := [⟨0, 0, [⟨4, 2, false⟩]⟩, ⟨0, 1, [⟨2, 1, true⟩, ⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨4, 2, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, [⟨1, 1, false⟩]⟩, ⟨168, 0, [⟨2, 1, false⟩]⟩, ⟨168, 1, [⟨3, 1, false⟩]⟩, ⟨168, 2, [⟨4, 1, false⟩]⟩, ⟨168, 3, [⟨5, 1, false⟩]⟩]

def sO : List Out := [⟨168, 0, [⟨4, 1, false⟩]⟩, ⟨168, 1, [⟨5, 1, false⟩]⟩, ⟨168, 2, [⟨6, 1, false⟩]⟩, ⟨168, 3, [⟨7, 1, false⟩]⟩, ⟨184, 0, [⟨0, 1, false⟩]⟩, ⟨184, 1, [⟨1, 1, false⟩]⟩, ⟨184, 2, [⟨2, 1, false⟩]⟩, ⟨184, 3, [⟨3, 1, false⟩]⟩]

def qO2 : List Out := [⟨0, 0, [⟨2, 2, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, [⟨5, 3, false⟩]⟩, ⟨8, 0, [⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨4, 1, false⟩]⟩, ⟨8, 2, [⟨4, 1, false⟩]⟩, ⟨8, 3, [⟨5, 3, false⟩]⟩, ⟨168, 1, [⟨1, 1, false⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩]⟩, ⟨184, 0, [⟨4, 1, false⟩]⟩, ⟨184, 1, [⟨5, 1, false⟩]⟩, ⟨184, 2, [⟨6, 1, false⟩]⟩, ⟨184, 3, [⟨7, 1, false⟩]⟩]

def qO3 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩]⟩, ⟨0, 2, [⟨7, 3, false⟩]⟩, ⟨0, 3, [⟨1, 2, true⟩, ⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨5, 1, false⟩]⟩, ⟨8, 2, [⟨1, 3, false⟩, ⟨3, 1, true⟩]⟩, ⟨8, 3, [⟨1, 2, true⟩, ⟨2, 1, false⟩, ⟨3, 1, false⟩]⟩, ⟨160, 1, [⟨1, 2, true⟩, ⟨3, 1, false⟩]⟩, ⟨176, 0, [⟨0, 1, false⟩]⟩, ⟨176, 2, [⟨2, 1, false⟩]⟩, ⟨184, 0, [⟨6, 1, false⟩]⟩, ⟨184, 2, [⟨8, 1, false⟩]⟩, ⟨184, 3, [⟨9, 1, false⟩]⟩]

def qO4 : List Out := [⟨0, 0, [⟨1, 2, true⟩, ⟨2, 2, false⟩]⟩, ⟨0, 1, [⟨3, 3, false⟩]⟩, ⟨0, 2, [⟨7, 1, false⟩]⟩, ⟨0, 3, [⟨5, 1, false⟩]⟩, ⟨8, 0, [⟨1, 2, true⟩, ⟨2, 2, false⟩]⟩, ⟨8, 1, [⟨3, 3, false⟩]⟩, ⟨8, 2, [⟨8, 1, false⟩]⟩, ⟨8, 3, [⟨9, 1, false⟩]⟩, ⟨160, 1, [⟨4, 1, false⟩]⟩, ⟨176, 2, [⟨6, 1, false⟩]⟩, ⟨184, 0, [⟨1, 2, true⟩, ⟨2, 2, false⟩]⟩, ⟨184, 1, [⟨3, 3, false⟩]⟩, ⟨184, 2, [⟨1, 1, true⟩, ⟨2, 1, false⟩]⟩, ⟨200, 0, [⟨0, 1, false⟩]⟩]

def qO5 : List Out := [⟨0, 0, [⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨4, 1, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩]⟩, ⟨8, 0, [⟨0, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, [⟨0, 1, false⟩]⟩, ⟨168, 1, [⟨1, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩]⟩, ⟨184, 1, [⟨7, 1, false⟩]⟩, ⟨184, 2, [⟨8, 1, false⟩]⟩, ⟨200, 0, [⟨9, 1, false⟩]⟩]

def qO6 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩]⟩, ⟨0, 2, [⟨6, 1, false⟩]⟩, ⟨0, 3, [⟨0, 1, false⟩]⟩, ⟨8, 0, [⟨8, 1, false⟩]⟩, ⟨8, 1, [⟨7, 1, false⟩]⟩, ⟨8, 2, [⟨1, 3, false⟩, ⟨4, 1, true⟩]⟩, ⟨8, 3, [⟨5, 1, false⟩]⟩, ⟨160, 3, [⟨1, 2, true⟩, ⟨4, 1, false⟩]⟩, ⟨176, 2, [⟨2, 1, false⟩]⟩, ⟨176, 3, [⟨3, 1, false⟩]⟩]

def qO7 : List Out := [⟨168, 0, [⟨5, 1, false⟩]⟩, ⟨168, 1, [⟨0, 1, false⟩]⟩, ⟨168, 2, [⟨1, 1, true⟩, ⟨2, 1, false⟩]⟩, ⟨168, 3, [⟨4, 1, false⟩]⟩, ⟨176, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨176, 3, [⟨4, 1, true⟩, ⟨6, 1, false⟩]⟩]

/-- The elements after the first products, all in slots. -/
def qKA : List Ent := [⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 4⟩, ⟨184, 0, 1⟩, ⟨184, 1, 1⟩, ⟨184, 2, 1⟩, ⟨184, 3, 1⟩]

/-- The elements at the quadrupling's end: the accumulator, and `R` and `P` for the entry. -/
def qKF : List Ent := [⟨168, 0, 1⟩, ⟨168, 1, 1⟩, ⟨168, 2, 2⟩, ⟨168, 3, 3⟩, ⟨176, 2, 3⟩, ⟨176, 3, 4⟩]

/-- The first products, and their copy into slot `ST`. -/
def qBA : List NBlk := [.lin qO1 (nY quad1), .mul, .lin sO (nY stST)]
/-- The rest. -/
def qBB : List NBlk := [.lin qO2 (nY quad2), .mul, .lin qO3 (nY quad3), .mul, .lin qO4 (nY quad4), .mul, .lin qO5 (nY quad5), .mul,
  .lin qO6 (nY quad6), .mul, .lin qO7 (nY quad7)]

theorem runA (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] qK0 qBA qKA) = true := by kernel_rfl
theorem runB (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] qKA qBB qKF) = true := by kernel_rfl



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

The next entry is written to `SN` between an addition's (or a quadrupling's) two
halves, so the second half keeps its elements (`keepB`). -/

/-- Slot `SN`'s elements. -/
def sn2 : List Ent := [⟨192, 0, 1⟩, ⟨192, 1, 1⟩]

theorem mrunBk2 (k : Bool) (b : Nat) : decide (Runu (parQ (sgN k) b) 8 8 U8 [] (mKA ++ sn2) (keepB 192 10 (mBBk k)) (mKF ++ sn2)) = true := by
  cases k <;> kernel_rfl
theorem mwf (k : Bool) : WfB 10 (mBBk k) = true ∧ lenB 10 (mBBk k) = 6 := by cases k <;> decide
theorem runB2 (a b : Nat) : decide (Runu (parQ a b) 8 8 U8 [] (qKA ++ sn2) (keepB 192 8 qBB) (qKF ++ sn2)) = true := by kernel_rfl
theorem qwf : WfB 8 qBB = true ∧ lenB 8 qBB = 6 := by decide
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

set_option linter.unusedSimpArgs false in
theorem qsA (x y ZZ ZZZ Y X : Fin m) : nseqX (fun i => [x, y, ZZ, ZZZ, Y, X].getD i 0) qBA =
    fun i => [ZZ, ZZZ, Y, X, (2 * Y) * (2 * Y), (X - ZZ) * (X + ZZ), ZZ * x, ZZZ * y].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [qBA, nseqX, NBlk.val, outX, ml4, qO1, sO, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    simp [List.getD_eq_getElem?_getD] <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem qs2 (is : List Instr) (ZZ ZZZ Y X V Q a b : Fin m) : (NBlk.val (NBlk.val (fun i => [ZZ, ZZZ, Y, X, V, Q, a, b].getD i 0) (.lin qO2 is)) .mul) =
    fun i => [2 * Y * V, X * V, ZZ * V, 3 * Q * (3 * Q), ZZZ, Y, V, Q, a, b].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, qO2, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, qO2]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem qs3 (is : List Instr) (W S Z1 MM ZZZ Y V Q a b : Fin m) : (NBlk.val (NBlk.val (fun i => [W, S, Z1, MM, ZZZ, Y, V, Q, a, b].getD i 0) (.lin qO3 is)) .mul) =
    fun i => [W * ZZZ, W * Y, 3 * Q * (3 * S - MM), (MM - 2 * S - Z1) * (MM - 2 * S + Z1), MM - 2 * S, W, Z1, V, a, b].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, qO3, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, qO3]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem qs4 (is : List Instr) (T1 WY MSX Q2 X1 W Z1 V a b : Fin m) : (NBlk.val (NBlk.val (fun i => [T1, WY, MSX, Q2, X1, W, Z1, V, a, b].getD i 0) (.lin qO4 is)) .mul) =
    fun i => [2 * (MSX - WY) * (2 * (MSX - WY)), 3 * Q2 * (3 * Q2), V * a, W * b, X1, Z1, 2 * (MSX - WY), 3 * Q2, MSX - WY, T1].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, qO4, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, qO4]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem qs5 (is : List Instr) (V2 MM2 c d X1 Z1 E M2 Y1 T1 : Fin m) : (NBlk.val (NBlk.val (fun i => [V2, MM2, c, d, X1, Z1, E, M2, Y1, T1].getD i 0) (.lin qO5 is)) .mul) =
    fun i => [E * V2, X1 * V2, Z1 * V2, c * V2, MM2, d, M2, Y1, T1].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, qO5, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, qO5]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem qs6 (is : List Instr) (W2 S2 Z2 e MM2 d M2 Y1 T1 : Fin m) : (NBlk.val (NBlk.val (fun i => [W2, S2, Z2, e, MM2, d, M2, Y1, T1].getD i 0) (.lin qO6 is)) .mul) =
    fun i => [W2 * T1, W2 * Y1, M2 * (3 * S2 - MM2), W2 * d, MM2 - 2 * S2, Z2, e].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, qO6, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, qO6]) <;> grind -lia

set_option linter.unusedSimpArgs false in
theorem qs7 (is : List Instr) (T2 F G H X2 Z2 e : Fin m) : (NBlk.val (fun i => [T2, F, G, H, X2, Z2, e].getD i 0) (.lin qO7 is)) =
    fun i => [Z2, T2, G - F, X2, F - G + H, e - X2].getD i 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [nseqX, NBlk.val, outX, ml4, qO7, evF, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Bool.cond_true,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, Nat.lt_irrefl, Bool.false_eq_true, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul] <;>
    (try simp +arith [List.getD_eq_getElem?_getD, evF, ml4, outX, nseqX, NBlk.val, qO7]) <;> grind -lia


theorem nseqX_append (x : Nat → Fin m) : ∀ l l' : List NBlk, nseqX x (l ++ l') = nseqX (nseqX x l) l'
  | [], _ => rfl
  | b :: l, l' => nseqX_append (b.val x) l l'

open VG.Proof.Weierstrass in
/-- A doubling, as the quadrupling's products have it. -/
theorem dbl_eq (X Y Z : Fin m) :
    (OddComb.J3.dbl ⟨X, Y, Z⟩).X = 3 * ((X - Z * Z) * (X + Z * Z)) * (3 * ((X - Z * Z) * (X + Z * Z))) - 2 * (X * (2 * Y * (2 * Y))) ∧
    (OddComb.J3.dbl ⟨X, Y, Z⟩).Y = 3 * ((X - Z * Z) * (X + Z * Z)) * (3 * (X * (2 * Y * (2 * Y))) - 3 * ((X - Z * Z) * (X + Z * Z)) * (3 * ((X - Z * Z) * (X + Z * Z))))
      - 2 * Y * (2 * Y * (2 * Y)) * Y ∧
    (OddComb.J3.dbl ⟨X, Y, Z⟩).Z * (OddComb.J3.dbl ⟨X, Y, Z⟩).Z = Z * Z * (2 * Y * (2 * Y)) ∧
    (OddComb.J3.dbl ⟨X, Y, Z⟩).Z * (OddComb.J3.dbl ⟨X, Y, Z⟩).Z * (OddComb.J3.dbl ⟨X, Y, Z⟩).Z = 2 * Y * (2 * Y * (2 * Y)) * (Z * Z * Z) := by
  simp only [OddComb.J3.dbl, VG.Proof.Weierstrass.dblJF]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia


open VG.Proof.Weierstrass in
/-- The quadrupling: `B = 4 A`, and `R` and `P` for the entry `(x, y)`. -/
theorem quad_val (A : OddComb.J3 m) (x y : Fin m) :
    nseqX (fun i => [x, y, A.Z * A.Z, A.Z * A.Z * A.Z, A.Y, A.X].getD i 0) (qBA ++ qBB) =
      fun i => [A.dbl.dbl.Z * A.dbl.dbl.Z, A.dbl.dbl.Z * A.dbl.dbl.Z * A.dbl.dbl.Z, A.dbl.dbl.Y, A.dbl.dbl.X,
        A.dbl.dbl.Z * A.dbl.dbl.Z * A.dbl.dbl.Z * y - A.dbl.dbl.Y, A.dbl.dbl.Z * A.dbl.dbl.Z * x - A.dbl.dbl.X].getD i 0 := by
  rw [nseqX_append, qsA]
  simp only [qBB, nseqX]
  rw [qs2, qs3, qs4, qs5, qs6, qs7]
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨e1, e2, e3, e4⟩ := dbl_eq X Y Z
  obtain ⟨f1, f2, f3, f4⟩ := dbl_eq (OddComb.J3.dbl ⟨X, Y, Z⟩).X (OddComb.J3.dbl ⟨X, Y, Z⟩).Y (OddComb.J3.dbl ⟨X, Y, Z⟩).Z
  have eta : (⟨(OddComb.J3.dbl ⟨X, Y, Z⟩).X, (OddComb.J3.dbl ⟨X, Y, Z⟩).Y, (OddComb.J3.dbl ⟨X, Y, Z⟩).Z⟩ : OddComb.J3 m) = OddComb.J3.dbl ⟨X, Y, Z⟩ := rfl
  rw [eta] at f1 f2 f3 f4
  generalize OddComb.J3.dbl (OddComb.J3.dbl ⟨X, Y, Z⟩) = B at *
  generalize hD : OddComb.J3.dbl ⟨X, Y, Z⟩ = D at *
  have e3' : 2 * Y * (2 * Y) * (Z * Z * x) = D.Z * D.Z * x := by rw [e3]; grind -lia
  have e4' : 2 * Y * (2 * Y * (2 * Y)) * (Z * Z * Z * y) = D.Z * D.Z * D.Z * y := by rw [e4]; grind -lia
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  all_goals
    simp only [← e1, ← e2, ← e3, ← e4, e3', e4']
    try simp only [f4]
    try simp only [f1, f2, f3]
    try grind -lia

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
end VG.Proof.Fe48.X86_64.P384.Quad
