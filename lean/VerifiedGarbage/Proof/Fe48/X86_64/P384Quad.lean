module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Mul8n
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
import VerifiedGarbage.Proof.Framework.KernelRfl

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
  | .e5Load d m => .evLoad d (hsl m)
  | .e5Store m r => .evStore (hsl m) r
  | i => i

/-- What each half of the quadrupling's blocks runs. -/
def nY (l : List Instr) : List Instr := l.map narG

theorem nar_quad1 : Wide.nar geo4 quad1 = some (nY quad1) := by kernel_rfl
theorem nar_stST : Wide.nar geo4 stST = some (nY stST) := by kernel_rfl
theorem nar_quad2 : Wide.nar geo4 quad2 = some (nY quad2) := by kernel_rfl
theorem nar_quad3 : Wide.nar geo4 quad3 = some (nY quad3) := by kernel_rfl
theorem nar_quad4 : Wide.nar geo4 quad4 = some (nY quad4) := by kernel_rfl
theorem nar_quad5 : Wide.nar geo4 quad5 = some (nY quad5) := by kernel_rfl
theorem nar_quad6 : Wide.nar geo4 quad6 = some (nY quad6) := by kernel_rfl
theorem nar_quad7 : Wide.nar geo4 quad7 = some (nY quad7) := by kernel_rfl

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

end VG.Proof.Fe48.X86_64.P384.Quad
