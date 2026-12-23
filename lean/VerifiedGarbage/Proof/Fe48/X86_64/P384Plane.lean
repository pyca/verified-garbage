module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384N

/-!
# P-384 on x86-64 with AVX512_IFMA: doublings in the slope plane are programs of checked blocks

`lin1` and `lin2` (`Impl/Fe48/X86_64/P384Plane.lean`) with `mulNI` between and after them are a program of
`FldS.lean`'s blocks that leaves the point's four elements where it found them, in `[0, U]`, with the bias's
slot unchanged (`dbl_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Plane

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N

/-- The bias's place and the point's copy. -/
def pB : Nat := 32
def pS : Nat := 40

/-- The parts of the working space the doubling writes: the point's copy and the products' slot. -/
def zP : List (Nat × Nat) := [(256, 256), (3264, 32)]

def parP : Par := { parC with zs := zP }

theorem parP_sub : SubZ parP.zs zN := by decide

theorem prodsP : ProdsS parP Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parP_sub

/-- The bias in all four lanes of its slot. -/
def bK : List EntS := (List.range 4).map fun k => ⟨pB, k, 8, -7⟩

/-- The point `[s, η, t, H]` in `ymm0`–`ymm7`, and the bias. -/
def ptK : List EntS := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩] ++ bK

/-- A block's outputs (`Lanes.OutV`), each lane's terms over the elements of whole input vectors, four a vector. -/
def toOuts (os : List VG.Impl.Fe48.X86_64.Lanes.OutV) : List Out :=
  os.flatMap fun o => (List.range 4).map fun k => ⟨o.b, k, (o.ls.getD k []).map fun t => ⟨4 * t.v + t.k, t.c, t.neg⟩⟩

/-- `toOuts` of the doubling's two linear blocks. -/
def out1 : List Out := [⟨0, 0, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩]⟩, ⟨8, 0, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨8, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨8, 3, [⟨2, 1, false⟩]⟩, ⟨40, 0, [⟨0, 1, false⟩]⟩, ⟨40, 1, [⟨1, 1, false⟩]⟩, ⟨40, 2, [⟨2, 1, false⟩]⟩, ⟨40, 3, [⟨3, 1, false⟩]⟩, ⟨32, 0, [⟨4, 1, false⟩]⟩, ⟨32, 1, [⟨5, 1, false⟩]⟩, ⟨32, 2, [⟨6, 1, false⟩]⟩, ⟨32, 3, [⟨7, 1, false⟩]⟩]
def out2 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨8, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨8, 3, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨11, 1, false⟩]⟩, ⟨32, 0, [⟨8, 1, false⟩]⟩, ⟨32, 1, [⟨9, 1, false⟩]⟩, ⟨32, 2, [⟨10, 1, false⟩]⟩, ⟨32, 3, [⟨11, 1, false⟩]⟩]

theorem out1_eq : toOuts (outs1 pS pB) = out1 := rfl
theorem out2_eq : toOuts (outs2 pB) = out2 := rfl

def dblB : List Blk := [.lin out1 (lin1 pS pB), .mul, .lin out2 (lin2 pS pB), .mul]

theorem dbl_run : RunS parP 8 8 7 14 0 16 zN ptK dblB ptK := by decide +kernel

/-- A point in the slope plane: `(s, η, t, H)`. -/
structure PS (m : Nat) where
  s : Fin m
  eta : Fin m
  t : Fin m
  H : Fin m

/-- Its doubling (crypto-notes' `dbl`). -/
def PS.dbl {m : Nat} [NeZero m] (S : PS m) : PS m :=
  let w := S.H - S.s
  let e := w - S.t
  let F := S.s * e - w * w
  ⟨e * e * (S.s * e), S.eta * F, F * F, S.t * S.t * F⟩

/-- The program's values: the point's, then the bias's (zero). -/
def psV {m : Nat} [NeZero m] (S : PS m) (i : Nat) : Fin m :=
  match i with
  | 0 => S.s
  | 1 => S.eta
  | 2 => S.t
  | 3 => S.H
  | _ => 0

/-- A doubling's values. -/
theorem dblX {m : Nat} [NeZero m] (S : PS m) : ∀ i < 8, seqX (psV S) dblB i = psV S.dbl i := by
  intro i hi
  obtain ⟨s, eta, t, H⟩ := S
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dblB, seqX, Blk.val, outX, out1, out2,
      evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV, PS.dbl, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false,
      Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

end VG.Proof.Fe48.X86_64.P384Plane
