module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.AArch64.Sums

/-! Working-space invariants for lazy forward transforms and centered products.
Canonical `Pl` and `Fam` remain unchanged for packed and public values. -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr)
open VG.Proof.MlDsa.AArch64.Optimized

abbrev LazyPl (s : State) (j : Nat) (f : Poly) : Prop := LazyPolyIs s.mem (pa s (pS j)) f

def PosFam (s : State) (b m : Nat) (f : Nat → Poly) : Prop :=
  ∀ j<m, LazyPl s (b+j) (f j)

abbrev SignedPl (s : State) (j : Nat) (f : Poly) (lo hi : Int) : Prop :=
  SignedPolyIs s.mem (pa s (pS j)) f lo hi

/-- Calls writing other slots preserve both lazy bounds and field values. -/
theorem keepLazyPoly {S : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State}
    (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} {p : Ptr} {f : Poly}
    (hP : PPostB S s s' ws) (hc : keepB rbs wbs ws p 1024=true)
    (h : LazyPolyIs s.mem (pa s p) f) : LazyPolyIs s'.mem (pa s' p) f := by
  apply LazyPolyIs.congr h
  intro i hi
  rw [hP.pa (L.keepBs hc)]
  exact VG.Proof.MlDsa.Arith.coeffAt_frame hP.frame (L.fdisj hc) hi

theorem keepSignedPoly {S : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State}
    (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} {p : Ptr} {f : Poly} {lo hi : Int}
    (hP : PPostB S s s' ws) (hc : keepB rbs wbs ws p 1024=true)
    (h : SignedPolyIs s.mem (pa s p) f lo hi) : SignedPolyIs s'.mem (pa s' p) f lo hi := by
  apply h.congr
  intro i hi
  rw [hP.pa (L.keepBs hc)]
  exact VG.Proof.MlDsa.Arith.coeffAt_frame hP.frame (L.fdisj hc) hi

theorem PosFam.keep {S : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State}
    (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} {b m : Nat} {f : Nat → Poly}
    (hP : PPostB S s s' ws) (hc : famChk rbs wbs ws b m=true)
    (h : PosFam s b m f) : PosFam s' b m f :=
  fun j hj => keepLazyPoly L hP (famChk_one hc hj) (h j hj)

theorem LazyPl.keep {S : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State}
    (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} {j : Nat} {f : Poly}
    (hP : PPostB S s s' ws) (hc : keepB rbs wbs ws (pS j) 1024=true)
    (h : LazyPl s j f) : LazyPl s' j f := keepLazyPoly L hP hc h

/-- The already computed transforms extend by one slot. -/
theorem PosFam.snoc {s : State} {b m : Nat} {f : Nat → Poly}
    (h : PosFam s b m f) (ht : LazyPl s (b+m) (f m)) : PosFam s b (m+1) f := by
  intro j hj
  rcases (by omega_using [hj] : j<m ∨ j=m) with hj | rfl
  · exact h j hj
  · exact ht

end VG.Proof.MlDsa.AArch64.Sign
