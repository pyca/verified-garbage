module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Plane
public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's plane

A doubling in the slope plane (`P521C6.dblCode`) is a program of checked blocks (`dbl_run`) whose values are
`P384Plane.PS.dbl` of the state's (`dblX`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64
open VG.Proof.Fe48.X86_64.P384Plane (psV)
open VG.Spec.P521 (p)

/-- What a doubling writes: the products' own part and the state's slot. -/
def zD : List (Nat × Nat) := [(4736, 800), (4032, 352)]

noncomputable def parD : Par := { parW with zs := zD }

theorem parD_sub : SubZ zD zK := by decide

theorem prodsD : ProdsW parD p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parD_sub

theorem parL_D : ParL parD := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

/-- The state's lanes `(s, η, t, H)` in the slot `ST`, and the plane's constants `(3 p, 0, 2 p, 0)` in the slot
`PS`. -/
def dbK : List EntS := [⟨158, 0, 16777217, 0⟩, ⟨158, 1, 16777217, 0⟩, ⟨158, 2, 16777217, 0⟩, ⟨158, 3, 16777217, 0⟩,
  ⟨271, 0, 50331648, -50331647⟩, ⟨271, 1, 0, 0⟩, ⟨271, 2, 33554432, -33554431⟩, ⟨271, 3, 0, 0⟩]

def dO1 : List Out := [⟨0, 0, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩,
  ⟨0, 1, [⟨0, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨6, 1, false⟩]⟩,
  ⟨0, 3, [⟨2, 1, false⟩, ⟨7, 1, false⟩]⟩,
  ⟨158, 0, [⟨0, 1, false⟩]⟩, ⟨158, 1, [⟨1, 1, false⟩]⟩, ⟨158, 2, [⟨2, 1, false⟩]⟩, ⟨158, 3, [⟨3, 1, false⟩]⟩,
  ⟨271, 0, [⟨4, 1, false⟩]⟩, ⟨271, 1, [⟨5, 1, false⟩]⟩, ⟨271, 2, [⟨6, 1, false⟩]⟩, ⟨271, 3, [⟨7, 1, false⟩]⟩]

def dO2 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨11, 0, [⟨0, 1, false⟩]⟩, ⟨11, 1, [⟨0, 1, false⟩]⟩, ⟨11, 2, [⟨2, 1, false⟩]⟩, ⟨11, 3, [⟨3, 1, false⟩]⟩,
  ⟨158, 0, [⟨4, 1, false⟩]⟩, ⟨158, 1, [⟨5, 1, false⟩]⟩, ⟨158, 2, [⟨6, 1, false⟩]⟩, ⟨158, 3, [⟨7, 1, false⟩]⟩,
  ⟨271, 0, [⟨8, 1, false⟩]⟩, ⟨271, 1, [⟨9, 1, false⟩]⟩, ⟨271, 2, [⟨10, 1, false⟩]⟩, ⟨271, 3, [⟨11, 1, false⟩]⟩]

def dO3 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩,
  ⟨0, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨11, 0, [⟨1, 1, false⟩]⟩, ⟨11, 1, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩,
  ⟨11, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨11, 3, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩,
  ⟨158, 0, [⟨4, 1, false⟩]⟩, ⟨158, 1, [⟨5, 1, false⟩]⟩, ⟨158, 2, [⟨6, 1, false⟩]⟩, ⟨158, 3, [⟨7, 1, false⟩]⟩,
  ⟨271, 0, [⟨8, 1, false⟩]⟩, ⟨271, 1, [⟨9, 1, false⟩]⟩, ⟨271, 2, [⟨10, 1, false⟩]⟩, ⟨271, 3, [⟨11, 1, false⟩]⟩]

def dO4 : List Out := [⟨158, 0, [⟨0, 1, false⟩]⟩, ⟨158, 1, [⟨1, 1, false⟩]⟩, ⟨158, 2, [⟨2, 1, false⟩]⟩,
  ⟨158, 3, [⟨3, 1, false⟩]⟩,
  ⟨271, 0, [⟨8, 1, false⟩]⟩, ⟨271, 1, [⟨9, 1, false⟩]⟩, ⟨271, 2, [⟨10, 1, false⟩]⟩, ⟨271, 3, [⟨11, 1, false⟩]⟩]

def dblL : List BlkW :=
  [.lin dO1 5 16 r1, .prod .car 0 0 0, .lin dO2 16 16 perm1, .prod (.mul false false) 0 0 0, .lin dO3 16 16 r2,
   .prod (.mul true false) 0 0 0, .lin dO4 16 16 stSt]

theorem dbl_run : RunW parD Ya Yb Yc Yo (2 ^ 39 - 1) zK dbK dblL dbK := by decide +kernel

theorem dblCode_eq : dblP.inlineAll = seqCW (.block carA) mlW dblL := by kernel_rfl


open VG.Proof.Fe48.X86_64.P384Plane (PS PS.dbl) in
/-- A doubling's values. -/
theorem dblX {m : Nat} [NeZero m] (S : PS m) : ∀ i < 8, seqX (psV S) (dblL.flatMap BlkW.blks) i = psV S.dbl i := by
  intro i hi
  obtain ⟨s, eta, t, H⟩ := S
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dblL, List.flatMap_cons, List.flatMap_nil, BlkW.blks, PK.blks, List.append_nil, List.cons_append,
      List.nil_append, seqX, Blk.val, outX, dO1, dO2, dO3, dO4, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV,
      PS.dbl, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1,
      Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

open VG.Proof.Fe48.X86_64.P384Plane (PS PS.dbl) in
/-- One doubling. -/
theorem dbl_ok {S : PS p} {s₀ : State} (hc : Ctx parD s₀) (hk : KOk kFix s₀) (hH : HoldsW UW 0 11 s₀ dbK (psV S)) :
    WP isa dblP.inlineAll s₀ fun s => VsL parD s₀ s ∧ Ctx parD s ∧ KOk kFix s ∧ HoldsW UW 0 11 s dbK (psV S.dbl) := by
  rw [dblCode_eq]
  exact run_okW parL_D hX39 (by decide) prodsD dbl_run hc hk hH fun i hi => dblX S i hi

end VG.Proof.Fe48.X86_64.P521C6
