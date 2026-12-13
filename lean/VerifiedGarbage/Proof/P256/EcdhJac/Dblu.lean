module

public import VerifiedGarbage.Impl.P256.EcdhJac.Base
public import VerifiedGarbage.Proof.P256.EcdhJac.DbluCertificate
public import VerifiedGarbage.Proof.P256.EcdhJac.State
public import VerifiedGarbage.Proof.Weierstrass.JacCoZ
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
import VerifiedGarbage.Impl.AArch64Instrs
import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ
import VerifiedGarbage.Proof.P256.EcdhJac.ZadduCertificate
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacWindowInvariant
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.WinJacMath


/-! ## P256.EcdhJac.Frame -/

@[expose] public section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

theorem JPt.congr {base : Addr} {s t : State} {o o' : Nat → Nat} {Q : Point C}
    (h : JPt base s o Q) (he : ∀ i<5,wordsVal t.mem base (o' i) 4=wordsVal s.mem base (o i) 4) :
    JPt base t o' Q := by
  have e : ∀ i<5,tmv C 4 base t (o' i)=tmv C 4 base s (o i) := fun i hi => by
    unfold tmv; rw [he i hi]
  refine ⟨fun i hi => by rw [he i hi]; exact h.lt i hi,?_,?_,?_,?_⟩
  · rw [e 0 (by decide),e 1 (by decide),e 2 (by decide)]; exact h.jac
  · rw [e 2 (by decide)]; exact h.z
  · rw [e 3 (by decide),e 2 (by decide)]; exact h.z2
  · rw [e 4 (by decide),e 3 (by decide),e 2 (by decide)]; exact h.z3

theorem frame_build {base : Addr} {s t : State} (h : Frame base work s t) : Frame base buildWork s t :=
  h.mono (fun _ hr => hr) (fun w hw => ⟨w,List.mem_append_left _ hw,by omega_using [],by omega_using []⟩)

theorem Fixed.keep {base : Addr} {P : Point C} {k : Nat} {s t : State}
    (h : Fixed base P k s) (hk : Frame base buildWork s t) : Fixed base P k t := by
  have hw : ∀ x∈ro,wordsVal t.mem base x 4=wordsVal s.mem base x 4 := by
    intro x hx
    exact hk.unch.wordsVal (by
      have hh : ∀ x∈ro,∀ w∈buildWork,x+32≤w.1 ∨ w.1+w.2≤x := by decide +kernel
      exact hh x hx) (by
      have hh : ∀ x∈ro,x+32≤2^64 := by decide +kernel
      exact hh x hx)
  have hf : ∀ x∈ro,tmv C 4 base t x=tmv C 4 base s x := fun x hx => by unfold tmv; rw [hw x hx]
  refine ⟨⟨hk.scr regs_x0 h.field.scr,h.field.mod.unch hk.unch (by decide +kernel) h.field.scr.nowrap,
    h.field.sl,fun x hx => by change wordsVal t.mem base x 4<C.p; rw [hw x hx]; exact h.field.lt x hx,fun _ _ => rfl⟩,?_,?_,?_,?_⟩
  · rw [hw _ (by decide)]; exact h.zero
  · rw [hf _ (by decide),hf _ (by decide),hf _ (by decide)]; exact h.peer
  · rw [hf _ (by decide)]; exact h.one
  · intro i hi
    rw [hk.unch.byte (by
      intro w hw
      have hh : ∀ w∈buildWork,K.bits+260≤w.1 ∨ w.1+w.2≤K.bits := by decide +kernel
      have := hh w hw; omega_using [hi, this]) (by change 1824+i+1≤2^64; omega_using [hi])]
    exact h.bits i hi

theorem TblOk.keep {base : Addr} {P : Point C} {s t : State}
    (h : TblOk base P 16 s) (hk : Frame base work s t) : TblOk base P 16 t := by
  intro a ha ha16
  apply (h a ha ha16).congr
  intro i hi
  exact hk.unch.wordsVal (by
    have hh : ∀ a∈List.range 17,1≤a→∀ i<5,∀ w∈work,entrySlot a i+32≤w.1 ∨ w.1+w.2≤entrySlot a i := by decide +kernel
    exact hh a (List.mem_range.mpr (by omega_using [ha16])) ha i hi) (by unfold entrySlot; omega_using [ha16, hi])

theorem RState.next {base : Addr} {P Q Q' : Point C} {k : Nat} {s t : State}
    (h : RState base P Q k s) (hk : Frame base work s t)
    {E : Nat → Fe C} (hi : Inv M base 8192 C.p Sl live E t)
    (hp : InvJ C (E K.R.x) (E K.R.y) (E K.R.z) Q') : RState base P Q' k t := by
  refine ⟨h.fixed.keep (frame_build hk),h.table.keep hk,hi.to_tmv,?_⟩
  have hv : ∀ x∈live,tmv C 4 base t x=E x := hi.val
  rw [hv _ (by decide),hv _ (by decide),hv _ (by decide)]
  exact hp

end VG.Proof.P256.EcdhJac

end

/-! ### `P256.EcdhJac.TableMath`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.P256.EcdhJac
open VG VG.Impl.Weierstrass VG.Proof.Weierstrass
open VG.Impl.P256.EcdhJac

def tblW : List Nat :=
  [K.D.x,K.D.y,K.S.t0,K.S.t1,K.S.t2,K.S.t3,K.S.t4,K.S.t5,K.E.x,K.E.y,K.E.z,z2,zz]
def tblσ (i : Nat) : Nat := (tblW++[K.P.x,K.P.y,K.P.z]).getD i K.P.x

/-- DBLU on numbered slots (`tblσ`). -/
def dbluN : List FOp :=
  [.mul 2 13 13, .mul 3 14 14, .mul 4 3 3, .mul 5 13 3, .add 5 5 5, .add 5 5 5, .sub 6 2 15,
   .add 7 6 6, .add 6 7 6, .mul 8 6 6, .sub 8 8 5, .sub 8 8 5, .sub 7 5 8, .mul 9 6 7,
   .add 4 4 4, .add 4 4 4, .add 4 4 4, .sub 9 9 4, .add 10 14 14, .mul 11 10 10, .mul 12 11 10]

/-- ZADDU on numbered slots (`tblσ`). -/
def zadduN : List FOp :=
  [.sub 2 0 8, .mul 3 2 2, .mul 10 10 2, .mul 0 0 3, .mul 5 8 3, .sub 6 1 9, .mul 7 6 6,
   .sub 4 0 5, .mul 1 1 4, .sub 8 7 0, .sub 8 8 5, .sub 9 0 8, .mul 9 6 9, .sub 9 9 1,
   .mul 11 11 3, .mul 12 11 10]

theorem dblu_eq : dbluOps=dbluN.map (FOp.rename tblσ) := rfl
theorem zaddu_eq : zadduOps=zadduN.map (FOp.rename tblσ) := rfl

/-- DBLU from `P = (x, y, 1)`: `T = 2 P` with its powers, and `(t3, t2)` is
`P` scaled by `T`'s `Z`. -/
theorem dbluN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) (h15 : e 15 = 1) :
    (runOps dbluN e 8, runOps dbluN e 9, runOps dbluN e 10) = dblJF (e 13) (e 14) 1 ∧
      runOps dbluN e 11 = runOps dbluN e 10 * runOps dbluN e 10 ∧
      runOps dbluN e 12 = runOps dbluN e 11 * runOps dbluN e 10 ∧
      runOps dbluN e 5 * (1 * 1) = e 13 * (runOps dbluN e 10 * runOps dbluN e 10) ∧
      runOps dbluN e 4 * (1 * 1 * 1) =
        e 14 * (runOps dbluN e 10 * runOps dbluN e 10 * runOps dbluN e 10) := by
  simp only [dbluN, runOps, List.foldl_cons, List.foldl_nil, FOp.run, Fun.update_apply]
  simp only [Nat.reduceEqDiff, ite_true, ite_false, h15, dblJF, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, trivial, trivial, ?_, ?_⟩ <;> grind

/-- ZADDU of `D = (X1, Y1)` and `T = (X2, Y2)` sharing `Z`, with `T`'s powers. -/
theorem zadduN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    ((runOps zadduN e 8, runOps zadduN e 9, runOps zadduN e 10), (runOps zadduN e 0, runOps zadduN e 1)) =
        zadduF (e 0) (e 1) (e 8) (e 9) (e 10) ∧
      (e 11 = e 10 * e 10 → runOps zadduN e 11 = runOps zadduN e 10 * runOps zadduN e 10) ∧
      runOps zadduN e 12 = runOps zadduN e 11 * runOps zadduN e 10 := by
  simp only [zadduN, runOps, List.foldl_cons, List.foldl_nil, FOp.run, Fun.update_apply]
  simp only [Nat.reduceEqDiff, ite_true, ite_false, zadduF]
  refine ⟨?_, fun h => ?_, ?_⟩ <;> first | trivial | grind

end VG.Proof.P256.EcdhJac

end

end

@[expose] public section

/-! ## `Dblu` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

 theorem tbl_val {N : List FOp} {base : Addr} {V : List Nat} {E : Nat → Fe C} {s : State}
    (hi : Inv M base 8192 C.p Sl (validAfter (N.map (FOp.rename tblσ)) V)
      (runOps (N.map (FOp.rename tblσ)) E) s)
    (he : ∀i,runOps (N.map (FOp.rename tblσ)) E (tblσ i)=runOps N (fun j => E (tblσ j)) i)
    {i : Nat} (ho : i∈N.map FOp.out) :
    tmv C 4 base s (tblσ i)=runOps N (fun j => E (tblσ j)) i ∧ wordsVal s.mem base (tblσ i) 4<C.p := by
  have hv : tblσ i∈validAfter (N.map (FOp.rename tblσ)) V := by
    rw [mem_validAfter]
    right
    obtain ⟨op,hop,rfl⟩ := List.mem_map.mp ho
    exact List.mem_map.mpr ⟨FOp.rename tblσ op,List.mem_map_of_mem hop,FOp.out_rename ..⟩
  exact ⟨(hi.val _ hv).trans (he i),hi.lt _ hv⟩

 theorem tblFrame {base : Addr} {s t : State} (hk : ProgKeep M base tblW s t) : Frame base work s t :=
  AllocatedFrame.of_prog hk clob_regs (by decide +kernel)

end VG.Proof.P256.EcdhJac

end
