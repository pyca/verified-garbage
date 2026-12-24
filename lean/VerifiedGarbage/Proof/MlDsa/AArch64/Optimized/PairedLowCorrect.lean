module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Paired
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.PairedConsts
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.PairedTable
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InnerBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseFinalSlice
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseFive
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSetup
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseStaticCore
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTraversal
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFirstMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedSaved
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedStageRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedTableMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductLoad
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFinish
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TraversalBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.FusedInverseContract
public import VerifiedGarbage.Proof.MlDsa.RawInverseContract
public import VerifiedGarbage.Proof.MlDsa.ResponseZContract
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.AArch64.Target
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseCore
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseMemoryCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MemoryBank
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCallTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseInit
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowWord
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.SliceFrame
import VerifiedGarbage.Proof.MlDsa.Sign.Iter
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.TCB.AArch64.Simd
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
meta import VerifiedGarbage.Proof.MlKem.AArch64.Common

/-! ### `MlDsa.AArch64.Optimized.PairedTableDecode`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.PairedTable
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.PairedBase (z bar)

theorem Words.layer1 {m : Mem} {p : Addr} (h : Words m p)
    {u g e : Nat} (hu : u<8) (hg : g<4) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+0+32*g)) 16) e=BitVec.ofNat 32 (z (255-16*u-4*g-e)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+0+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z (255-16*u-4*g-e))) := by
  exact h.row (by decide) he (by omega_using [hu, hg]) (layer1_values hu hg he)

theorem Words.layer2 {m : Mem} {p : Addr} (h : Words m p)
    {u g e : Nat} (hu : u<8) (hg : g<4) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+128+32*g)) 16) e=BitVec.ofNat 32 (z (127-8*u-2*g-e/2)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+128+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z (127-8*u-2*g-e/2))) := by
  exact h.row (by decide) he (by omega_using [hu, hg]) (layer2_values hu hg he)

theorem Words.layer4 {m : Mem} {p : Addr} (h : Words m p)
    {u g e : Nat} (hu : u<8) (hg : g<4) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+256+32*g)) 16) e=BitVec.ofNat 32 (z (63-4*u-g)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+256+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z (63-4*u-g))) := by
  exact h.row (by decide) he (by omega_using [hu, hg]) (layer4_values hu hg he)

theorem Words.layer8 {m : Mem} {p : Addr} (h : Words m p)
    {u g e : Nat} (hu : u<8) (hg : g<2) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+384+32*g)) 16) e=BitVec.ofNat 32 (z (31-2*u-g)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+384+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z (31-2*u-g))) := by
  exact h.row (by decide) he (by omega_using [hu, hg]) (layer8_values hu hg he)

theorem Words.layer16 {m : Mem} {p : Addr} (h : Words m p)
    {u e : Nat} (hu : u<8) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+448)) 16) e=BitVec.ofNat 32 (z (15-u)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+464)) 16) e=BitVec.ofNat 32 (bar (z (15-u))) := by
  exact h.row (g := 0) (off := 448) (by decide) he (by omega_using [hu]) (layer16_values hu he)

theorem Words.tail {m : Mem} {p : Addr} (h : Words m p)
    {j e : Nat} (hj : j<8) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (3840+32*j)) 16) e=BitVec.ofNat 32 (tailRoot j) ∧
    vword (m.read (p+BitVec.ofNat 64 (3840+32*j+16)) 16) e=BitVec.ofNat 32 (bar (tailRoot j)) := by
  have hv := tail_values hj he
  have h0 : 3840+32*j=4*(960+8*j) := by omega_using []
  have h1 : 3840+32*j+16=4*(960+8*j+4) := by omega_using []
  constructor
  · rw [h0,h.vector (by omega_using [hj]) he,hv.1]
  · rw [h1,h.vector (by omega_using [hj]) he,show 960+8*j+4+e=960+8*j+e+4 by omega_using [],hv.2]

end VG.Proof.MlDsa.AArch64.Optimized.PairedTable

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedFirstRoots`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (localOffset)

theorem local_words {m : Mem} {p : Addr} (h : PairedTable.Words m p)
    {u : Nat} (hu : u<8) (i : Fin 7) {e : Nat} (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+localOffset i.val)) 16) e=BitVec.ofInt 32 (localRoot u i.val e) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+localOffset i.val+16)) 16) e=
      BitVec.ofInt 32 (reciprocal (localRoot u i.val e)) := by
  by_cases hi : i.val<4
  · simp only [localOffset,localRoot,localIndex,hi,ite_true,← Nat.add_assoc]
    exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (63-4*u-i.val)) (h.layer4 (u := u) (g := i.val) (e := e) hu hi he)
  · by_cases hj : i.val<6
    · simp only [localOffset,localRoot,localIndex,hi,hj,ite_false,ite_true,← Nat.add_assoc]
      exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (31-2*u-(i.val-4))) (h.layer8 (u := u) (g := i.val-4) (e := e) hu (by omega_using [hj]) he)
    · simp only [localOffset,localRoot,localIndex,hi,hj,ite_false]
      exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (15-u)) (h.layer16 (u := u) (e := e) hu he)

theorem packed_words {m : Mem} {p : Addr} (h : PairedTable.Words m p)
    {u g len e : Nat} (hu : u<8) (hg : g<4) (hl : len=1 ∨ len=2) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+packedOffset g len)) 16) e=BitVec.ofInt 32 (packedRoot u g len e) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+packedOffset g len+16)) 16) e=
      BitVec.ofInt 32 (reciprocal (packedRoot u g len e)) := by
  rcases hl with rfl | rfl
  · simp only [packedRoot,packedOffset,ite_true,← Nat.add_assoc]
    exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (255-16*u-4*g-e))
      (h.layer1 (u := u) (g := g) (e := e) hu hg he)
  · simp only [packedRoot,packedOffset,show ¬(2=1) by decide,ite_false,← Nat.add_assoc]
    exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (127-8*u-2*g-e/2))
      (h.layer2 (u := u) (g := g) (e := e) hu hg he)

theorem packed_tableRoots {s : State} {p : Addr} {u : Nat} (hu : u<8)
    (h : PairedTable.Words s.mem p)
    (hr : ∀ off, off+16≤4096 → InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 off) 16)
    (hx : s.gpr .x1=p+BitVec.ofNat 64 (480*u))
    (hq : ∀ e<4, vword (s.v .v31) e=8380417#32) : PackedRoots s (packedRoot u) := by
  refine ⟨hq,fun g _ len _ e _ => packedRoot_range u g len e,?_,?_,?_⟩
  · intro g hg len hl b hb
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    have ho : packedOffset g len≤224 := by
      rcases hl with rfl | rfl <;> simp [packedOffset] <;> omega_using [hg]
    exact hr _ (by rcases hb with rfl | rfl <;> omega_using [hu, ho])
  · intro g hg len hl e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (packed_words h hu hg hl he).1
  · intro g hg len hl e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    simpa only [Nat.add_assoc] using (packed_words h hu hg hl he).2

theorem local_tableReady {s : State} {p : Addr} {u : Nat} (hu : u<8)
    (h : PairedTable.Words s.mem p)
    (hr : ∀off,off+16≤4096 → InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 off) 16)
    (hx : s.gpr .x1=p+BitVec.ofNat 64 (480*u)) (i : Fin 7) :
    RootReady s (localOffset i.val) (localRoot u i.val) := by
  have hb := localOffset_bound i
  refine ⟨hb.2,by omega_using [hb],?_,?_,fun e _ => localRoot_range u i e,?_,?_⟩
  · rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact hr _ (by omega_using [hu, hb])
  · rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact hr _ (by omega_using [hu, hb])
  · intro e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (local_words h hu i he).1
  · intro e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    simpa only [Nat.add_assoc] using (local_words h hu i he).2

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ## From `PairedAdvance.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

theorem firstAdvance_ok (s : State) : WP isa (.block firstAdvance) s fun t =>
    ((t.gpr .x0=s.gpr .x0+128 ∧ t.gpr .x1=s.gpr .x1+480 ∧
      t.gpr .x13=s.gpr .x13+128 ∧ t.gpr .x14=s.gpr .x14+128 ∧
      t.gpr .x11=s.gpr .x11-1 ∧ t.mem=s.mem) ∧
      Keep [.x0,.x1,.x11,.x13,.x14] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  unfold firstAdvance
  arun
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedFirstLoop.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.AArch64 (Keep)

theorem tableWords_frame {m m' : Mem} {p : Addr} {rs : List Region}
    (h : PairedTable.Words m p) (hf : Frame rs m m')
    (hd : ∀r∈rs,(⟨p,4096⟩:Region).Disjoint r) : PairedTable.Words m' p := by
  intro k hk
  rw [hf.readW (r:=⟨p,4096⟩) (by exact Offset.contains_base p (by omega_using [hk]) (by omega_using [hk])) hd (by decide)]
  exact h k hk

theorem firstLoop_ok {s : State}
    (ht : PairedTable.Words s.mem (s.gpr .x1))
    (hd : ((⟨s.gpr .x1,4096⟩ : Region)).Disjoint ((⟨s.gpr .x0,2048⟩ : Region)))
    (hc : s.gpr .x11=8) (hq : ProductConstants s)
    (hrt : ∀ off, off+16≤4096 → InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 off) 16)
    (hr : ∀ u<8, ∀ i : Fin 8,
      InRegions (s.rd++s.wr) ((s.gpr .x13+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (16*i.val)) 16 ∧
      ∀poly:Fin 2,InRegions (s.rd++s.wr) ((s.gpr .x14+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (1024*poly.val+16*i.val)) 16)
    (hw : ∀ u<8, ∀poly:Fin 2,∀ i : Fin 8, InRegions s.wr
      ((s.gpr .x0+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (1024*poly.val+16*i.val)) 16) :
    WP isa (.loop (.block (firstCode++firstAdvance)) (.nonzero .x .x11)) s fun t =>
      Keep [.x0,.x1,.x11,.x13,.x14] s t ∧ ProductConstants t ∧
      t.gpr .x0=s.gpr .x0+1024 ∧ t.gpr .x1=s.gpr .x1+3840 ∧
      t.gpr .x13=s.gpr .x13+1024 ∧ t.gpr .x14=s.gpr .x14+1024 ∧
      t.mem=firstPassMem s.mem (s.gpr .x0) (s.gpr .x13) (s.gpr .x14) 8 := by
  let I := fun u t => Keep [.x0,.x1,.x11,.x13,.x14] s t ∧ ProductConstants t ∧
    t.gpr .x0=s.gpr .x0+BitVec.ofNat 64 (128*u) ∧
    t.gpr .x1=s.gpr .x1+BitVec.ofNat 64 (480*u) ∧
    t.gpr .x13=s.gpr .x13+BitVec.ofNat 64 (128*u) ∧
    t.gpr .x14=s.gpr .x14+BitVec.ofNat 64 (128*u) ∧
    t.mem=firstPassMem s.mem (s.gpr .x0) (s.gpr .x13) (s.gpr .x14) u
  apply VG.Proof.MlDsa.AArch64.Arith.wp_countdown (N := 8) (by decide) (by decide) I ?_ ?_ hc
  · intro u hu t hi _
    rcases hi with ⟨hk,hqt,hp0,hp1,hp13,hp14,hm⟩
    have hf : Frame [(⟨s.gpr .x0,2048⟩ : Region)] s.mem t.mem := by
      rw [hm]; exact firstPass_frame (by omega_using [hu])
    have ht' : PairedTable.Words t.mem (s.gpr .x1) :=
      tableWords_frame ht hf (by simpa only [List.mem_singleton,forall_eq,Region] using hd)
    have hrt' : ∀ off, off+16≤4096 → InRegions (t.rd++t.wr) (s.gpr .x1+BitVec.ofNat 64 off) 16 := by
      simpa only [hk.rd,hk.wr] using hrt
    have hqword : ∀ e<4, vword (t.v .v31) e=8380417#32 := by
      intro e he
      rw [hqt.qv,VG.Proof.MlKem.AArch64.vword_ofVWords _ _ _ _ he]
      have heq : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega_using [he]
      rcases heq with rfl | rfl | rfl | rfl <;> rfl
    refine first_ok u hqt (packed_tableRoots hu ht' hrt' hp1 hqword)
      (local_tableReady hu ht' hrt' hp1) ?_ ?_ fun t₁ ⟨v,hv,hv₁⟩ => ?_
    · intro j hj
      constructor
      · simpa only [hk.rd,hk.wr,hp13] using (hr u hu ⟨j,hj⟩).1
      · intro poly hpoly
        simpa only [hk.rd,hk.wr,hp14] using (hr u hu ⟨j,hj⟩).2 ⟨poly,hpoly⟩
    · intro poly j
      simpa only [hk.wr,hp0] using hw u hu poly j
    · have hk₁ : Keep [] t t₁ := (hv.keep.trans hv₁.keep).mono
      refine WP.mono (firstAdvance_ok t₁) fun t₂ ⟨⟨⟨hp₂,hp₃,hp₄,hp₅,hc₂,hm₂⟩,hk₂⟩,hvec₂⟩ => ?_
      refine ⟨⟨((hk.trans hk₁).trans hk₂).mono,?_,?_,?_,?_,?_,?_⟩,?_⟩
      · exact ⟨by rw [hvec₂,hv₁.v,hv.get .v31 (by decide)]; exact hqt.qv,
          by rw [hvec₂,hv₁.v,hv.get .v30 (by decide)]; exact hqt.qiv⟩
      · rw [hp₂,hk₁.get .x0,hp0]
        rw [show 128*(u+1)=128*u+128 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]; rfl
      · rw [hp₃,hk₁.get .x1,hp1]
        rw [show 480*(u+1)=480*u+480 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]; rfl
      · rw [hp₄,hk₁.get .x13,hp13]
        rw [show 128*(u+1)=128*u+128 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]; rfl
      · rw [hp₅,hk₁.get .x14,hp14]
        rw [show 128*(u+1)=128*u+128 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]; rfl
      · rw [hm₂,hv₁.mem]
        simp only [inputValues_eq,hm,hp0,hp13,hp14,firstPassMem]
      · rw [hc₂,hk₁.get .x11]; rfl
  · exact ⟨Keep.refl _ _,hq,by simp,by simp,by simp,by simp,rfl⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ### `MlDsa.AArch64.Optimized.PairedFinalLoop`, which only this module used -/

section

/-! ## From `PairedFinalRoots.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Inverse (finalZ finalValue reciprocal_nat)

theorem tailRoot_final (i : Fin 7) : PairedTable.tailRoot i.val=finalValue i.val := by
  fin_cases i <;> rfl

theorem final_tableReady {s : State} {p : Addr}
    (h : PairedTable.Words s.mem p)
    (hr : ∀off,off+16≤4096 → InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 off) 16)
    (hx : s.gpr .x1=p+BitVec.ofNat 64 3840) (i : Fin 7) : RootReady s (32*i.val) (finalZ i.val) := by
  refine ⟨by omega_using [],by omega_using [],?_,?_,fun e _ => Inverse.finalZ_range i.val e,?_,?_⟩
  · rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact hr _ (by omega_using [])
  · rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact hr _ (by omega_using [])
  · intro e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [(h.tail (j:=i.val) (by omega_using []) he).1,tailRoot_final i]
    exact (BitVec.ofInt_natCast ..).symm
  · intro e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add,← Nat.add_assoc]
    rw [(h.tail (j:=i.val) (by omega_using []) he).2,tailRoot_final i]
    exact reciprocal_nat _

theorem scale_tableReady {s : State} {p : Addr}
    (h : PairedTable.Words s.mem p)
    (hr : ∀off,off+16≤4096 → InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 off) 16)
    (hx : s.gpr .x1=p+BitVec.ofNat 64 3840) : RootReady s 224 (fun _ => 16382) := by
  refine ⟨by decide,by decide,?_,?_,by intro e he; decide,?_,?_⟩
  · rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]; exact hr 4064 (by decide)
  · rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]; exact hr 4080 (by decide)
  · intro e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.tail (j:=7) (by decide) he).1
  · intro e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.tail (j:=7) (by decide) he).2

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedFinalLoop.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

def finalGprs : List Reg := [.x2,.x12,.x15,.x16]

theorem ready_finalFrame {s t : State} (h : CheckReady s)
    (hf : CallFrame finalGprs finalCheckRegs s t) : CheckReady t := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf.vec .v31 (by decide)]; exact h.q
  · rw [hf.vec .v8 (by decide)]; exact h.bias
  · rw [hf.vec .v12 (by decide),hf.vec .v11 (by decide)]; exact h.neg
  · rw [hf.vec .v13 (by decide)]; exact h.zero

theorem constantsAt_finalFrame {s t : State} (hf : CallFrame finalGprs finalCheckRegs s t) :
    constantsAt t=constantsAt s := by
  unfold constantsAt
  rw [hf.vec .v11 (by decide),hf.vec .v9 (by decide),hf.vec .v10 (by decide)]

theorem finalLoop_ok {s : State} {table : Addr}
    (ht : PairedTable.Words s.mem table)
    (hd : (⟨table,4096⟩:Region).Disjoint ⟨s.gpr .x15,2048⟩)
    (hx : s.gpr .x1=table+BitVec.ofNat 64 3840)
    (hcount : s.gpr .x12=8) (hc : CheckReady s)
    (hrt : ∀off,off+16≤4096 → InRegions (s.rd++s.wr) (table+BitVec.ofNat 64 off) 16)
    (hr : ∀u<8,∀p:Fin 2,∀j:Fin 8,InRegions (s.rd++s.wr)
      ((s.gpr .x2+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16)
    (hw : ∀u<8,∀p:Fin 2,∀j:Fin 8,
      InRegions (s.rd++s.wr) ((s.gpr .x15+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16 ∧
      (InRegions (s.rd++s.wr) ((s.gpr .x16+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16) ∧
      InRegions s.wr ((s.gpr .x15+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16) :
    WP isa (.loop (.block (finalCheckCode++finalAdvance)) (.nonzero .x .x12)) s fun t =>
      CallFrame finalGprs finalCheckRegs s t ∧
      t.gpr .x2=s.gpr .x2+128 ∧ t.gpr .x15=s.gpr .x15+128 ∧ t.gpr .x16=s.gpr .x16+128 ∧
      dataAt t=finalPassData (s.gpr .x2) (s.gpr .x15) (s.gpr .x16) (constantsAt s) (dataAt s) 8 := by
  let I := fun u t => CallFrame finalGprs finalCheckRegs s t ∧
    t.gpr .x2=s.gpr .x2+BitVec.ofNat 64 (16*u) ∧
    t.gpr .x15=s.gpr .x15+BitVec.ofNat 64 (16*u) ∧
    t.gpr .x16=s.gpr .x16+BitVec.ofNat 64 (16*u) ∧
    dataAt t=finalPassData (s.gpr .x2) (s.gpr .x15) (s.gpr .x16) (constantsAt s) (dataAt s) u
  apply VG.Proof.MlDsa.AArch64.Arith.wp_countdown (N:=8) (by decide) (by decide) I ?_ ?_ hcount
  · intro u hu t hi _
    rcases hi with ⟨hf,h2,h15,h16,hdata⟩
    have hm := congrArg CheckData.mem hdata
    have fm : Frame [⟨s.gpr .x15,2048⟩] s.mem t.mem := by
      change Frame _ _ (dataAt t).mem
      rw [hdata]; exact finalPass_frame _ _ _ _ _ (by omega_using [hu])
    have ht' := tableWords_frame ht fm (by simpa only [List.mem_singleton,forall_eq] using hd)
    have rt : ∀off,off+16≤4096 → InRegions (t.rd++t.wr) (table+BitVec.ofNat 64 off) 16 := by
      simpa only [hf.rd,hf.wr] using hrt
    have hx' : t.gpr .x1=table+BitVec.ofNat 64 3840 := by rw [hf.gpr .x1 (by decide),hx]
    refine finalCheck_ok ?_ (final_tableReady ht' rt hx') (scale_tableReady ht' rt hx')
      (ready_finalFrame hc hf) ?_ fun a ha had => ?_
    · simpa only [hf.rd,hf.wr,h2] using hr u hu
    · simpa only [hf.rd,hf.wr,h15,h16] using hw u hu
    · refine WP.mono (finalAdvance_ok a) fun b ⟨⟨⟨hb2,hb15,hb16,hb12,hbm⟩,hbk⟩,hbv⟩ => ?_
      have hab := (CallFrame.ofStep ha).trans (CallFrame.ofKeep hbk hbv)
      have hsb : CallFrame finalGprs finalCheckRegs s b := (hf.trans hab).mono (by simp [finalGprs]) (by simp)
      refine ⟨⟨hsb,?_,?_,?_,?_⟩,?_⟩
      · rw [hb2,ha.gpr,h2,show 16*(u+1)=16*u+16 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]; rfl
      · rw [hb15,ha.gpr,h15,show 16*(u+1)=16*u+16 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]; rfl
      · rw [hb16,ha.gpr,h16,show 16*(u+1)=16*u+16 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]; rfl
      · have hba : dataAt b=dataAt a := by unfold dataAt; rw [hbm,hbv]
        rw [hba,had]
        unfold finalCheckData rawPairAt
        rw [h2,h15,h16,constantsAt_finalFrame hf,hdata]
        simp only [finalPassData]
        exact congrArg (fun mm => checkRun (fun p => Inverse.rawFinalValues (readPair mm
          (s.gpr .x2+BitVec.ofNat 64 (16*u)) 128 p)) _ _ _ _ allChecks) hm
      · rw [hb12,ha.gpr]; rfl
  · exact ⟨⟨fun _ _ => rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,by simp,by simp,by simp,rfl⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/PairedRestoreLoop.lean`, which only this module imported.
section

/-! ## From `PairedReturn.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.MlDsa.AArch64.Optimized.Response (hintFinishValue)

/-- Restore the saved ABI vectors after returning the exact combined checks.
The intermediate kernel may use every vector register, including v8--v15. -/
theorem finish_saved_ok {s₀ s : State} {work : Addr}
    {gr : List Reg} {vr : List VReg} (hf : CallFrame gr vr s₀ s)
    (hx : s.gpr .x2=work+BitVec.ofNat 64 128) (hs : Saved s.mem work s₀.v)
    (hr : ∀p∈extraSlots 1920,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 p.2) 16) :
    WP isa (.block (finish)) s fun t =>
      Keep (gr++([.x0,.x9,.x10] : List Reg)) s₀ t ∧ t.mem=s.mem ∧ t.gpr .x0=hintFinishValue (s.v .v14) (s.v .v30) := by
  rw [finish_split,WP.block_append_iff]
  refine WP.mono (return_ok s) fun a ⟨⟨⟨ha,hm⟩,hk⟩,hv⟩ => ?_
  have hxa : a.gpr .x2=work+BitVec.ofNat 64 128 := (hk.get .x2 (by decide)).trans hx
  have hsa : Saved a.mem work s₀.v := by rw [hm]; exact hs
  have hra : ∀p∈extraSlots 1920,InRegions (a.rd++a.wr) (a.gpr .x2+BitVec.ofNat 64 p.2) 16 := by
    intro p hp
    rw [hk.rd,hk.wr,hk.get .x2 (by decide)]
    exact hr p hp
  have hframe := hf.trans (CallFrame.ofKeep hk hv)
  simpa only [List.append_nil] using
    (restore_preservedV (rest := []) hxa hsa hra fun t ht hvt => WP.block_nil_iff.mpr (show
      Keep (gr++([.x0,.x9,.x10] : List Reg)) s₀ t ∧ t.mem=s.mem ∧ t.gpr .x0=hintFinishValue (s.v .v14) (s.v .v30) from
      ⟨⟨fun r h => (congrFun ht.gpr r).trans (hframe.gpr r h),
        ht.rd.trans hframe.rd,ht.wr.trans hframe.wr,ht.sp.trans hframe.sp,hvt⟩,
       ht.mem.trans hm,(congrFun ht.gpr .x0).trans ha⟩))

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedRestoreLoop.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.MlDsa.AArch64.Optimized.Response (hintFinishValue)

/-- The response loop's writes are framed away from saved registers. Restoring
those registers closes the ABI independently of the loop's vector clobbers. -/
theorem loop_finish_ok {s₀ s : State} {work : Addr}
    {gr gs : List Reg} {vr vs : List VReg} {body : Prog isa} {d : CheckData} {writes : List Region}
    (hf : CallFrame gr vr s₀ s) (hs : Saved s.mem work s₀.v)
    (hd : ∀r∈writes,(⟨work+BitVec.ofNat 64 2048,128⟩:Region).Disjoint r)
    (hr : ∀p∈extraSlots 1920,InRegions (s.rd++s.wr)
      ((work+BitVec.ofNat 64 128)+BitVec.ofNat 64 p.2) 16)
    (hb : WP isa body s fun u => CallFrame gs vs s u ∧ u.gpr .x2=work+BitVec.ofNat 64 128 ∧
      dataAt u=d ∧ Frame writes s.mem u.mem) :
    WP isa (.seq body (.block (finish))) s fun t =>
      Keep ((gr++gs)++([.x0,.x9,.x10] : List Reg)) s₀ t ∧
      t.mem=d.mem ∧ t.gpr .x0=hintFinishValue d.count d.flags := by
  refine WP.seq (WP.mono hb fun u ⟨hu,hx,hdata,hm⟩ => ?_)
  have hs' : Saved u.mem work s₀.v := hs.frame hm hd
  have hr' : ∀p∈extraSlots 1920,InRegions (u.rd++u.wr) (u.gpr .x2+BitVec.ofNat 64 p.2) 16 := by
    intro p hp
    rw [hu.rd,hu.wr,hx]
    exact hr p hp
  refine WP.mono (finish_saved_ok (hf.trans hu) hx hs' hr') fun t ⟨ht,htm,htv⟩ => ?_
  refine ⟨ht,htm.trans (congrArg CheckData.mem hdata),?_⟩
  rw [htv,← hdata]
  rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end
end

end

@[expose] public section

end

/-! ## MlDsa.AArch64.Optimized.PairedMiddle -/

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/PairedConstants.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (wp_vop)
open VG.Proof.MlDsa.AArch64.Optimized.HighPack (SetupKeep)
open VG.Proof.MlDsa.AArch64.Optimized.Response (setup_ofChg setup_mono)
open VG.Impl.MlDsa.AArch64.Optimized.Paired

def commonConstants : List Instr := vc .v8 (2^22) ++ vc .v10 1 ++
  [.vop (.dup .s4 .v9 .x8),.vop (.sub .s4 .v9 .v9 .v10),
   .vop (.dup .s4 .v10 .x8),.vop (.add .s4 .v10 .v10 .v9),.vop (.movi0 .v30)]

theorem commonConstants_ok (s : State) :
    WP isa (.block commonConstants) s fun t =>
      SetupKeep [.v8,.v9,.v10,.v30] s t ∧
      t.v .v8=HighPack.repeatedWord (2^22) ∧ t.v .v30=0 ∧
      (∀e<4,vword (t.v .v9) e=(s.gpr .x8).setWidth 32-1) ∧
      (∀e<4,vword (t.v .v10) e=(s.gpr .x8).setWidth 32+((s.gpr .x8).setWidth 32-1)) := by
  unfold commonConstants
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.mono (HighPack.vc_ok s .v8 (2^22)) fun a ha => ?_
  rw [WP.block_append_iff]
  refine WP.mono (HighPack.vc_ok a .v10 1) fun b hb => ?_
  refine wp_vop (d := .v9) rfl fun c hc => wp_vop (d := .v9) rfl fun d hd =>
    wp_vop (d := .v10) rfl fun e he => wp_vop (d := .v10) rfl fun f hf =>
    wp_vop (d := .v30) rfl fun t ht => WP.block_nil_iff.mpr ?_
  have hframe := (SetupKeep.ofConst ha.1).trans ((SetupKeep.ofConst hb.1).trans
    (setup_ofChg (hc.chg.trans (hd.chg.trans (he.chg.trans (hf.chg.trans ht.chg))))))
  refine ⟨setup_mono hframe (by decide),?_,ht.v,?_,?_⟩
  · rw [ht.other .v8 (by decide),hf.other .v8 (by decide),he.other .v8 (by decide),
      hd.other .v8 (by decide),hc.other .v8 (by decide),hb.1.vec .v8 (by decide),ha.2]
  · intro i hi
    rw [ht.other .v9 (by decide),hf.other .v9 (by decide),he.other .v9 (by decide),hd.v,
      vword_map2 _ _ _ hi,hc.v,hc.other .v10 (by decide),hb.2,HighPack.repeatedWord_lane _ hi]
    change vword (HighPack.repeatedWord (b.gpr .x8).toNat) i - 1 = _
    rw [HighPack.repeatedWord_lane _ hi,hb.1.gpr .x8 (by decide),ha.1.gpr .x8 (by decide)]
    rfl
  · intro i hi
    rw [ht.other .v10 (by decide),hf.v,vword_map2 _ _ _ hi,he.v,
      he.other .v9 (by decide),hd.v,vword_map2 _ _ _ hi,hc.v,
      hc.other .v10 (by decide),hb.2,HighPack.repeatedWord_lane _ hi]
    change vword (HighPack.repeatedWord (d.gpr .x8).toNat) i +
      (vword (HighPack.repeatedWord (b.gpr .x8).toNat) i-1) = _
    rw [HighPack.repeatedWord_lane _ hi,HighPack.repeatedWord_lane _ hi,hd.gpr,hc.gpr,
      hb.1.gpr .x8 (by decide),ha.1.gpr .x8 (by decide)]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired
end

end

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (wp_vop)
open VG.Proof.MlDsa.AArch64.Optimized.HighPack (SetupKeep)
open VG.Proof.MlDsa.AArch64.Optimized.Response (setup_ofChg setup_mono)

def hintConstants : List Instr :=
  [.vop (.dup .s4 .v11 .x17),.vop (.movi0 .v13),
   .vop (.sub .s4 .v12 .v13 .v11),.vop (.movi0 .v14)]

theorem hintConstants_ok (s : State) : WP isa (.block hintConstants) s fun t =>
    SetupKeep [.v11,.v12,.v13,.v14] s t ∧ t.v .v13=0 ∧ t.v .v14=0 ∧
    (∀e<4,vword (t.v .v11) e=(s.gpr .x17).setWidth 32) ∧
    (∀e<4,vword (t.v .v12) e= -(s.gpr .x17).setWidth 32) := by
  unfold hintConstants
  refine wp_vop (d := .v11) rfl fun a ha => wp_vop (d := .v13) rfl fun b hb =>
    wp_vop (d := .v12) rfl fun c hc => wp_vop (d := .v14) rfl fun t ht =>
    WP.block_nil_iff.mpr ?_
  refine ⟨setup_mono (setup_ofChg (ha.chg.trans (hb.chg.trans (hc.chg.trans ht.chg)))) (by decide),
    by rw [ht.other .v13 (by decide),hc.other .v13 (by decide),hb.v],ht.v,?_,?_⟩
  · intro i hi
    rw [ht.other .v11 (by decide),hc.other .v11 (by decide),hb.other .v11 (by decide),ha.v]
    change vword (HighPack.repeatedWord (s.gpr .x17).toNat) i = _
    rw [HighPack.repeatedWord_lane _ hi]
    rfl
  · intro i hi
    rw [ht.other .v12 (by decide),hc.v,vword_map2 _ _ _ hi,hb.v,
      hb.other .v11 (by decide),ha.v]
    change vword 0 i-vword (HighPack.repeatedWord (s.gpr .x17).toNat) i = _
    rw [HighPack.repeatedWord_lane _ hi]
    have hz : vword 0 i=0 := by
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega_using [hi]) with rfl | rfl | rfl | rfl <;> rfl
    rw [hz]
    exact BitVec.zero_sub _

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedMiddle.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlKem.AArch64 (mov)
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.MlDsa.AArch64.Optimized.HighPack (SetupKeep)
open VG.Proof.MlDsa.AArch64.Optimized.Response (setup_mono)

def middleMoves : List Instr := [.subImm .x .x0 .x0 1024,mov .x2 .x0,.movz .x .x12 8 0]

theorem middleMoves_ok (s : State) : WP isa (.block middleMoves) s fun t =>
    ((t.gpr .x0=s.gpr .x0-1024 ∧ t.gpr .x2=s.gpr .x0-1024 ∧
      t.gpr .x12=8 ∧ t.mem=s.mem) ∧ Keep [.x0,.x2,.x12] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  unfold middleMoves mov
  arun
  exact ⟨rfl,rfl⟩

def constantRegs : List VReg := [.v8,.v9,.v10,.v11,.v12,.v13,.v14,.v15,.v30]

theorem hConstants_ok (s : State)
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32) :
    WP isa (.block (constants)) s fun t =>
      SetupKeep constantRegs s t ∧ CheckReady t ∧ t.v .v30=0 ∧ t.v .v14=0 ∧
      (∀e<4,vword (t.v .v11) e=(s.gpr .x17).setWidth 32) ∧
      (∀e<4,vword (t.v .v9) e=(s.gpr .x8).setWidth 32-1) ∧
      (∀e<4,vword (t.v .v10) e=(s.gpr .x8).setWidth 32+((s.gpr .x8).setWidth 32-1)) := by
  change WP isa (.block (commonConstants++hintConstants)) s _
  rw [WP.block_append_iff]
  refine WP.mono (commonConstants_ok s) fun a ⟨ha,hbias,hflag,hl,hu⟩ => ?_
  refine WP.mono (hintConstants_ok a) fun t ⟨ht,hzero,hcount,hgamma,hneg⟩ => ?_
  have hf : SetupKeep constantRegs s t := setup_mono (ha.trans ht) (by decide)
  refine ⟨hf,⟨?_,?_,?_,?_⟩,?_,hcount,?_,?_,?_⟩
  · rw [hf.vec .v31 (by decide)]; exact hq
  · intro e he
    rw [ht.vec .v8 (by decide),hbias,HighPack.repeatedWord_lane _ he]
  · intro e he
    rw [hneg e he,hgamma e he]
  · intro e he
    rw [hzero]
    rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl <;> rfl
  · rw [ht.vec .v30 (by decide),hflag]
  · intro e he
    rw [hgamma e he,ha.gpr .x17 (by decide)]
  · rw [ht.vec .v9 (by decide)]; exact hl
  · rw [ht.vec .v10 (by decide)]; exact hu

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep wp_scalar wp_vop)

theorem productConst_ok (s : State) :
    WP isa (.block (VG.Impl.MlDsa.AArch64.Arith.movW .x10 58728449 ++
      ([.vop (.dup .s4 .v30 .x10)] : List Instr))) s fun t =>
    Keep [.x10] s t ∧ t.mem=s.mem ∧ t.v .v30=HighPack.repeatedWord 58728449 := by
  refine wp_scalar (by rfl) (VG.Proof.MlDsa.AArch64.Arith.movW_ok .x10 _ s)
    fun a ⟨⟨ha,hm⟩,hk⟩ hv => ?_
  refine wp_vop (d := .v30) rfl fun t ht => WP.block_nil_iff.mpr ?_
  refine ⟨?_,by rw [ht.mem,hm],?_⟩
  · refine ⟨by intro r hr; rw [ht.gpr,hk.gpr r hr],by rw [ht.rd,hk.rd],
      by rw [ht.wr,hk.wr],by rw [ht.sp,hk.sp],?_⟩
    intro r hr
    rw [ht.other r (by intro he; subst r; simp [preservedV] at hr),hv]
  · rw [ht.v,ha]
    change ofVWords _ _ _ _ = HighPack.repeatedWord _
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq,HighPack.repeatedWord]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)

def finalKernel : Prog isa :=
  .seq (.loop (.block (finalCheckCode++finalAdvance)) (.nonzero .x .x12))
    (.block finish)

/-- Exact final inverse/check traversal followed by return and ABI restore. -/
theorem finalKernel_ok {s₀ s : State} {table work : Addr}
    {gr : List Reg} {vr : List VReg}
    (hf : CallFrame gr vr s₀ s) (hs : Saved s.mem work s₀.v)
    (hwork : s.gpr .x2=work)
    (hsd : (⟨work+BitVec.ofNat 64 2048,128⟩:Region).Disjoint ⟨s.gpr .x15,2048⟩)
    (hrs : ∀p∈extraSlots 1920,InRegions (s.rd++s.wr)
      ((work+BitVec.ofNat 64 128)+BitVec.ofNat 64 p.2) 16)
    (ht : PairedTable.Words s.mem table)
    (hd : (⟨table,4096⟩:Region).Disjoint ⟨s.gpr .x15,2048⟩)
    (hx : s.gpr .x1=table+BitVec.ofNat 64 3840)
    (hcount : s.gpr .x12=8) (hc : CheckReady s)
    (hrt : ∀off,off+16≤4096 → InRegions (s.rd++s.wr) (table+BitVec.ofNat 64 off) 16)
    (hr : ∀u<8,∀p:Fin 2,∀j:Fin 8,InRegions (s.rd++s.wr)
      ((s.gpr .x2+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16)
    (hw : ∀u<8,∀p:Fin 2,∀j:Fin 8,
      InRegions (s.rd++s.wr) ((s.gpr .x15+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16 ∧
      (InRegions (s.rd++s.wr) ((s.gpr .x16+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16) ∧
      InRegions s.wr ((s.gpr .x15+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16) :
    WP isa finalKernel s fun t =>
      let d := finalPassData work (s.gpr .x15) (s.gpr .x16) (constantsAt s) (dataAt s) 8
      Keep ((gr++finalGprs)++([.x0,.x9,.x10] : List Reg)) s₀ t ∧
      t.mem=d.mem ∧ t.gpr .x0=Response.hintFinishValue d.count d.flags := by
  unfold finalKernel
  refine loop_finish_ok hf hs (vs := finalCheckRegs) (writes := [⟨s.gpr .x15,2048⟩])
    (by simpa only [List.mem_singleton,forall_eq] using hsd) hrs ?_
  refine WP.mono (finalLoop_ok ht hd hx hcount hc hrt hr hw)
    fun t ⟨hft,h2,_,_,hdata⟩ => ?_
  refine ⟨hft,by simpa only [hwork,show (128:Addr)=BitVec.ofNat 64 128 by rfl] using h2,by simpa only [hwork] using hdata,?_⟩
  change Frame _ _ (dataAt t).mem
  rw [hdata]
  exact finalPass_frame _ _ _ _ _ (by decide)

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedInit.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (localOffset)

def init : List Instr :=
  VG.Impl.MlDsa.AArch64.Arith.movW .x10 58728449 ++ [.vop (.dup .s4 .v30 .x10)] ++
  VG.Impl.MlDsa.AArch64.Optimized.Paired.vc .v31 8380417 ++ [.movz .x .x11 8 0]

theorem initCounter_ok (s : State) : WP isa (.block [.movz .x .x11 8 0]) s fun t =>
    ((t.gpr .x11=8 ∧ t.mem=s.mem) ∧ Keep [.x11] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun

theorem init_ok (s : State) : WP isa (.block init) s fun t =>
    Keep [.x9,.x10,.x11] s t ∧ t.mem=s.mem ∧ t.gpr .x11=8 ∧ ProductConstants t := by
  unfold init
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.mono (productConst_ok s) fun a ⟨hka,hma,h30⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (HighPack.vc_ok a .v31 8380417) fun b hb => ?_
  refine WP.mono (initCounter_ok b) fun t ⟨⟨⟨h11,hm⟩,hk⟩,hv⟩ => ?_
  refine ⟨((hka.trans (constKeep_keep hb.1 (by decide))).trans hk).mono,
    hm.trans (hb.1.mem.trans hma),h11,?_⟩
  exact ⟨by rw [hv,hb.2]; rfl,by rw [hv,hb.1.vec .v30 (by decide),h30]; rfl⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedSetupFrame.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.MlDsa.AArch64.Optimized.HighPack (SetupKeep)

def allVectors : List VReg := [.v0,.v1,.v2,.v3,.v4,.v5,.v6,.v7,
  .v8,.v9,.v10,.v11,.v12,.v13,.v14,.v15,.v16,.v17,.v18,.v19,.v20,.v21,.v22,.v23,
  .v24,.v25,.v26,.v27,.v28,.v29,.v30,.v31]

/-- Scalar preservation can be carried across stages independently of vector
preservation: the final saved-vector restoration discharges the latter. -/
theorem CallFrame.ofKeepWide {gr : List Reg} {s t : State} (h : Keep gr s t) :
    CallFrame gr allVectors s t := by
  refine ⟨fun r hr => h.get r hr,h.rd,h.wr,h.sp,?_⟩
  intro r hr
  exact False.elim (hr ((show ∀r:VReg,r∈allVectors by intro r; cases r <;> decide) r))

theorem setup_callFrame {vr : List VReg} {s t : State} (h : SetupKeep vr s t) :
    CallFrame [.x9] vr s t :=
  ⟨fun r hr => h.gpr r (by simpa only [List.mem_singleton] using hr),h.rd,h.wr,h.sp,h.vec⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedCheckSetup.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlDsa.AArch64.Optimized.HighPack (SetupKeep)
open VG.Proof.MlDsa.AArch64.Optimized.Response (setup_mono)

structure CheckSetup (s t : State) : Prop where
  ready : CheckReady t
  flags : t.v .v30=0
  count : t.v .v14=0
  gamma : ∀e<4,vword (t.v .v11) e=(s.gpr .x17).setWidth 32
  lower : ∀e<4,vword (t.v .v9) e=(s.gpr .x8).setWidth 32-1
  width : ∀e<4,vword (t.v .v10) e=(s.gpr .x8).setWidth 32+((s.gpr .x8).setWidth 32-1)

theorem checkConstants_ok (s : State)
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32) :
    WP isa (.block constants) s fun t =>
      SetupKeep constantRegs s t ∧ CheckSetup s t := by
  refine WP.mono (hConstants_ok s hq) fun t ⟨hf,hc,hf0,hn,hg,hl,hw⟩ => ?_
  exact ⟨hf,⟨hc,hf0,hn,hg,hl,hw⟩⟩

def middleRegs : List Reg := [.x0,.x2,.x9,.x12]

theorem checkMiddle_ok (s : State)
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32) :
    WP isa (.block (middleMoves++constants)) s fun t =>
      CallFrame middleRegs constantRegs s t ∧ t.mem=s.mem ∧
      t.gpr .x0=s.gpr .x0-1024 ∧ t.gpr .x2=s.gpr .x0-1024 ∧ t.gpr .x12=8 ∧
      CheckSetup s t := by
  rw [WP.block_append_iff]
  refine WP.mono (middleMoves_ok s) fun a ⟨⟨⟨h0,h2,h12,hm⟩,hk⟩,hv⟩ => ?_
  refine WP.mono (checkConstants_ok a (by rw [hv]; exact hq)) fun t ⟨ht,hc⟩ => ?_
  refine ⟨((CallFrame.ofKeep hk hv).trans (setup_callFrame ht)).mono (by decide) (by simp),
    ht.mem.trans hm,(ht.gpr .x0 (by decide)).trans h0,(ht.gpr .x2 (by decide)).trans h2,
    (ht.gpr .x12 (by decide)).trans h12,?_⟩
  refine ⟨hc.ready,hc.flags,hc.count,?_,?_,?_⟩
  · simpa only [hk.get .x17 (by decide)] using hc.gamma
  · simpa only [hk.get .x8 (by decide)] using hc.lower
  · simpa only [hk.get .x8 (by decide)] using hc.width

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedFirstKernel.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

def firstKernel : Prog isa := .seq (.block init)
  (.loop (.block VG.Impl.MlDsa.AArch64.Optimized.PairedBase.firstBlock) (.nonzero .x .x11))

theorem firstKernel_ok {s : State}
    (ht : PairedTable.Words s.mem (s.gpr .x1))
    (hd : (⟨s.gpr .x1,4096⟩:Region).Disjoint ⟨s.gpr .x0,2048⟩)
    (hrt : ∀off,off+16≤4096 → InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 off) 16)
    (hr : ∀u<8,∀i:Fin 8,
      InRegions (s.rd++s.wr) ((s.gpr .x13+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (16*i.val)) 16 ∧
      ∀p:Fin 2,InRegions (s.rd++s.wr) ((s.gpr .x14+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (1024*p.val+16*i.val)) 16)
    (hw : ∀u<8,∀p:Fin 2,∀i:Fin 8,InRegions s.wr
      ((s.gpr .x0+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (1024*p.val+16*i.val)) 16) :
    WP isa firstKernel s fun t =>
      Keep [.x0,.x1,.x9,.x10,.x11,.x13,.x14] s t ∧ ProductConstants t ∧
      t.gpr .x0=s.gpr .x0+1024 ∧ t.gpr .x1=s.gpr .x1+3840 ∧
      t.gpr .x13=s.gpr .x13+1024 ∧ t.gpr .x14=s.gpr .x14+1024 ∧
      t.mem=firstPassMem s.mem (s.gpr .x0) (s.gpr .x13) (s.gpr .x14) 8 := by
  unfold firstKernel
  refine WP.seq (WP.mono (init_ok s) fun a ⟨ha,hm,hc,hq⟩ => ?_)
  rw [firstBlock_eq]
  refine WP.mono (firstLoop_ok ?_ ?_ hc hq ?_ ?_ ?_) fun t ⟨hk,hqt,h0,h1,h13,h14,hmem⟩ => ?_
  · simpa only [hm,ha.get .x1 (by decide)] using ht
  · simpa only [ha.get .x1 (by decide),ha.get .x0 (by decide)] using hd
  · simpa only [ha.rd,ha.wr,ha.get .x1 (by decide)] using hrt
  · simpa only [ha.rd,ha.wr,ha.get .x13 (by decide),ha.get .x14 (by decide)] using hr
  · simpa only [ha.wr,ha.get .x0 (by decide)] using hw
  · refine ⟨(ha.trans hk).mono,hqt,?_,?_,?_,?_,?_⟩
    · simpa only [ha.get .x0 (by decide)] using h0
    · simpa only [ha.get .x1 (by decide)] using h1
    · simpa only [ha.get .x13 (by decide)] using h13
    · simpa only [ha.get .x14 (by decide)] using h14
    · simpa only [hm,ha.get .x0 (by decide),ha.get .x13 (by decide),ha.get .x14 (by decide)] using hmem

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedKernelSplit.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired

/-- Only reassociate the measured blocks; no scheduling or arithmetic changes. -/
theorem checkKernel_wp {s : State} {Q : State→Prop}
    (h : WP isa (.seq firstKernel (.seq
      (.block (middleMoves++constants)) finalKernel)) s Q) :
    WP isa kernel s Q := by
  have he : kernel=
      .seq (.block init) (.seq
      (.loop (.block VG.Impl.MlDsa.AArch64.Optimized.PairedBase.firstBlock) (.nonzero .x .x11))
      (.seq (.block (middleMoves++constants)) finalKernel)) := by
    simp only [kernel,finalKernel,final_eq,init,middleMoves,
      VG.Impl.MlDsa.AArch64.Optimized.Paired.vc,List.append_assoc]
    rfl
  rw [he]
  exact WP.assoc h

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedKernelReady.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

/-- Buffer permissions at the internal kernel boundary, after argument remapping. -/
structure KernelAccess (s : State) : Prop where
  table : ∀off,off+16≤4096 → InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 off) 16
  common : ∀off,off+16≤1024 → InRegions (s.rd++s.wr) (s.gpr .x13+BitVec.ofNat 64 off) 16
  secret : ∀off,off+16≤2048 → InRegions (s.rd++s.wr) (s.gpr .x14+BitVec.ofNat 64 off) 16
  workRead : ∀off,off+16≤2176 → InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 off) 16
  workWrite : ∀off,off+16≤2048 → InRegions s.wr (s.gpr .x0+BitVec.ofNat 64 off) 16
  dataRead : ∀off,off+16≤2048 → InRegions (s.rd++s.wr) (s.gpr .x15+BitVec.ofNat 64 off) 16
  dataWrite : ∀off,off+16≤2048 → InRegions s.wr (s.gpr .x15+BitVec.ofNat 64 off) 16

structure Prepared (s u : State) : Prop where
  mem : u.mem=firstPassMem s.mem (s.gpr .x0) (s.gpr .x13) (s.gpr .x14) 8
  work : u.gpr .x2=s.gpr .x0
  data : u.gpr .x15=s.gpr .x15
  aux : u.gpr .x16=s.gpr .x16

/-- Exact first-pass setup for either final checker. -/
theorem firstKernel_access_ok {s : State} (ha : KernelAccess s)
    (ht : PairedTable.Words s.mem (s.gpr .x1))
    (hd : (⟨s.gpr .x1,4096⟩:Region).Disjoint ⟨s.gpr .x0,2048⟩) :
    WP isa firstKernel s fun t =>
      VG.Proof.MlKem.AArch64.Keep [.x0,.x1,.x9,.x10,.x11,.x13,.x14] s t ∧ ProductConstants t ∧
      t.gpr .x0=s.gpr .x0+1024 ∧ t.gpr .x1=s.gpr .x1+3840 ∧
      t.gpr .x13=s.gpr .x13+1024 ∧ t.gpr .x14=s.gpr .x14+1024 ∧
      t.mem=firstPassMem s.mem (s.gpr .x0) (s.gpr .x13) (s.gpr .x14) 8 :=
  firstKernel_ok ht hd ha.table
    (by
      intro u hu i
      constructor
      · rw [BitVec.add_assoc,←BitVec.ofNat_add]
        exact ha.common _ (by omega_using [hu])
      · intro p
        rw [BitVec.add_assoc,←BitVec.ofNat_add]
        exact ha.secret _ (by omega_using [hu]))
    (by
      intro u hu p i
      rw [BitVec.add_assoc,←BitVec.ofNat_add]
      exact ha.workWrite _ (by omega_using [hu]))

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/PairedProlog.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlKem.AArch64 (mov)
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)

def argumentMoves : List Instr :=
  [mov .x13 .x0,mov .x14 .x1,mov .x15 .x2,mov .x16 .x3,mov .x8 .x6,mov .x17 .x5,mov .x0 .x4]

structure Arguments (s t : State) : Prop where
  common : t.gpr .x13=s.gpr .x0
  secret : t.gpr .x14=s.gpr .x1
  data : t.gpr .x15=s.gpr .x2
  aux : t.gpr .x16=s.gpr .x3
  bound : t.gpr .x8=s.gpr .x6
  gamma : t.gpr .x17=s.gpr .x5
  work : t.gpr .x0=s.gpr .x4

theorem argumentMoves_ok (s : State) : WP isa (.block argumentMoves) s fun t =>
    ((Arguments s t ∧ t.mem=s.mem) ∧ Keep [.x0,.x8,.x13,.x14,.x15,.x16,.x17] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  unfold argumentMoves mov
  arun
  constructor <;> rfl

theorem tableAddress_ok (s : State) :
    WP isa (.block [.adrSym .x1 "VG_MLDSA_INV_PAIR"]) s fun t =>
      ((t.gpr .x1=s.syms "VG_MLDSA_INV_PAIR" ∧ t.mem=s.mem) ∧ Keep [.x1] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun [exec_adrSym]

theorem prolog_ok (s : State)
    (hw : ∀p∈extraSlots 2048,InRegions s.wr (s.gpr .x4+BitVec.ofNat 64 p.2) 16) :
    WP isa (.block pro) s fun t =>
      Keep [.x0,.x1,.x8,.x13,.x14,.x15,.x16,.x17] s t ∧ Arguments s t ∧
      t.gpr .x1=s.syms "VG_MLDSA_INV_PAIR" ∧ t.v=s.v ∧
      Saved t.mem (s.gpr .x4) s.v ∧
      Frame [⟨s.gpr .x4+BitVec.ofNat 64 2048,128⟩] s.mem t.mem := by
  change WP isa (.block ((argumentMoves++save)++[.adrSym .x1 "VG_MLDSA_INV_PAIR"])) s _
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.mono_syms (argumentMoves_ok s) fun a ⟨⟨⟨ha,hma⟩,hka⟩,hva⟩ hya => ?_
  have hwa : ∀p∈extraSlots 2048,InRegions a.wr (a.gpr .x0+BitVec.ofNat 64 p.2) 16 := by
    intro p hp
    rw [hka.wr,ha.work]
    exact hw p hp
  have hsave : WP isa (.block save) a fun b =>
      VG.Proof.MlKem.AArch64.VMem a b (writeSlice (extraSlots 2048) (a.gpr .x0) a.v a.mem) ∧
      Saved b.mem (a.gpr .x0) a.v ∧
      Frame [⟨a.gpr .x0+BitVec.ofNat 64 2048,128⟩] a.mem b.mem := by
    simpa only [List.append_nil] using (save_saved (rest := []) hwa fun b hb hs hf =>
      WP.block_nil_iff.mpr ⟨hb,hs,hf⟩)
  rw [WP.block_append_iff]
  refine WP.mono_syms hsave fun b ⟨hb,hs,hf⟩ hyb => ?_
  refine WP.mono (tableAddress_ok b) fun t ⟨⟨⟨ht,hmt⟩,hkt⟩,hvt⟩ => ?_
  have hmid : Keep [] a b := hb.keep
  have hall := (hka.trans hmid).trans hkt
  refine ⟨hall.mono,?_,?_,hvt.trans (hb.v.trans hva),?_,?_⟩
  · constructor
    · rw [hkt.get .x13 (by decide),hb.gpr,ha.common]
    · rw [hkt.get .x14 (by decide),hb.gpr,ha.secret]
    · rw [hkt.get .x15 (by decide),hb.gpr,ha.data]
    · rw [hkt.get .x16 (by decide),hb.gpr,ha.aux]
    · rw [hkt.get .x8 (by decide),hb.gpr,ha.bound]
    · rw [hkt.get .x17 (by decide),hb.gpr,ha.gamma]
    · rw [hkt.get .x0 (by decide),hb.gpr,ha.work]
  · exact ht.trans (congrFun (hyb.trans hya) _)
  · simpa only [hmt,ha.work,hva] using hs
  · simpa only [hmt,ha.work,hma] using hf

end VG.Proof.MlDsa.AArch64.Optimized.Paired
end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

structure EntryAccess (s : State) : Prop where
  table : ∀off,off+16≤4096 → InRegions (s.rd++s.wr) (s.syms "VG_MLDSA_INV_PAIR"+BitVec.ofNat 64 off) 16
  common : ∀off,off+16≤1024 → InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 off) 16
  secret : ∀off,off+16≤2048 → InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 off) 16
  workRead : ∀off,off+16≤2176 → InRegions (s.rd++s.wr) (s.gpr .x4+BitVec.ofNat 64 off) 16
  workWrite : ∀off,off+16≤2176 → InRegions s.wr (s.gpr .x4+BitVec.ofNat 64 off) 16
  dataRead : ∀off,off+16≤2048 → InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 off) 16
  dataWrite : ∀off,off+16≤2048 → InRegions s.wr (s.gpr .x2+BitVec.ofNat 64 off) 16

theorem EntryAccess.kernel {s t : State} (h : EntryAccess s) {rs : List Reg}
    (hk : Keep rs s t) (ha : Arguments s t)
    (ht : t.gpr .x1=s.syms "VG_MLDSA_INV_PAIR") : KernelAccess t := by
  constructor
  · simpa only [hk.rd,hk.wr,ht] using h.table
  · simpa only [hk.rd,hk.wr,ha.common] using h.common
  · simpa only [hk.rd,hk.wr,ha.secret] using h.secret
  · simpa only [hk.rd,hk.wr,ha.work] using h.workRead
  · intro off ho
    rw [hk.wr,ha.work]
    exact h.workWrite off (by omega_using [ho])
  · simpa only [hk.rd,hk.wr,ha.data] using h.dataRead
  · simpa only [hk.wr,ha.data] using h.dataWrite

theorem EntryAccess.save {s : State} (h : EntryAccess s) :
    ∀p∈extraSlots 2048,InRegions s.wr (s.gpr .x4+BitVec.ofNat 64 p.2) 16 := by
  intro p hp
  obtain ⟨i,rfl⟩ := (extraSlots_mem _ _).mp hp
  exact h.workWrite _ (by omega_using [])

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ### `MlDsa.AArch64.Optimized.ProductMemoryField`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.ProductMemoryBankField`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.ProductPassMemory`, which this module and modules that import it used -/

section

/-! ## From `ProductFive.lean` -/

@[expose] public section

/-! ## From `ProductPassMemory.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def productValues (m : Mem) (a b : Addr) (u : Nat) : Vector (BitVec 128) 8 :=
  Vector.ofFn fun j => ofVWords
    (centeredProduct (coeffAt m a (32*u+4*j.val)) (coeffAt m b (32*u+4*j.val)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+1)) (coeffAt m b (32*u+4*j.val+1)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+2)) (coeffAt m b (32*u+4*j.val+2)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+3)) (coeffAt m b (32*u+4*j.val+3)))

theorem productValues_word (m : Mem) (a b : Addr) (u : Nat) (j : Fin 8) {e : Nat} (he : e<4) :
    vword (productValues m a b u)[j.val] e=
      centeredProduct (coeffAt m a (32*u+4*j.val+e)) (coeffAt m b (32*u+4*j.val+e)) := by
  simp only [productValues,Vector.getElem_ofFn]
  rw [VG.Proof.MlKem.AArch64.vword_ofVWords _ _ _ _ he]
  have h : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega_using [he]
  rcases h with rfl | rfl | rfl | rfl <;> rfl

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem productValues_bound {m : Mem} {a b : Addr} {f g : Poly}
    (hf : LazyPolyIs m a f) (hg : LazyPolyIs m b g) {u : Nat} (hu : u<8) :
    BankBound (productValues m a b u) 8380417 := by
  intro j e he
  rw [productValues_word _ _ _ _ _ he]
  have hi : 32*u+4*j.val+e<n := by change 32*u+4*j.val+e<256; omega_using [hu, he]
  have h := centeredProduct_bounds _ _ (hf.bound _ hi) (hg.bound _ hi)
  change -8380417≤_ ∧ _≤8380417
  change -8380417≤_ ∧ _<8380417 at h
  omega_using [h]

theorem productValues_field {m : Mem} {a b : Addr} {f g : Poly}
    (hf : LazyPolyIs m a f) (hg : LazyPolyIs m b g) {u : Nat} (hu : u<8) :
    InnerBankField u (productValues m a b u) (Representation.product true f g) := by
  intro j e he
  rw [productValues_word _ _ _ _ _ he]
  have hi : 32*u+4*j.val+e<n := by change 32*u+4*j.val+e<256; omega_using [hu, he]
  have hs := centeredProduct_scaled _ _ (hf.bound _ hi) (hg.bound _ hi)
  rw [← signedPolyAt_get _ _ hi,← signedPolyAt_get _ _ hi,hf.value,hg.value] at hs
  have hc : ofInt 4294967296 * montgomeryRInv = 1 := by decide +kernel
  have hv := congrArg (fun x : Zq => x * montgomeryRInv) hs
  rw [Fin.mul_assoc,hc,Fin.mul_one] at hv
  change _ = (Montgomery.scale montgomeryRInv (multiplyNTT f g))[32*u+4*j.val+e]!
  rw [Montgomery.scale_get,mul_get _ _ hi]
  exact hv

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

/-! ## From `ProductMemoryValues.lean` -/

@[expose] public section

/-! ## From `ProductMemoryField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem local_coordinate (w : Poly) {k : Nat} (hk : k<n) :
    (InverseTraversal.run InverseTraversal.localSchedule w)[k]! =
      (InverseTraversal.run (InverseTraversal.localSlice (k/32)) w)[k]! := by
  exact InverseTraversal.prefix_selected InverseTraversal.localSlice (fun k => k/32) 8
    (fun u hu => InverseTraversal.local_supported ⟨u,hu⟩) w hk (by change k<256 at hk; omega_using [hk])

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

end

/-! ## From `RawInverseField.lean` -/

@[expose] public section

/-! ## From `InverseRawBankField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- Omitting the final correction retains the exact field result in the
strict signed Barrett interval. -/
theorem rawFinalValues_field (v : Vector (BitVec 128) 8) (w : Poly)
    {u : Nat} (hu : u<8) (hv : BankBound v 268173344) (hf : BankField u v w)
    (i : Fin 8) {e : Nat} (he : e<4) :
    -8380417<(vword (rawFinalValues v)[i.val] e).toInt ∧
      (vword (rawFinalValues v)[i.val] e).toInt<2*8380417 ∧
      ofInt (vword (rawFinalValues v)[i.val] e).toInt=
        (InverseTraversal.run (InverseTraversal.stridedSlice u) w)[4*u+32*i.val+e]! * 16382 := by
  have hp := runValues_final_six 0 6 (by decide) v w hu
    ((stageBound_zero v 268173344).mpr hv) hf
  have hl := foldedStage_field _ _ hu hp.1 hp.2 i he
  rw [rawFinalValues,runValues_split_last]
  refine ⟨hl.1,hl.2.1,?_⟩
  simpa only [← InverseTraversal.run_append,stridedOps_eq hu,
    InverseTraversal.stridedLoc,show 32*i.val+4*u+e=4*u+32*i.val+e by omega_using [],
    show ofInt (16382 : Int)=(16382 : Zq) by decide +kernel] using hl.2.2

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ## From `ProductMemoryCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem lazyReduced_is {m : Mem} {p : Addr} (h : LazyReduced m p) :
    LazyPolyIs m p (signedPolyAt m p) := ⟨h,rfl⟩

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ### `MlDsa.AArch64.Optimized.PairedCheckSlot`, which this module and modules that import it used -/

section

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/PairedCheckOutput.lean`, which only this module imported.
section

/-! ## From `PairedCheckRead.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

/-- A check sequence preserves any untouched vector, independently of flags. -/
theorem checkRun_read_other (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (js : List (Fin 2 × Fin 8)) (a : Addr)
    (hs : ∀i∈js,Mem.Sep a 16 (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16) :
    (checkRun v out aux c d js).mem.read a 16=d.mem.read a 16 := by
  induction js generalizing d with
  | nil => rfl
  | cons i js ih =>
    change (checkRun v out aux c (checkStep ((v i.1)[i.2.val])
      (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val))
      (aux+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) c d) js).mem.read a 16=_
    rw [ih _ (fun j hj => hs j (List.mem_cons_of_mem _ hj))]
    exact Mem.read_write_sep (hs i (by simp)) (by decide)

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedCheckOutput.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response (laneVector reduceWord hintWord)

def checkOutput (raw low high : BitVec 128) (c : CheckConstants) : BitVec 128 :=
  laneVector fun e => hintWord (vword c.gamma e) (reduceWord (vword raw e)+vword low e) (vword high e)

theorem checkStep_read_self (raw : BitVec 128) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) :
    (checkStep raw out aux c d).mem.read out 16=
      checkOutput raw (d.mem.read out 16) (d.mem.read aux 16) c := by
  have hm : (checkStep raw out aux c d).mem =
      d.mem.write out 16 (checkOutput raw (d.mem.read out 16) (d.mem.read aux 16) c) := rfl
  rw [hm]
  exact Mem.readW_writeW_self d.mem out 16
    (checkOutput raw (d.mem.read out 16) (d.mem.read aux 16) c) (by decide)

/-- Once a vector is checked, the remaining distinct checks preserve its output. -/
theorem checkRun_head_output (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (i : Fin 2 × Fin 8) (js : List (Fin 2 × Fin 8))
    (hs : ∀j∈js,Mem.Sep (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16
      (out+BitVec.ofNat 64 (1024*j.1.val+128*j.2.val)) 16) :
    (checkRun v out aux c d (i::js)).mem.read (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16=
      checkOutput ((v i.1)[i.2.val])
        (d.mem.read (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16)
        (d.mem.read (aux+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16) c := by
  rw [checkRun,checkRun_read_other _ _ _ _ _ _ _ hs,checkStep_read_self]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end
end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

def checkAddr (base : Addr) (i : Fin 2 × Fin 8) : Addr :=
  base+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)

theorem checkAddr_sep (base : Addr) {i j : Fin 2 × Fin 8} (hne : j≠i) :
    Mem.Sep (checkAddr base i) 16 (checkAddr base j) 16 := by
  have hd : j.1.val≠i.1.val ∨ j.2.val≠i.2.val := by
    by_contra h
    simp only [not_or,Classical.not_not] at h
    exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  exact Offset.sep base (by omega_using [hd]) (by omega_using []) (by omega_using [])

/-- Every checked vector has exactly its prescribed output, using its original
inputs; arbitrary earlier and later disjoint stores cannot alter the result. -/
theorem checkRun_read_slot (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (js : List (Fin 2 × Fin 8)) (i : Fin 2 × Fin 8)
    (hi : i∈js) (hn : js.Nodup)
    (hs : ∀j∈js,j≠i → Mem.Sep (checkAddr out i) 16 (checkAddr out j) 16)
    (ha : ∀j∈js,Mem.Sep (checkAddr aux i) 16 (checkAddr out j) 16) :
    (checkRun v out aux c d js).mem.read (checkAddr out i) 16=
      checkOutput ((v i.1)[i.2.val]) (d.mem.read (checkAddr out i) 16)
        (d.mem.read (checkAddr aux i) 16) c := by
  induction js generalizing d with
  | nil => simp at hi
  | cons j js ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases he : j=i
    · subst j
      exact checkRun_head_output v out aux c d i js
        (fun j hj => hs j (List.mem_cons_of_mem _ hj) (by intro he; subst j; exact hn'.1 hj))
    · have hit : i∈js := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      simp only [checkRun]
      rw [ih _ hit hn'.2 (fun k hk => hs k (List.mem_cons_of_mem _ hk))
        (fun k hk => ha k (List.mem_cons_of_mem _ hk))]
      have ho : (checkStep ((v j.1)[j.2.val]) (checkAddr out j) (checkAddr aux j) c d).mem.read
          (checkAddr out i) 16=d.mem.read (checkAddr out i) 16 :=
        Mem.read_write_sep (hs j (by simp) he) (by decide)
      have haux : (checkStep ((v j.1)[j.2.val]) (checkAddr out j) (checkAddr aux j) c d).mem.read
          (checkAddr aux i) 16=d.mem.read (checkAddr aux i) 16 :=
        Mem.read_write_sep (ha j (by simp)) (by decide)
      simp only [checkAddr] at ho haux ⊢
      rw [ho,haux]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.PairedResponseContract`, which this module and modules that import it used -/

section

/-! ### `MlDsa.ResponseHintContract`, which this module and modules that import it used -/

section

/-!
# ML-DSA: the contract of the response hint and its norm

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- Reconstruct the field coefficient represented by its signed low part and high part. -/
def responseHintBase (m : Mem) (low high : Addr) (g i : Nat) : Zq :=
  ofInt ((coeffAt m low i).toInt+2*(g:Int)*(coeffAt m high i).toNat)

/-- Inputs are an exact decomposition, including the special high-zero boundary. -/
def ResponseDecomposed (m : Mem) (low high : Addr) (g : Nat) : Prop :=
  ∀i<n,(coeffAt m low i).toInt=lowBits g (responseHintBase m low high g i) ∧
    (coeffAt m high i).toNat=(highBits g (responseHintBase m low high g i)).toNat

end VG.Proof.MlDsa

end

end

/-!
# ML-DSA: the contract of the paired response checks

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- Polynomial j in a contiguous pair. -/
def pairPolyPtr (p : Addr) (j : Nat) : Addr := p+BitVec.ofNat 64 (1024*j)

/-- Compose the existing NTT product and inverse-transform specifications. -/
def pairedProduct (m : Mem) (challenge secret : Addr) (j : Nat) : Poly :=
  nttInv (multiplyNTT (signedPolyAt m challenge) (signedPolyAt m (pairPolyPtr secret j)))

def pairedProductsReduced (m : Mem) (challenge secret : Addr) : Prop :=
  LazyReduced m challenge ∧ ∀j<2,LazyReduced m (pairPolyPtr secret j)

def pairedHintSig : Sig where
  params := [("challenge",.array false .u32 256),("secret",.array false .u32 512),
    ("low",.array true .u32 512),("high",.array false .u32 512),
    ("work",.array true .u64 272),("gamma2",.int .u32 true),("bound",.int .u32 false)]
  ret := some .u64

def pairedHintPoly (m : Mem) (c secret low high : Addr) (g j : Nat) : Vector Bool n :=
  Vector.ofFn fun i =>
    let ct := (pairedProduct m c secret j)[i.val]!
    makeHint g (-ct) (responseHintBase m (pairPolyPtr low j) (pairPolyPtr high j) g i.val+ct)

/-- Return the total hint count in low32 and strict norm success in high32.
All 512 hints are exact on both acceptance and rejection. -/
def pairedHintContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  pairedHintSig.contract A
    (pre := fun c secret low high _work gamma2 bound m =>
      pairedProductsReduced m c secret ∧ gamma2.toNat∈gamma2s ∧ bound=gamma2 ∧
      ∀j<2,ResponseDecomposed m (pairPolyPtr low j) (pairPolyPtr high j) gamma2.toNat)
    (post := fun c secret low high _work gamma2 _bound m m' r =>
      let hints := (List.range 2).map fun j => pairedHintPoly m c secret low high gamma2.toNat j
      HintIs m' low 2 hints ∧
      r=BitVec.ofNat 64 (hintOnes hints+
        if normRq ((List.range 2).map fun j => pairedProduct m c secret j)<gamma2.toNat then 4294967296 else 0))
    (writeArgs := true) (stack := stack)

end VG.Proof.MlDsa

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedCheckFlags`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response

def checkMask (raw : BitVec 128) (c : CheckConstants) (e : Nat) : BitVec 32 :=
  normMask (reduceWord (vword raw e))
    (vword c.lower e) (vword c.width e)

theorem checkStep_flag (raw : BitVec 128) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) {e : Nat} (he : e<4) :
    vword (checkStep raw out aux c d).flags e=
      vword d.flags e ||| checkMask raw c e := by
  simp only [checkStep,checkMask,laneVector_word _ he]

theorem checkStep_flag_zero (raw : BitVec 128) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) {e : Nat} (he : e<4) :
    vword (checkStep raw out aux c d).flags e=0 ↔
      vword d.flags e=0 ∧ checkMask raw c e=0 := by
  rw [checkStep_flag _ _ _ _ _ he]
  exact BitVec.or_eq_zero_iff

/-- Acceptance of a distinct-vector check sequence is exactly acceptance
of every original coefficient check and the incoming accumulator. -/
theorem checkRun_flag_zero_iff (v : Values) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) (js : List (Fin 2 × Fin 8))
    {e : Nat} (he : e<4) :
    vword (checkRun v out aux c d js).flags e=0 ↔
      vword d.flags e=0 ∧ ∀i∈js,
        checkMask ((v i.1)[i.2.val]) c e=0 := by
  induction js generalizing d with
  | nil => simp only [checkRun,List.not_mem_nil,false_implies,implies_true,and_true]
  | cons i js ih =>
    rw [checkRun,ih,checkStep_flag_zero _ _ _ _ _ he]
    simp only [List.mem_cons,forall_eq_or_imp,and_assoc]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedRawField`, which this module and modules that import it used -/

section

/-! ## From `PairedProductBankField.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- Each paired input bank is exactly the previously verified product bank. -/
theorem valuesAt_productValues (m : Mem) (a b : Addr) (u : Nat) (poly : Fin 2) :
    valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) poly =
      Inverse.productValues m a (b+BitVec.ofNat 64 (1024*poly.val)) u := by
  apply Vector.ext
  intro j hj
  apply vec_ext
  intro e he
  exact (valuesAt_coeff m a b u poly ⟨j,hj⟩ he).trans
    (Inverse.productValues_word m a (b+BitVec.ofNat 64 (1024*poly.val)) u ⟨j,hj⟩ he).symm

/-- The paired five-layer transform preserves the exact field meaning and
its signed 32q bound for either polynomial. -/
theorem fiveValues_field {m : Mem} {a b : Addr} {u : Nat} {poly : Fin 2} {f g : Poly}
    (hu : u<8) (hf : LazyPolyIs m a f)
    (hg : LazyPolyIs m (b+BitVec.ofNat 64 (1024*poly.val)) g) :
    Inverse.BankBound (Inverse.fiveValues u
      (valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) poly)) 268173344 ∧
    InnerBankField u (Inverse.fiveValues u
      (valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) poly))
      (InverseTraversal.run (InverseTraversal.localSlice u) (Representation.product true f g)) := by
  rw [valuesAt_productValues]
  exact Inverse.fiveValues_field _ _ hu (Inverse.productValues_bound hf hg hu)
    (Inverse.productValues_field hf hg hu)

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedFinalBankField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The strided final-pass bank contains the complete first-five-layer field
result, with the signed range needed by the remaining inverse layers. -/
theorem firstPass_finalBank_field {m : Mem} {p a b : Addr} {u : Nat} (hu : u<8)
    (ha : (⟨a,1024⟩ : Region).Disjoint ⟨p,2048⟩)
    (hb : (⟨b,2048⟩ : Region).Disjoint ⟨p,2048⟩) (poly : Fin 2) {f g : Poly}
    (hf : LazyPolyIs m a f) (hg : LazyPolyIs m (b+BitVec.ofNat 64 (1024*poly.val)) g) :
    Inverse.BankBound (readPair (firstPassMem m p a b 8) (p+BitVec.ofNat 64 (16*u)) 128 poly) 268173344 ∧
    ∀j : Fin 8, ∀e<4,
      ofInt (vword ((readPair (firstPassMem m p a b 8) (p+BitVec.ofNat 64 (16*u)) 128 poly)[j.val]) e).toInt =
      (InverseTraversal.run InverseTraversal.localSchedule (Representation.product true f g))[32*j.val+4*u+e]! := by
  rw [firstPass_finalBank hu ha hb poly]
  constructor
  · intro j e he
    simp only [Vector.getElem_ofFn]
    exact (fiveValues_field j.isLt hf hg).1 ⟨u,hu⟩ e he
  · intro j e he
    simp only [Vector.getElem_ofFn]
    have hv := (fiveValues_field j.isLt hf hg).2 ⟨u,hu⟩ e he
    have hi : 32*j.val+4*u+e<n := by change 32*j.val+4*u+e<256; omega_using [hu, he]
    rw [Inverse.local_coordinate _ hi]
    have hd : (32*j.val+4*u+e)/32=j.val := by omega_using [hu, he]
    rw [hd]
    exact hv

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedRawField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The complete paired transform yields the ordinary inverse pointwise
product in the strict signed interval expected by the fused checks. -/
theorem rawFinal_field {m : Mem} {p a b : Addr} {u : Nat} (hu : u<8)
    (ha : (⟨a,1024⟩ : Region).Disjoint ⟨p,2048⟩)
    (hb : (⟨b,2048⟩ : Region).Disjoint ⟨p,2048⟩) (poly : Fin 2) {f g : Poly}
    (hf : LazyPolyIs m a f) (hg : LazyPolyIs m (b+BitVec.ofNat 64 (1024*poly.val)) g)
    (i : Fin 8) {e : Nat} (he : e<4) :
    let v := Inverse.rawFinalValues (readPair (firstPassMem m p a b 8) (p+BitVec.ofNat 64 (16*u)) 128 poly);
    -8380417<(vword v[i.val] e).toInt ∧ (vword v[i.val] e).toInt<2*8380417 ∧
      ofInt (vword v[i.val] e).toInt=(nttInv (multiplyNTT f g))[4*u+32*i.val+e]! := by
  dsimp only
  have hbank := firstPass_finalBank_field hu ha hb poly hf hg
  have hv := Inverse.rawFinalValues_field _
    (InverseTraversal.run InverseTraversal.localSchedule (Representation.product true f g)) hu hbank.1
    (fun j e he => by simpa only [Traversal.loc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hbank.2 j e he) i he
  refine ⟨hv.1,hv.2.1,hv.2.2.trans ?_⟩
  have hk : 4*u+32*i.val+e<n := by change 4*u+32*i.val+e<256; omega_using [hu, he]
  have hu' : (4*u+32*i.val+e)%32/4=u := by omega_using [hu, he]
  have hcoord := InverseTraversal.strided_coordinate
    (InverseTraversal.run InverseTraversal.localSchedule (Representation.product true f g)) hk
  rw [hu'] at hcoord
  rw [←hcoord,←map_mul_get _ _ hk,InverseTraversal.traversal_montgomery]
  change (Representation.inverse true (Representation.product true f g))[_]! = _
  rw [Representation.inverse_product]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedMaskInvariant`, which this module and modules that import it used -/

section

/-! ## From `PairedFinishSemantic.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response

def FlagMasks (v : BitVec 128) : Prop := ∀e<4,vword v e=0 ∨ vword v e= -1

theorem flag_lanes_zero (v : BitVec 128) :
    (∀e<4,vword v e=0) ↔ vword v 0=0 ∧ vword v 1=0 ∧ vword v 2=0 ∧ vword v 3=0 := by
  constructor
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩
  · rintro ⟨h0,h1,h2,h3⟩ e he
    rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl <;>
      with_reducible assumption

/-- Exact success-bit reduction for the four SIMD rejection-mask lanes. -/
theorem finishValue_accept (v : BitVec 128) (hv : FlagMasks v) :
    finishValue v= @ite _ (∀e<4,vword v e=0) (Classical.propDecidable _) 1 0 := by
  rw [flag_lanes_zero,finishValue]
  rcases hv 0 (by decide) with h0 | h0 <;>
    rcases hv 1 (by decide) with h1 | h1 <;>
    rcases hv 2 (by decide) with h2 | h2 <;>
    rcases hv 3 (by decide) with h3 | h3 <;>
    rw [h0,h1,h2,h3] <;> simp

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedMaskInvariant.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response

theorem mask_or_closed {a b : BitVec 32} (ha : a=0 ∨ a= -1) (hb : b=0 ∨ b= -1) :
    a|||b=0 ∨ a|||b= -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem normMask_closed (x lo width : BitVec 32) : normMask x lo width=0 ∨ normMask x lo width= -1 := by
  unfold normMask
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem checkStep_masks (raw : BitVec 128) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (hd : FlagMasks d.flags) : FlagMasks (checkStep raw out aux c d).flags := by
  intro e he
  rw [checkStep_flag _ _ _ _ _ he]
  exact mask_or_closed (hd e he) (normMask_closed _ _ _)

theorem checkRun_masks (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (js : List (Fin 2 × Fin 8)) (hd : FlagMasks d.flags) :
    FlagMasks (checkRun v out aux c d js).flags := by
  induction js generalizing d with
  | nil => exact hd
  | cons i js ih => exact ih _ (checkStep_masks _ _ _ _ _ hd)

theorem finalPass_masks (work out aux : Addr) (c : CheckConstants)
    (d : CheckData) (n : Nat) (hd : FlagMasks d.flags) :
    FlagMasks (finalPassData work out aux c d n).flags := by
  induction n with
  | zero => exact hd
  | succ n ih => exact checkRun_masks _ _ _ _ _ _ ih

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedSatMemory`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Paired

def pairedSatMem : Mem := constMem 65536 expandedWords

theorem pairedSat_held : ∀i<512,pairedSatMem.readW (65536+BitVec.ofNat 64 (8*i)) 64=expandedWords.getD i 0 := by
  intro i hi
  exact constMem_held 65536 expandedWords (by rw [PairedTable.expandedWords_length]; decide)
    i (by rw [PairedTable.expandedWords_length]; exact hi)

theorem pairedSat_coeff_zero {p : Nat} (hp : p≤32768) {i : Nat} (hi : i<n) :
    coeffAt pairedSatMem (BitVec.ofNat 64 p) i=0 := by
  simp only [pairedSatMem,coeffAt,Mem.readW,BitVec.setWidth_eq]
  rw [Mem.read_eq_of_bytes (v := (0#32)) ?_]
  · rfl
  · intro j hj
    have ha : ¬ ((BitVec.ofNat 64 p+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)-65536).toNat<8*expandedWords.length := by
      rw [PairedTable.expandedWords_length]
      have hi' : i<256 := hi
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,
        show (65536:BitVec 64).toNat=65536 by decide]
      omega_using [hp, hj, hi']
    simp only [constMem,ha,ite_false]
    simp

theorem pairedSat_lazy {p : Nat} (hp : p≤32768) : LazyReduced pairedSatMem (BitVec.ofNat 64 p) := by
  intro i hi
  rw [pairedSat_coeff_zero hp hi]
  decide

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedSpecFrame`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa

theorem lazyReduced_frame {rs : List Region} {m m' : Mem} {p : Addr}
    (hf : Frame rs m m') (hd : ∀r∈rs,(⟨p,1024⟩:Region).Disjoint r)
    (hp : LazyReduced m p) : LazyReduced m' p := by
  intro i hi
  rw [VG.Proof.MlDsa.Verify.coeffAt_congr (VG.Proof.MlKem.bytes_frame hf hd (by decide)) hi]
  exact hp i hi

theorem pairedProduct_frame {rs : List Region} {m m' : Mem} {challenge secret : Addr}
    (hf : Frame rs m m')
    (hc : ∀r∈rs,(⟨challenge,1024⟩:Region).Disjoint r)
    (hs : ∀r∈rs,(⟨secret,2048⟩:Region).Disjoint r) {j : Nat} (hj : j<2) :
    pairedProduct m' challenge secret j=pairedProduct m challenge secret j := by
  have hp : ∀r∈rs,(⟨pairPolyPtr secret j,1024⟩:Region).Disjoint r := by
    intro r hr
    exact (hs r hr).sub_left (Offset.sub_base secret (by omega_using [hj]))
  rw [pairedProduct,signedPolyAt_congr fun i hi => VG.Proof.MlDsa.Arith.coeffAt_frame hf hc hi,
    signedPolyAt_congr fun i hi => VG.Proof.MlDsa.Arith.coeffAt_frame hf hp hi]
  rfl

theorem pairedProductsReduced_frame {rs : List Region} {m m' : Mem} {challenge secret : Addr}
    (hf : Frame rs m m')
    (hc : ∀r∈rs,(⟨challenge,1024⟩:Region).Disjoint r)
    (hs : ∀r∈rs,(⟨secret,2048⟩:Region).Disjoint r)
    (hp : pairedProductsReduced m challenge secret) : pairedProductsReduced m' challenge secret := by
  refine ⟨lazyReduced_frame hf hc hp.1,?_⟩
  intro j hj
  apply lazyReduced_frame hf _ (hp.2 j hj)
  intro r hr
  exact (hs r hr).sub_left (Offset.sub_base secret (by omega_using [hj]))

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedSpecPre`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Paired

theorem pairedConsts_eq : pairedConsts=[("VG_MLDSA_INV_PAIR",expandedWords)] := rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedAbi`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedEntry`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedKernel`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)

def kernelRegs : List Reg := [.x0,.x1,.x2,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16]

theorem checkKernel_ok {s₀ s : State}
    {gr : List Reg} {vr : List VReg}
    (hf : CallFrame gr vr s₀ s) (hs : Saved s.mem (s.gpr .x0) s₀.v)
    (ha : KernelAccess s) (ht : PairedTable.Words s.mem (s.gpr .x1))
    (hdw : (⟨s.gpr .x1,4096⟩:Region).Disjoint ⟨s.gpr .x0,2048⟩)
    (hdd : (⟨s.gpr .x1,4096⟩:Region).Disjoint ⟨s.gpr .x15,2048⟩)
    (hsd : (⟨s.gpr .x0+BitVec.ofNat 64 2048,128⟩:Region).Disjoint ⟨s.gpr .x15,2048⟩)
    (haux : ∀off,off+16≤2048 → InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 off) 16) :
    WP isa kernel s fun t =>
      ∃u,Prepared s u ∧ CheckSetup s u ∧
        Keep (gr++kernelRegs) s₀ t ∧
        let d := finalPassData (s.gpr .x0) (s.gpr .x15) (s.gpr .x16) (constantsAt u) (dataAt u) 8
        t.mem=d.mem ∧ t.gpr .x0=Response.hintFinishValue d.count d.flags := by
  apply checkKernel_wp
  refine WP.seq (WP.mono (firstKernel_access_ok ha ht hdw) fun b ⟨hb,hq,h0,h1,_,_,hm⟩ => ?_)
  have hq' : ∀e<4,vword (b.v .v31) e=8380417#32 := by
    intro e he
    rw [hq.qv]
    exact HighPack.repeatedWord_lane 8380417 he
  refine WP.seq (WP.mono (checkMiddle_ok b hq') fun u ⟨hu,hum,hu0,hu2,hu12,hc⟩ => ?_)
  have huf := ((hf.trans (CallFrame.ofKeepWide hb)).trans hu)
  have hu2' : u.gpr .x2=s.gpr .x0 := by rw [hu2,h0]; bv_omega_arith
  have hu1 : u.gpr .x1=s.gpr .x1+BitVec.ofNat 64 3840 := by
    rw [hu.gpr .x1 (by decide),h1]
    rfl
  have hu15 : u.gpr .x15=s.gpr .x15 :=
    (hu.gpr .x15 (by decide)).trans (hb.get .x15 (by decide))
  have hu16 : u.gpr .x16=s.gpr .x16 :=
    (hu.gpr .x16 (by decide)).trans (hb.get .x16 (by decide))
  have huframe : Frame [⟨s.gpr .x0,2048⟩] s.mem u.mem := by
    rw [hum,hm]; exact firstPass_frame (by decide)
  have htu : PairedTable.Words u.mem (s.gpr .x1) :=
    tableWords_frame ht huframe (by simpa only [List.mem_singleton,forall_eq] using hdw)
  have hsu : Saved u.mem (s.gpr .x0) s₀.v := hs.workFrame huframe
  have hac : CheckSetup s u := by
    refine ⟨hc.ready,hc.flags,hc.count,?_,?_,?_⟩
    · simpa only [hb.get .x17 (by decide)] using hc.gamma
    · simpa only [hb.get .x8 (by decide)] using hc.lower
    · simpa only [hb.get .x8 (by decide)] using hc.width
  refine WP.mono (finalKernel_ok huf hsu hu2' ?_ ?_ htu ?_ hu1 hu12 hc.ready ?_ ?_ ?_)
    fun t ⟨hkeep,htm,htv⟩ => ?_
  · simpa only [hu15] using hsd
  · intro p hp
    simp only [hu.rd,hu.wr,hb.rd,hb.wr,BitVec.add_assoc,←BitVec.ofNat_add]
    apply ha.workRead
    obtain ⟨i,rfl⟩ := (extraSlots_mem _ _).mp hp
    omega_using []
  · simpa only [hu15] using hdd
  · simpa only [hu.rd,hu.wr,hb.rd,hb.wr] using ha.table
  · intro i hi p j
    simp only [hu.rd,hu.wr,hb.rd,hb.wr,hu2',BitVec.add_assoc,←BitVec.ofNat_add]
    exact ha.workRead _ (by omega_using [hi])
  · intro i hi p j
    simp only [hu.rd,hu.wr,hb.rd,hb.wr,hu15,hu16,BitVec.add_assoc,←BitVec.ofNat_add]
    exact ⟨ha.dataRead _ (by omega_using [hi]),haux _ (by omega_using [hi]),ha.dataWrite _ (by omega_using [hi])⟩
  · refine ⟨u,⟨hum.trans hm,hu2',hu15,hu16⟩,hac,?_,?_,?_⟩
    · refine hkeep.mono ?_
      intro r hr
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,middleRegs,finalGprs,
        kernelRegs] at hr ⊢
      grind
    · simpa only [hu15,hu16] using htm
    · simpa only [hu15,hu16] using htv

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)

def entryRegs : List Reg := [.x0,.x1,.x2,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

/-- Whole entry, including argument remapping, saved vectors, all inverse
and response iterations, combined result, and ABI restoration. -/
theorem pairCode_ok {s : State}
    (ha : EntryAccess s) (ht : PairedTable.Words s.mem (s.syms "VG_MLDSA_INV_PAIR"))
    (hdw : (⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩:Region).Disjoint ⟨s.gpr .x4,2048⟩)
    (hds : (⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩:Region).Disjoint ⟨s.gpr .x4+BitVec.ofNat 64 2048,128⟩)
    (hdd : (⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩:Region).Disjoint ⟨s.gpr .x2,2048⟩)
    (hsd : (⟨s.gpr .x4+BitVec.ofNat 64 2048,128⟩:Region).Disjoint ⟨s.gpr .x2,2048⟩)
    (haux : ∀off,off+16≤2048 → InRegions (s.rd++s.wr) (s.gpr .x3+BitVec.ofNat 64 off) 16) :
    WP isa code s fun t =>
      ∃a u,Arguments s a ∧ Frame [⟨s.gpr .x4+BitVec.ofNat 64 2048,128⟩] s.mem a.mem ∧
        Prepared a u ∧ CheckSetup a u ∧ Keep entryRegs s t ∧
        let d := finalPassData (s.gpr .x4) (s.gpr .x2) (s.gpr .x3) (constantsAt u) (dataAt u) 8
        t.mem=d.mem ∧ t.gpr .x0=Response.hintFinishValue d.count d.flags := by
  refine WP.seq (WP.mono (prolog_ok s ha.save) fun a ⟨hk,args,hta,_,hs,hframe⟩ => ?_)
  have ht' : PairedTable.Words a.mem (a.gpr .x1) := by
    rw [hta]
    exact tableWords_frame ht hframe (by simpa only [List.mem_singleton,forall_eq] using hds)
  have hs' : Saved a.mem (a.gpr .x0) s.v := by rw [args.work]; exact hs
  refine WP.mono (checkKernel_ok (CallFrame.ofKeepWide hk) hs' (ha.kernel hk args hta)
    ht' ?_ ?_ ?_ ?_) fun t ⟨u,hu,hc,hkt,hm,hv⟩ => ?_
  · simpa only [hta,args.work] using hdw
  · simpa only [hta,args.data] using hdd
  · simpa only [args.work,args.data] using hsd
  · simpa only [hk.rd,hk.wr,args.aux] using haux
  · refine ⟨a,u,args,hframe,hu,hc,hkt.mono (by decide),?_,?_⟩
    · simpa only [args.work,args.data,args.aux] using hm
    · simpa only [args.work,args.data,args.aux] using hv

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

theorem entryKeep_abi {s t : State} (h : Keep entryRegs s t) : abiPreserved s t := by
  refine ⟨?_,h.sp,h.vcs⟩
  intro r hr
  apply h.gpr r
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedLowKernel`, which only this module used -/

section

/-! ## `PairedLowKernel` -/

@[expose] public section

/-! ## `PairedLowAccess` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Paired

private theorem accessRegion {p : Addr} {len : Nat} {rs : List Region}
    (h : (⟨p,len⟩:Region)∈rs) {off : Nat} (ho : off+16≤len) (hl : len<2^64) :
    InRegions rs (p+BitVec.ofNat 64 off) 16 :=
  ⟨_,h,Offset.contains_base p ho (by omega_arith)⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

/-! ## `PairedLowAllFields` -/

@[expose] public section

/-! ## `PairedLowEntryState` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlKem.AArch64 (Keep)

theorem bound_sub_one (w : BitVec 32) (hw : 1≤w.toNat) :
    w-1=BitVec.ofNat 32 (w.toNat-1) := by
  have h := BitVec.ofNat_sub_ofNat_of_le (w:=32) w.toNat 1 (by decide) hw
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.ofNat_eq_ofNat] using h

theorem bound_width (w : BitVec 32) (hw : 1≤w.toNat) :
    w+(w-1)=BitVec.ofNat 32 (2*w.toNat-1) := by
  rw [bound_sub_one w hw]
  have he : w=BitVec.ofNat 32 w.toNat := by simp
  conv => lhs; lhs; rw [he]
  rw [←BitVec.ofNat_add]
  congr 1
  omega_using []

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end
