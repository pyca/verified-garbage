module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedSaved
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFinalMemory
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFirstLoop
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedTableMemory
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlKem.Arith
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseInit
import VerifiedGarbage.Proof.Framework.Block
import Mathlib.Data.Fintype.Basic
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Taint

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

