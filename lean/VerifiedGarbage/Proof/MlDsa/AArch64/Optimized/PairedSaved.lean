module

public import Aesop.BuiltinRules
public import Mathlib.Tactic.SetNotationForOrder
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Paired
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackMath
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseFinalSlice
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Loads
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFirstMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedStageRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseAdd
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFinish
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFrame
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseHintVec
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowWord
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseVec
public import VerifiedGarbage.TCB.AArch64.Isa
import Batteries.Data.List.Lemmas
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Batch
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductLoad
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.MlKem.Arith
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-! ### `MlDsa.AArch64.Optimized.PairedFinalArithmetic`, which only this module used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedScaleBank`, which only this module used -/

section

/-! ## From `PairedScale.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)
open VG.Impl.MlDsa.AArch64.Optimized.PairedBase

def scalePairs (j : Fin 4) : List (VReg × VReg) := [(vr j.val,.v24),(vr (8+j.val),.v25)]
def scaleStep (j : Fin 4) : List Instr :=
  (scalePairs j).map (fun p => Instr.vop (.sqdmulh p.2 p.1 .v29)) ++
  ((scalePairs j).map Prod.fst).map (fun d => Instr.vop (.mul d d .v28)) ++
  (scalePairs j).map (fun p => Instr.vop (.mls p.1 p.2 .v31))

theorem scale_shape (j : Fin 4) :
    ((scalePairs j).map Prod.fst).Nodup ∧ ((scalePairs j).map Prod.snd).Nodup ∧
    (∀p∈scalePairs j,p.1∉(scalePairs j).map Prod.snd) ∧
    (∀p∈scalePairs j,p.2∉(scalePairs j).map Prod.fst) ∧
    .v28∉(scalePairs j).map Prod.fst ∧ .v28∉(scalePairs j).map Prod.snd ∧
    .v29∉(scalePairs j).map Prod.snd ∧ .v31∉(scalePairs j).map Prod.fst ∧
    .v31∉(scalePairs j).map Prod.snd := by
  revert j
  decide

theorem scaleStep_ok (j : Fin 4) {s : State} {rest : List Instr} {Q : State → Prop}
    (hz : ∀e<4,vword (s.v .v28) e=BitVec.ofInt 32 16382)
    (hb : ∀e<4,vword (s.v .v29) e=BitVec.ofInt 32 (reciprocal 16382))
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (k : ∀t,VChg ((scalePairs j).map Prod.snd++(scalePairs j).map Prod.fst) s t →
      (∀p∈scalePairs j,∀e<4,vword (t.v p.1) e=fastMulWord (vword (s.v p.1) e) 16382) →
      WP isa (.block rest) t Q) :
    WP isa (.block (scaleStep j++rest)) s Q := by
  obtain ⟨hd,ht,hdt,htd,hzd,hzt,hbt,hqd,hqt⟩ := scale_shape j
  exact multiply_batch_ok (scalePairs j) .v28 .v29 .v31 hd ht hdt htd hzd hzt hbt hqd hqt
    (z:=fun _ => 16382) (by intro e he; decide) hz hb hq k

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedScaleBank.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)

def scaleClobs (j : Fin 4) : List VReg := (scalePairs j).map Prod.snd++(scalePairs j).map Prod.fst

theorem scale_geometry (j : Fin 4) (p : Fin 2) (a : Fin 8) :
    (((bankRegs p)[j.val],if p.val=0 then .v24 else .v25)∈scalePairs j) ∧
    (a.val≠j.val → (bankRegs p)[a.val]∉scaleClobs j) := by
  revert j p a
  decide

def scaleOne (v : Vector (BitVec 128) 8) (j : Fin 4) : Vector (BitVec 128) 8 :=
  v.set j.val (fastVector v[j.val] (fun _ => 16382))

theorem scaleBank_ok (j : Fin 4) {s : State} {rest : List Instr} {Q : State → Prop}
    {v : Values} (hv : Banks s v)
    (hz : ∀e<4,vword (s.v .v28) e=BitVec.ofInt 32 16382)
    (hb : ∀e<4,vword (s.v .v29) e=BitVec.ofInt 32 (reciprocal 16382))
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (k : ∀t,VChg (scaleClobs j) s t → Banks t (fun p => scaleOne (v p) j) →
      WP isa (.block rest) t Q) :
    WP isa (.block (scaleStep j++rest)) s Q := by
  refine scaleStep_ok j hz hb hq fun t ht hh => k t ht ?_
  intro p a
  have hm := (scale_geometry j p a).1
  simp only [scaleOne,Vector.getElem_set]
  by_cases ha : j.val=a.val
  · simp only [ha,ite_true]
    have he : (⟨j.val,by omega_using []⟩:Fin 8)=a := Fin.ext ha
    apply vec_ext
    intro e he'
    have hreg := congrArg (fun a:Fin 8 => (bankRegs p)[a.val]) he
    have hval := congrArg (fun a:Fin 8 => (v p)[a.val]) he
    rw [← hreg,← hval]
    rw [hh _ hm e he',hv p ⟨j.val,by omega_using []⟩]
    rw [fastVector_word _ _ he']
  · simp only [ha,ite_false]
    rw [ht.get _ ((scale_geometry j p a).2 (Ne.symm ha)),hv p a]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

/-! ## From `PairedScaleRun.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)

def scaleRunCode (js : List (Fin 4)) : List Instr := js.flatMap scaleStep

def scaleRunValues (v : Vector (BitVec 128) 8) : List (Fin 4) → Vector (BitVec 128) 8
  | [] => v
  | j::js => scaleRunValues (scaleOne v j) js

theorem scaleRun_ok (js : List (Fin 4)) {s : State} {rest : List Instr} {Q : State → Prop}
    {v : Values} (hv : Banks s v)
    (hz : ∀e<4,vword (s.v .v28) e=BitVec.ofInt 32 16382)
    (hb : ∀e<4,vword (s.v .v29) e=BitVec.ofInt 32 (reciprocal 16382))
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (k : ∀t,VChg groupRegs s t → Banks t (fun p => scaleRunValues (v p) js) →
      WP isa (.block rest) t Q) :
    WP isa (.block (scaleRunCode js++rest)) s Q := by
  induction js generalizing s v with
  | nil => exact k s (VChg.refl _ _) hv
  | cons j js ih =>
    simp only [scaleRunCode,List.flatMap_cons,List.append_assoc]
    refine scaleBank_ok j hv hz hb hq fun a ha va => ?_
    have hsub : scaleClobs j⊆groupRegs := (show ∀j:Fin 4,scaleClobs j⊆groupRegs by decide) j
    have hc := ha.mono hsub
    refine ih va ?_ ?_ ?_ fun t ht vt => k t ((hc.trans ht).mono (by simp)) vt
    · rw [hc.get .v28 (by decide)]; exact hz
    · rw [hc.get .v29 (by decide)]; exact hb
    · rw [hc.get .v31 (by decide)]; exact hq

theorem scaleRunValues_all (v : Vector (BitVec 128) 8) :
    scaleRunValues v (List.finRange 4)=Inverse.scaleValues v := by
  have he (j : Fin 8) : (scaleRunValues v (List.finRange 4))[j.val]=(Inverse.scaleValues v)[j.val] := by
    fin_cases j <;> simp [scaleRunValues,scaleOne,Inverse.scaleValues,List.finRange_succ]
  exact Vector.ext fun j hj => he ⟨j,hj⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedFinalArithmetic.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)
open VG.Impl.MlDsa.AArch64.Optimized.PairedBase

def finalArithmetic : List Instr :=
  stageRunCode (fun i => 32*i.val) (List.finRange 7)++rootPair 224++scaleRunCode (List.finRange 4)

theorem finalArithmetic_ok {s : State} {rest : List Instr} {Q : State → Prop} {v : Values}
    (hv : Banks s v) (hr : ∀i:Fin 7,RootReady s (32*i.val) (Inverse.finalZ i.val))
    (hs : RootReady s 224 (fun _ => 16382))
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (k : ∀t,VChg stageRunRegs s t → Banks t (fun p => Inverse.rawFinalValues (v p)) →
      WP isa (.block rest) t Q) :
    WP isa (.block (finalArithmetic++rest)) s Q := by
  simp only [finalArithmetic,List.append_assoc]
  refine stageRun_ok _ _ _ hv hr hq fun a ha va => ?_
  have hsa := hs.chg ha
  refine rootLoads_ok 224 hsa.align hsa.limit hsa.rootRead hsa.recipRead fun b hb hz hbar => ?_
  refine scaleRun_ok _ (va.roots hb) ?_ ?_ ?_ fun t ht vt => ?_
  · rw [hz]; exact hsa.root
  · rw [hbar]; exact hsa.recip
  · rw [hb.get .v31 (by decide),ha.get .v31 (by decide)]; exact hq
  · refine k t (((ha.trans hb).trans ht).mono ?_) ?_
    · intro r hr
      simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ hr
    · simpa only [scaleRunValues_all,stageRunValues_all,Inverse.rawFinalValues] using vt

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)

def readPair (m : Mem) (base : Addr) (stride : Nat) : Values := fun p => Vector.ofFn fun j =>
  m.read (base+BitVec.ofNat 64 (1024*p.val+stride*j.val)) 16

def finalLoads : List Instr := (pairStores 128).map (fun p => Instr.ldrq p.1 .x2 p.2)

theorem finalLoads_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (hr : ∀p:Fin 2,∀j:Fin 8,InRegions (s.rd++s.wr)
      (s.gpr .x2+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16)
    (k : ∀t,VChg ((pairStores 128).map Prod.fst) s t →
      Banks t (readPair s.mem (s.gpr .x2) 128) → WP isa (.block rest) t Q) :
    WP isa (.block (finalLoads++rest)) s Q := by
  refine load_many_ok _ _ (by decide) (by decide) ?_ fun t ht hv => k t ht ?_
  · intro r hm
    obtain ⟨p,j,rfl⟩ := pairStores_mem.mp hm
    exact hr p j
  · intro p j
    simp only [readPair,Vector.getElem_ofFn]
    exact hv _ (pairStores_mem.mpr ⟨p,j,rfl⟩)

theorem finalLoadArithmetic_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (hr : ∀p:Fin 2,∀j:Fin 8,InRegions (s.rd++s.wr)
      (s.gpr .x2+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16)
    (ht : ∀i:Fin 7,RootReady s (32*i.val) (Inverse.finalZ i.val))
    (hs : RootReady s 224 (fun _ => 16382))
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (k : ∀t,VChg stageRunRegs s t → Banks t (fun p =>
      Inverse.rawFinalValues (readPair s.mem (s.gpr .x2) 128 p)) → WP isa (.block rest) t Q) :
    WP isa (.block (finalLoads++finalArithmetic++rest)) s Q := by
  rw [List.append_assoc]
  refine finalLoads_ok hr fun a ha va => ?_
  refine finalArithmetic_ok va (fun i => (ht i).chg ha) (hs.chg ha) ?_ fun t hb vb => ?_
  · rw [ha.get .v31 (by decide)]; exact hq
  · exact k t ((ha.trans hb).mono (by decide)) vb

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ### `MlDsa.AArch64.Optimized.PairedFinalCheck`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedFrame`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg VMem)

/-- Internal paired phases may use saved SIMD registers before the outer
restore. This frame deliberately does not claim callee-saved preservation. -/
structure StepFrame (rs : List VReg) (s t : State) : Prop where
  gpr : t.gpr=s.gpr
  rd : t.rd=s.rd
  wr : t.wr=s.wr
  sp : t.sp=s.sp
  vec : ∀r,r∉rs → t.v r=s.v r

theorem StepFrame.ofChg {rs : List VReg} {s t : State} (h : VChg rs s t) : StepFrame rs s t :=
  ⟨h.gpr,h.rd,h.wr,h.sp,h.v⟩
theorem StepFrame.ofMem {s t : State} {m : Mem} (h : VMem s t m) : StepFrame [] s t :=
  ⟨h.gpr,h.rd,h.wr,h.sp,fun _ _ => congrFun h.v _⟩
theorem StepFrame.trans {rs rt : List VReg} {s t u : State}
    (h : StepFrame rs s t) (h' : StepFrame rt t u) : StepFrame (rs++rt) s u :=
  ⟨h'.gpr.trans h.gpr,h'.rd.trans h.rd,h'.wr.trans h.wr,h'.sp.trans h.sp,fun r hr => by
    have hs : r∉rs := fun hm => hr (List.mem_append_left _ hm)
    have ht : r∉rt := fun hm => hr (List.mem_append_right _ hm)
    rw [h'.vec r ht,h.vec r hs]⟩
theorem StepFrame.mono {rs rt : List VReg} {s t : State} (h : StepFrame rs s t)
    (hm : ∀r∈rs,r∈rt) : StepFrame rt s t :=
  ⟨h.gpr,h.rd,h.wr,h.sp,fun r hr => h.vec r (fun hs => hr (hm r hs))⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedCheckModel`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response (laneVector reduceWord normMask hintWord)

structure CheckData where
  mem : Mem
  flags : BitVec 128
  count : BitVec 128

structure CheckConstants where
  gamma : BitVec 128
  lower : BitVec 128
  width : BitVec 128

/-- The exact scalar-vector state after one check of a hint. The memory
reads deliberately use the current memory, so the model requires no nonalias premise. -/
def checkStep (raw : BitVec 128) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) : CheckData :=
  let low := d.mem.read out 16
  let high := d.mem.read aux 16
  let reduced := fun e => reduceWord (vword raw e)
  let output := fun e => hintWord (vword c.gamma e) (reduced e+vword low e) (vword high e)
  { mem := d.mem.write out 16 (laneVector output)
    flags := laneVector fun e => vword d.flags e ||| normMask (reduced e) (vword c.lower e) (vword c.width e)
    count := laneVector fun e => vword d.count e+output e }

def checkRun (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) : List (Fin 2 × Fin 8) → CheckData
  | [] => d
  | (p,j)::js => checkRun v out aux c
      (checkStep ((v p)[j.val])
        (out+BitVec.ofNat 64 (1024*p.val+128*j.val))
        (aux+BitVec.ofNat 64 (1024*p.val+128*j.val)) c d) js

def dataAt (s : State) : CheckData := ⟨s.mem,s.v .v30,s.v .v14⟩
def constantsAt (s : State) : CheckConstants := ⟨s.v .v11,s.v .v9,s.v .v10⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedPartition`, which only this module used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedVec`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop vword_mapWords3)
open VG.Proof.MlDsa.AArch64.Optimized.Response (reduceWord normMask minMask)

theorem reduce_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (hc : ∀e<4,vword (s.v .v8) e=4194304#32)
    (k : ∀t,VChg [.v25,.v24] s t → (∀e<4,vword (t.v .v24) e=reduceWord (vword (s.v .v24) e)) →
      WP isa (.block rest) t Q) :
    WP isa (.block (VG.Impl.MlDsa.AArch64.Optimized.Paired.reduce++rest)) s Q := by
  refine wp_vop (d := .v25) rfl fun a ha => wp_vop (d := .v25) rfl fun b hb =>
    wp_vop (d := .v24) rfl fun t ht => ?_
  refine k t (((ha.chg.trans hb.chg).trans ht.chg).mono ?_) ?_
  · intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    grind only
  · intro e he
    rw [ht.v,vword_mapWords3 _ _ _ _ he,hb.get .v24 (by decide),ha.get .v24 (by decide),
      hb.v,VG.AArch64.vword_map2 _ _ _ he,ha.v,VG.AArch64.vword_map2 _ _ _ he,
      hb.get .v31 (by decide),ha.get .v31 (by decide),hc e he,hq e he]
    rfl

theorem norm_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VChg [.v25,.v30] s t → (∀e<4,vword (t.v .v30) e=
      vword (s.v .v30) e ||| normMask (vword (s.v .v24) e)
        (vword (s.v .v9) e) (vword (s.v .v10) e)) → WP isa (.block rest) t Q) :
    WP isa (.block (VG.Impl.MlDsa.AArch64.Optimized.Paired.norm++rest)) s Q := by
  refine wp_vop (d := .v25) rfl fun a ha => wp_vop (d := .v25) rfl fun b hb =>
    wp_vop (d := .v25) rfl fun c hc => wp_vop (d := .v30) rfl fun t ht => ?_
  refine k t (((ha.chg.trans hb.chg).trans hc.chg).trans ht.chg |>.mono ?_) ?_
  · intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    grind only
  · intro e he
    rw [ht.v]
    simp only [vword,BitVec.extractLsb'_or]
    change vword (c.v .v30) e ||| vword (c.v .v25) e=_
    rw [hc.get .v30 (by decide),hb.get .v30 (by decide),ha.get .v30 (by decide),
      hc.v,VG.AArch64.vword_map2 _ _ _ he,hb.v,VG.AArch64.vword_map2 _ _ _ he,
      hb.get .v10 (by decide),ha.get .v10 (by decide),ha.v,VG.AArch64.vword_map2 _ _ _ he,minMask]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ## From `PairedRawNorm.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop)
open VG.Proof.MlDsa.AArch64.Optimized.Response (reduceWord normMask)

def rawNorm (raw : VReg) : List Instr := ([.vop (.mov .v24 raw)] : List Instr) ++
  VG.Impl.MlDsa.AArch64.Optimized.Paired.reduce ++ VG.Impl.MlDsa.AArch64.Optimized.Paired.norm

theorem rawNorm_ok (raw : VReg) {s : State} {rest : List Instr} {Q : State → Prop}
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (hc : ∀e<4,vword (s.v .v8) e=4194304#32)
    (k : ∀t,VChg [.v24,.v25,.v30] s t →
      (∀e<4,vword (t.v .v24) e=reduceWord (vword (s.v raw) e)) →
      (∀e<4,vword (t.v .v30) e=vword (s.v .v30) e |||
        normMask (reduceWord (vword (s.v raw) e)) (vword (s.v .v9) e) (vword (s.v .v10) e)) →
      WP isa (.block rest) t Q) : WP isa (.block (rawNorm raw++rest)) s Q := by
  unfold rawNorm
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  refine wp_vop (d:=.v24) rfl fun a ha => ?_
  refine reduce_ok (by intro e he; rw [ha.get .v31 (by decide)]; exact hq e he)
    (by intro e he; rw [ha.get .v8 (by decide)]; exact hc e he) fun b hb hv => ?_
  have hh : VChg [.v24,.v25] s b := (ha.chg.trans hb).mono (by decide)
  refine norm_ok fun t ht hn => ?_
  refine k t ((hh.trans ht).mono (by decide)) ?_ ?_
  · intro e he
    rw [ht.get .v24 (by decide),hv e he,ha.v]
  · intro e he
    rw [hn e he,hh.get .v30 (by decide),hh.get .v9 (by decide),hh.get .v10 (by decide),hv e he,ha.v]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedHintVec.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop)
open VG.Proof.MlDsa.AArch64.Optimized.Response (hintWord word_or word_not)

def hintVector : List Instr :=
 [.vop (.sub .s4 .v25 .v11 .v24),.vop (.sub .s4 .v28 .v24 .v12),
  .vop (.logic .orr .v25 .v25 .v28),.vop (.shift .sshr .s4 .v25 .v25 31),
  .vop (.cmeq .s4 .v28 .v24 .v12),.vop (.cmeq .s4 .v26 .v26 .v13),
  .vop (.logic .bic .v28 .v28 .v26),.vop (.logic .orr .v25 .v25 .v28),
  .vop (.shift .ushr .s4 .v25 .v25 31)]

theorem hintVector_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (hn : ∀e<4,vword (s.v .v12) e= -vword (s.v .v11) e)
    (hz : ∀e<4,vword (s.v .v13) e=0)
    (k : ∀t,VChg [.v25,.v28,.v26] s t → (∀e<4,vword (t.v .v25) e=
      hintWord (vword (s.v .v11) e) (vword (s.v .v24) e) (vword (s.v .v26) e)) →
      WP isa (.block rest) t Q) : WP isa (.block (hintVector++rest)) s Q := by
  refine wp_vop (d:=.v25) rfl fun a ha => wp_vop (d:=.v28) rfl fun b hb =>
    wp_vop (d:=.v25) rfl fun c hc => wp_vop (d:=.v25) rfl fun d hd =>
    wp_vop (d:=.v28) rfl fun f hf => wp_vop (d:=.v26) rfl fun g hg =>
    wp_vop (d:=.v28) rfl fun h hh => wp_vop (d:=.v25) rfl fun i hi =>
    wp_vop (d:=.v25) rfl fun t ht => ?_
  have hk : VChg [.v25,.v28,.v26] s t :=
    ((((((((ha.chg.trans hb.chg).trans hc.chg).trans hd.chg).trans hf.chg).trans hg.chg).trans hh.chg).trans hi.chg).trans ht.chg).mono (by decide)
  refine k t hk ?_
  intro e he
  rw [ht.v,VG.AArch64.vword_map2 _ _ _ he,hi.v,word_or,
    hh.get .v25 (by decide),hg.get .v25 (by decide),hf.get .v25 (by decide),hd.v,
    VG.AArch64.vword_map2 _ _ _ he,hc.v,word_or,hb.get .v25 (by decide),ha.v,
    VG.AArch64.vword_map2 _ _ _ he,hb.v,VG.AArch64.vword_map2 _ _ _ he,
    ha.get .v24 (by decide),ha.get .v12 (by decide),hn e he,
    hh.v,Inverse.word_and,word_not _ he,hg.v,VG.AArch64.vword_map2 _ _ _ he,
    hf.get .v26 (by decide),hd.get .v26 (by decide),hc.get .v26 (by decide),
    hb.get .v26 (by decide),ha.get .v26 (by decide),
    hf.get .v13 (by decide),hd.get .v13 (by decide),hc.get .v13 (by decide),
    hb.get .v13 (by decide),ha.get .v13 (by decide),hz e he,
    hg.get .v28 (by decide),hf.v,VG.AArch64.vword_map2 _ _ _ he,
    hd.get .v24 (by decide),hc.get .v24 (by decide),hb.get .v24 (by decide),ha.get .v24 (by decide),
    hd.get .v12 (by decide),hc.get .v12 (by decide),hb.get .v12 (by decide),ha.get .v12 (by decide),hn e he]
  rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedHintHead.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_ldrq wp_vop)
open VG.Proof.MlDsa.AArch64.Optimized.Response (reduceWord normMask hintWord)

def hintOutput (s : State) (raw : VReg) (off e : Nat) : BitVec 32 :=
  hintWord (vword (s.v .v11) e)
    (reduceWord (vword (s.v raw) e)+vword (s.mem.read (s.gpr .x15+BitVec.ofNat 64 off) 16) e)
    (vword (s.mem.read (s.gpr .x16+BitVec.ofNat 64 off) 16) e)

def hintHead (raw : VReg) (off : Nat) : List Instr := rawNorm raw ++
  ([.ldrq .v27 .x15 off,.ldrq .v26 .x16 off,.vop (.add .s4 .v24 .v24 .v27)] : List Instr) ++ hintVector

theorem hintHead_ok (raw : VReg) {s : State} {off : Nat} (ho : off%16=0 ∧ off<65536)
    (hl : InRegions (s.rd++s.wr) (s.gpr .x15+BitVec.ofNat 64 off) 16)
    (hh : InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 off) 16)
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (hc : ∀e<4,vword (s.v .v8) e=4194304#32)
    (hn : ∀e<4,vword (s.v .v12) e= -vword (s.v .v11) e)
    (hz : ∀e<4,vword (s.v .v13) e=0)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VChg [.v24,.v25,.v26,.v27,.v28,.v30] s t →
      (∀e<4,vword (t.v .v25) e=hintOutput s raw off e) →
      (∀e<4,vword (t.v .v30) e=vword (s.v .v30) e |||
        normMask (reduceWord (vword (s.v raw) e)) (vword (s.v .v9) e) (vword (s.v .v10) e)) →
      WP isa (.block rest) t Q) : WP isa (.block (hintHead raw off++rest)) s Q := by
  unfold hintHead
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  refine rawNorm_ok raw hq hc fun a ha hv hnorm => ?_
  refine wp_ldrq ho rfl (by simpa only [ha.rd,ha.wr,ha.gpr] using hl) fun b hb => ?_
  have hbb : VChg [.v24,.v25,.v27,.v30] s b := (ha.trans hb.chg).mono (by decide)
  refine wp_ldrq ho rfl (by simpa only [hbb.rd,hbb.wr,hbb.gpr] using hh) fun c hcc => ?_
  refine wp_vop (d:=.v24) rfl fun d hd => ?_
  have hdd : VChg [.v24,.v25,.v26,.v27,.v30] s d := ((hbb.trans hcc.chg).trans hd.chg).mono (by decide)
  refine hintVector_ok
    (by intro e he; rw [hdd.get .v12 (by decide),hdd.get .v11 (by decide)]; exact hn e he)
    (by intro e he; rw [hdd.get .v13 (by decide)]; exact hz e he) fun t ht hout => ?_
  refine k t ((hdd.trans ht).mono (by decide)) ?_ ?_
  · intro e he
    rw [hout e he,hdd.get .v11 (by decide),hd.v,VG.AArch64.vword_map2 _ _ _ he,
      hcc.get .v24 (by decide),hb.get .v24 (by decide),hv e he,hcc.get .v27 (by decide),hb.v,
      ha.mem,ha.gpr,hd.get .v26 (by decide),hcc.v,hbb.mem,hbb.gpr]
    rfl
  · intro e he
    rw [ht.get .v30 (by decide),hd.get .v30 (by decide),hcc.get .v30 (by decide),
      hb.get .v30 (by decide),hnorm e he]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedHint.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (wp_strq wp_vop)
open VG.Proof.MlDsa.AArch64.Optimized.Response (laneVector laneVector_word reduceWord normMask)

def hintLane (raw : VReg) (off : Nat) : List Instr := hintHead raw off ++
  [.strq .v25 .x15 off,.vop (.add .s4 .v14 .v14 .v25)]

theorem hintLane_ok (raw : VReg) {s : State} {off : Nat} (ho : off%16=0 ∧ off<65536)
    (hl : InRegions (s.rd++s.wr) (s.gpr .x15+BitVec.ofNat 64 off) 16)
    (hh : InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 off) 16)
    (hw : InRegions s.wr (s.gpr .x15+BitVec.ofNat 64 off) 16)
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (hc : ∀e<4,vword (s.v .v8) e=4194304#32)
    (hn : ∀e<4,vword (s.v .v12) e= -vword (s.v .v11) e)
    (hz : ∀e<4,vword (s.v .v13) e=0)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,StepFrame [.v14,.v24,.v25,.v26,.v27,.v28,.v30] s t →
      t.mem=s.mem.write (s.gpr .x15+BitVec.ofNat 64 off) 16 (laneVector (hintOutput s raw off)) →
      (∀e<4,vword (t.v .v14) e=vword (s.v .v14) e+hintOutput s raw off e) →
      (∀e<4,vword (t.v .v30) e=vword (s.v .v30) e |||
        normMask (reduceWord (vword (s.v raw) e)) (vword (s.v .v9) e) (vword (s.v .v10) e)) →
      WP isa (.block rest) t Q) : WP isa (.block (hintLane raw off++rest)) s Q := by
  unfold hintLane
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  refine hintHead_ok raw ho hl hh hq hc hn hz fun a ha hv hm => ?_
  have vv : a.v .v25=laneVector (hintOutput s raw off) := by
    apply vec_ext; intro e he; rw [laneVector_word _ he,hv e he]
  refine wp_strq ho rfl (by simpa only [ha.wr,ha.gpr] using hw) fun b hb => ?_
  refine wp_vop (d:=.v14) rfl fun t ht => ?_
  refine k t ?_ ?_ ?_ ?_
  · exact (((StepFrame.ofChg ha).trans (StepFrame.ofMem hb)).trans
      (StepFrame.ofChg ht.chg)).mono (by decide)
  · rw [ht.chg.mem,hb.mem,ha.mem,ha.gpr,vv]
  · intro e he
    rw [ht.v,VG.AArch64.vword_map2 _ _ _ he,hb.v,ha.get .v14 (by decide),hv e he]
  · intro e he
    rw [ht.get .v30 (by decide),hb.v,hm e he]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedPartition.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.PairedBase
open VG.Impl.MlDsa.AArch64.Optimized.Paired

theorem hCheck_eq (p j : Nat) : check p j=hintLane (vr (8*p+j)) (1024*p+128*j) := rfl

theorem finalPrefix_eq : finalBody.take (finalBody.length-finalStore.length-2)=finalLoads++finalArithmetic := by
  kernel_rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/PairedCheckStep.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response (laneVector laneVector_word)

def checkRegs : List VReg := [.v14,.v24,.v25,.v26,.v27,.v28,.v30]

theorem checkData_ext {a b : CheckData} (hm : a.mem=b.mem) (hf : a.flags=b.flags) (hc : a.count=b.count) : a=b := by
  cases a; cases b; cases hm; cases hf; cases hc; rfl

theorem checkStep_ok (raw : VReg)
    {s : State} {off : Nat} (ho : off%16=0 ∧ off<65536)
    (hl : InRegions (s.rd++s.wr) (s.gpr .x15+BitVec.ofNat 64 off) 16)
    (hh : InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 off) 16)
    (hw : InRegions s.wr (s.gpr .x15+BitVec.ofNat 64 off) 16)
    (hq : ∀e<4,vword (s.v .v31) e=8380417#32)
    (hc : ∀e<4,vword (s.v .v8) e=4194304#32)
    (hn : ∀e<4,vword (s.v .v12) e= -vword (s.v .v11) e)
    (hz : ∀e<4,vword (s.v .v13) e=0)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,StepFrame checkRegs s t → dataAt t=checkStep (s.v raw)
      (s.gpr .x15+BitVec.ofNat 64 off) (s.gpr .x16+BitVec.ofNat 64 off) (constantsAt s) (dataAt s) →
      WP isa (.block rest) t Q) : WP isa (.block (hintLane raw off++rest)) s Q := by
  refine hintLane_ok raw ho hl hh hw hq hc hn hz fun t ht hm hcount hf => k t (ht.mono (by decide)) ?_
  apply checkData_ext
  · exact hm
  · apply vec_ext
    intro e he
    simpa only [checkStep,dataAt,constantsAt,laneVector_word _ he] using hf e he
  · apply vec_ext
    intro e he
    simpa only [checkStep,dataAt,constantsAt,laneVector_word _ he,hintOutput] using hcount e he

end VG.Proof.MlDsa.AArch64.Optimized.Paired
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/PairedCheckRun.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

structure CheckReady (s : State) : Prop where
  q : ∀e<4,vword (s.v .v31) e=8380417#32
  bias : ∀e<4,vword (s.v .v8) e=4194304#32
  neg : ∀e<4,vword (s.v .v12) e= -vword (s.v .v11) e
  zero : ∀e<4,vword (s.v .v13) e=0

theorem CheckReady.frame {s t : State} (h : CheckReady s)
    (hf : StepFrame checkRegs s t) : CheckReady t := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf.vec .v31 (by decide)]; exact h.q
  · rw [hf.vec .v8 (by decide)]; exact h.bias
  · rw [hf.vec .v12 (by decide),hf.vec .v11 (by decide)]; exact h.neg
  · rw [hf.vec .v13 (by decide)]; exact h.zero

theorem constantsAt_frame {s t : State} (hf : StepFrame checkRegs s t) : constantsAt t=constantsAt s := by
  unfold constantsAt
  rw [hf.vec .v11 (by decide),hf.vec .v9 (by decide),hf.vec .v10 (by decide)]

theorem Banks.checkFrame {s t : State} {v : Values} (h : Banks s v) (hf : StepFrame checkRegs s t) : Banks t v := by
  intro p j
  rw [hf.vec _ ((show ∀p:Fin 2,∀j:Fin 8,(bankRegs p)[j.val]∉checkRegs by decide) p j)]
  exact h p j

def checkRunCode (js : List (Fin 2 × Fin 8)) : List Instr :=
  js.flatMap fun (p,j) => hintLane (bankRegs p)[j.val] (1024*p.val+128*j.val)

theorem checkRun_ok (js : List (Fin 2 × Fin 8))
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Values}
    (hv : Banks s v) (hc : CheckReady s)
    (hr : ∀p:Fin 2,∀j:Fin 8,
      InRegions (s.rd++s.wr) (s.gpr .x15+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16 ∧
      (InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16) ∧
      InRegions s.wr (s.gpr .x15+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16)
    (k : ∀t,StepFrame checkRegs s t →
      dataAt t=checkRun v (s.gpr .x15) (s.gpr .x16) (constantsAt s) (dataAt s) js →
      WP isa (.block rest) t Q) :
    WP isa (.block (checkRunCode js++rest)) s Q := by
  induction js generalizing s with
  | nil => exact k s ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩ rfl
  | cons op js ih =>
    simp only [checkRunCode,List.flatMap_cons,List.append_assoc]
    refine checkStep_ok _ (by constructor <;> omega_using [])
      (hr op.1 op.2).1 (hr op.1 op.2).2.1 (hr op.1 op.2).2.2
      hc.q hc.bias hc.neg hc.zero fun a ha hda => ?_
    refine ih (hv.checkFrame ha) (hc.frame ha) ?_ fun t ht hdt => ?_
    · simpa only [ha.rd,ha.wr,ha.gpr] using hr
    · refine k t ((ha.trans ht).mono (by simp)) ?_
      rw [hdt,ha.gpr,constantsAt_frame ha,hda,hv op.1 op.2]
      rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired
end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)

def allChecks : List (Fin 2 × Fin 8) := (List.finRange 2).flatMap fun p => (List.finRange 8).map fun j => (p,j)
def finalCheckCode : List Instr := finalLoads++finalArithmetic++checkRunCode allChecks

def rawPairAt (s : State) : Values := fun p => Inverse.rawFinalValues (readPair s.mem (s.gpr .x2) 128 p)
def finalCheckData (s : State) : CheckData :=
  checkRun (rawPairAt s) (s.gpr .x15) (s.gpr .x16) (constantsAt s) (dataAt s) allChecks

def finalCheckRegs : List VReg := stageRunRegs++checkRegs

theorem checkReady_arithmetic {s t : State} (h : CheckReady s)
    (hf : VChg stageRunRegs s t) : CheckReady t := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf.get .v31 (by decide)]; exact h.q
  · rw [hf.get .v8 (by decide)]; exact h.bias
  · rw [hf.get .v12 (by decide),hf.get .v11 (by decide)]; exact h.neg
  · rw [hf.get .v13 (by decide)]; exact h.zero

theorem constantsAt_arithmetic {s t : State} (hf : VChg stageRunRegs s t) : constantsAt t=constantsAt s := by
  unfold constantsAt
  rw [hf.get .v11 (by decide),hf.get .v9 (by decide),hf.get .v10 (by decide)]

theorem dataAt_arithmetic {s t : State} (hf : VChg stageRunRegs s t) : dataAt t=dataAt s := by
  unfold dataAt
  rw [hf.mem,hf.get .v30 (by decide),hf.get .v14 (by decide)]

theorem finalCheck_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (hr : ∀p:Fin 2,∀j:Fin 8,InRegions (s.rd++s.wr)
      (s.gpr .x2+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16)
    (ht : ∀i:Fin 7,RootReady s (32*i.val) (Inverse.finalZ i.val))
    (hs : RootReady s 224 (fun _ => 16382)) (hc : CheckReady s)
    (hw : ∀p:Fin 2,∀j:Fin 8,
      InRegions (s.rd++s.wr) (s.gpr .x15+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16 ∧
      (InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16) ∧
      InRegions s.wr (s.gpr .x15+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16)
    (k : ∀t,StepFrame finalCheckRegs s t → dataAt t=finalCheckData s →
      WP isa (.block rest) t Q) :
    WP isa (.block (finalCheckCode++rest)) s Q := by
  simp only [finalCheckCode,List.append_assoc]
  refine finalLoadArithmetic_ok hr ht hs hc.q fun a ha va => ?_
  refine checkRun_ok allChecks va (checkReady_arithmetic hc ha) ?_ fun t hct hd => ?_
  · simpa only [ha.rd,ha.wr,ha.gpr] using hw
  · refine k t ((StepFrame.ofChg ha).trans hct) ?_
    unfold finalCheckData rawPairAt
    simpa only [ha.gpr,constantsAt_arithmetic ha,dataAt_arithmetic ha] using hd

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

theorem checkRun_frame (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (js : List (Fin 2 × Fin 8)) {W : List Region} {r : Region}
    {m : Mem} (hr : r∈W)
    (hc : ∀p:Fin 2,∀j:Fin 8,r.Contains (out+BitVec.ofNat 64 (1024*p.val+128*j.val)) 16)
    (hf : Frame W m d.mem) : Frame W m (checkRun v out aux c d js).mem := by
  induction js generalizing d with
  | nil => exact hf
  | cons op js ih =>
    simp only [checkRun]
    exact ih _ (hf.write hr _ (hc op.1 op.2))

def finalPassData (work out aux : Addr) (c : CheckConstants)
    (d : CheckData) : Nat → CheckData
  | 0 => d
  | u+1 =>
    let prev := finalPassData work out aux c d u
    let v := fun p => Inverse.rawFinalValues (readPair prev.mem (work+BitVec.ofNat 64 (16*u)) 128 p)
    checkRun v (out+BitVec.ofNat 64 (16*u)) (aux+BitVec.ofNat 64 (16*u)) c prev allChecks

theorem finalPass_frame (work out aux : Addr) (c : CheckConstants)
    (d : CheckData) {u : Nat} (hu : u≤8) :
    Frame [⟨out,2048⟩] d.mem (finalPassData work out aux c d u).mem := by
  induction u with
  | zero => exact Frame.refl _ _
  | succ u ih =>
    simp only [finalPassData]
    refine checkRun_frame _ _ _ _ _ _ (r:=⟨out,2048⟩) (by simp) ?_ (ih (by omega_using [hu]))
    intro p j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Offset.contains_base out (by omega_using [hu]) (by omega_using [hu])

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ### `MlDsa.AArch64.Optimized.ResponseHintFinish`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Response
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

/-- Packed hint count and norm-success bit, exactly as returned to the signer. -/
def hintFinishValue (counts failures : BitVec 128) : BitVec 64 :=
  (vword counts 0+vword counts 1+vword counts 2+vword counts 3).setWidth 64 |||
    (finishValue failures <<< 32)

end VG.Proof.MlDsa.AArch64.Optimized.Response

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedCheckSource`, which the modules that import this one used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedLowLane`, which only this module used -/

section

/-! ## `PairedLowVec` -/

@[expose] public section

/-- `∀ r ∈ l, r ∈ l'` for lists of registers written out: by one simp, else by `grind`. -/
tactic_template "paired_regs_sub" : tactic => `(tactic| first
  | (simp (config := { contextual := true }) only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc, true_or, or_true, and_true, implies_true, and_self, forall_eq_or_imp, forall_eq,
      eq_self_iff_true]; done)
  | (intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at *; grind only))

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedProductField`, which this module and modules that import it used -/

section

/-! ## From `PairedFirstSource.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

/-- The paired scratch writes cannot alter later challenge/source slices. -/
theorem valuesAt_frame_slice {m m' : Mem} {p a b : Addr} {u : Nat} (hu : u<8)
    (hf : Frame [⟨p,2048⟩] m m')
    (ha : (⟨a,1024⟩ : Region).Disjoint ⟨p,2048⟩)
    (hb : (⟨b,2048⟩ : Region).Disjoint ⟨p,2048⟩) :
    valuesAt m' (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u))=
      valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) := by
  funext poly
  apply Vector.ext
  intro j hj
  have ra : m'.read (a+BitVec.ofNat 64 (128*u+16*j)) 16=
      m.read (a+BitVec.ofNat 64 (128*u+16*j)) 16 :=
    hf.read (Offset.contains_base a (by omega_using [hu, hj] : 128*u+16*j+16≤1024) (by omega_using [hu, hj]))
      (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact ha) (by decide)
  have rb : m'.read (b+BitVec.ofNat 64 (128*u+(1024*poly.val+16*j))) 16=
      m.read (b+BitVec.ofNat 64 (128*u+(1024*poly.val+16*j))) 16 :=
    hf.read (Offset.contains_base b (by omega_using [hu, hj] : 128*u+(1024*poly.val+16*j)+16≤2048) (by omega_using [hu, hj]))
      (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hb) (by decide)
  simp only [valuesAt,Vector.getElem_ofFn,BitVec.add_assoc,←BitVec.ofNat_add,ra,rb]

/-- The machine memory recursion reads the same products as the original inputs. -/
theorem firstPass_valuesAt {m : Mem} {p a b : Addr} {u : Nat} (hu : u<8)
    (ha : (⟨a,1024⟩ : Region).Disjoint ⟨p,2048⟩)
    (hb : (⟨b,2048⟩ : Region).Disjoint ⟨p,2048⟩) :
    valuesAt (firstPassMem m p a b u) (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u))=
      valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) :=
  valuesAt_frame_slice hu (firstPass_frame (by omega_using [hu])) ha hb
end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedStoreRead.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

def storeValues {α : Type} (xs : List α) (addr : α → Addr) (values : α → BitVec 128) (m : Mem) : Mem :=
 xs.foldl (fun m i => m.write (addr i) 16 (values i)) m

theorem storeValues_read_other {α : Type} (xs : List α) (addr : α → Addr)
    (values : α → BitVec 128) (m : Mem) (a : Addr)
    (hs : ∀i∈xs,Mem.Sep a 16 (addr i) 16) :
    (storeValues xs addr values m).read a 16=m.read a 16 := by
  induction xs generalizing m with
  | nil => rfl
  | cons i xs ih =>
    change (storeValues xs addr values (m.write (addr i) 16 (values i))).read a 16=_
    rw [ih _ (fun j hj => hs j (List.mem_cons_of_mem _ hj)),Mem.read_write_sep (hs i (by simp)) (by decide)]

theorem storeValues_read_slot {α : Type} [DecidableEq α] (xs : List α) (addr : α → Addr)
    (values : α → BitVec 128) (m : Mem) (i : α) (hi : i∈xs)
    (hs : ∀j∈xs,j≠i → Mem.Sep (addr i) 16 (addr j) 16) :
    (storeValues xs addr values m).read (addr i) 16=values i := by
  induction xs generalizing m with
  | nil => simp at hi
  | cons j xs ih =>
    change (storeValues xs addr values (m.write (addr j) 16 (values j))).read _ 16=_
    by_cases ht : i∈xs
    · exact ih _ ht (fun k hk => hs k (List.mem_cons_of_mem _ hk))
    · have he : i=j := (List.mem_cons.mp hi).resolve_right ht
      subst j
      rw [storeValues_read_other _ _ _ _ _ (fun k hk => hs k (List.mem_cons_of_mem _ hk)
        (by intro he; subst k; exact ht hk))]
      simpa only [Mem.writeW,Mem.readW,BitVec.setWidth_eq] using
        Mem.readW_writeW_self m (addr i) 16 (values i) (by decide)

def pairIndices : List (Fin 2 × Fin 8) :=
 (List.finRange 2).flatMap fun p => (List.finRange 8).map fun j => (p,j)

theorem pairIndices_mem (i : Fin 2 × Fin 8) : i∈pairIndices := by
  simp only [pairIndices,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
  exact ⟨i.1,i.2,rfl⟩

theorem writePair_values (v : Values) (base : Addr) (stride : Nat) (m : Mem) :
    writePair v base stride m=storeValues pairIndices
      (fun i => base+BitVec.ofNat 64 (1024*i.1.val+stride*i.2.val))
      (fun i => (v i.1)[i.2.val]) m := by
  simp only [writePair,storeValues,pairIndices,List.foldl_flatMap,List.foldl_map]

theorem pair16_sep (base : Addr) {i j : Fin 2 × Fin 8} (hne : j≠i) :
    Mem.Sep (base+BitVec.ofNat 64 (1024*i.1.val+16*i.2.val)) 16
      (base+BitVec.ofNat 64 (1024*j.1.val+16*j.2.val)) 16 := by
  have hd : j.1.val≠i.1.val ∨ j.2.val≠i.2.val := by
    by_contra h
    simp only [not_or,Classical.not_not] at h
    exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  exact Offset.sep base (by omega_using [hd]) (by omega_using []) (by omega_using [])

/-- Each stored 16-byte first-pass vector is recovered exactly from its own bank. -/
theorem writePair_read16 (v : Values) (base : Addr) (m : Mem) (p : Fin 2) (j : Fin 8) :
    (writePair v base 16 m).read (base+BitVec.ofNat 64 (1024*p.val+16*j.val)) 16=(v p)[j.val] := by
  rw [writePair_values]
  exact storeValues_read_slot _ _ _ _ (p,j) (pairIndices_mem _) (fun _ _ hn => pair16_sep base hn)
end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedFirstRead.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

theorem writePair_slice_other (v : Values) (base : Addr) (m : Mem)
    {u k : Nat} (hu : u<8) (hk : k<8) (hne : k≠u) (poly : Fin 2) (j : Fin 8) :
    (writePair v (base+BitVec.ofNat 64 (128*u)) 16 m).read
      ((base+BitVec.ofNat 64 (128*k))+BitVec.ofNat 64 (1024*poly.val+16*j.val)) 16=
    m.read ((base+BitVec.ofNat 64 (128*k))+BitVec.ofNat 64 (1024*poly.val+16*j.val)) 16 := by
  rw [writePair_values]
  apply storeValues_read_other
  intro i _
  simp only [BitVec.add_assoc,←BitVec.ofNat_add]
  exact Offset.sep base (by omega_using [hu, hk, hne]) (by omega_using [hk]) (by omega_using [hu])

/-- Every completed local slice contains the original-input product followed by
exactly the first five inverse layers, independent of later scratch writes. -/
theorem firstPass_read_written {m : Mem} {p a b : Addr} {n u : Nat}
    (hn : n≤8) (hu : u<n)
    (ha : (⟨a,1024⟩ : Region).Disjoint ⟨p,2048⟩)
    (hb : (⟨b,2048⟩ : Region).Disjoint ⟨p,2048⟩) (poly : Fin 2) (j : Fin 8) :
    (firstPassMem m p a b n).read
      ((p+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (1024*poly.val+16*j.val)) 16=
    (Inverse.fiveValues u (valuesAt m (a+BitVec.ofNat 64 (128*u))
      (b+BitVec.ofNat 64 (128*u)) poly))[j.val] := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : u=n
    · subst u
      rw [firstPassMem,writePair_read16,firstPass_valuesAt (by omega_using [hn]) ha hb]
    · rw [firstPassMem,writePair_slice_other _ _ _ (by omega_using [hn]) (by omega_using [hn, hu]) he]
      exact ih (by omega_using [hn]) (by omega_using [hu, he])
end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedFinalSource.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

/-- The final strided bank is the transpose of the eight completed local slices. -/
theorem firstPass_finalBank {m : Mem} {p a b : Addr} {u : Nat} (hu : u<8)
    (ha : (⟨a,1024⟩ : Region).Disjoint ⟨p,2048⟩)
    (hb : (⟨b,2048⟩ : Region).Disjoint ⟨p,2048⟩) (poly : Fin 2) :
    readPair (firstPassMem m p a b 8) (p+BitVec.ofNat 64 (16*u)) 128 poly=
      Vector.ofFn (fun j : Fin 8 =>
        (Inverse.fiveValues j.val (valuesAt m (a+BitVec.ofNat 64 (128*j.val))
          (b+BitVec.ofNat 64 (128*j.val)) poly))[u]) := by
  apply Vector.ext
  intro j hj
  simp only [readPair,Vector.getElem_ofFn]
  have had : (p+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (1024*poly.val+128*j)=
      (p+BitVec.ofNat 64 (128*j))+BitVec.ofNat 64 (1024*poly.val+16*u) := by
    simp only [BitVec.add_assoc,←BitVec.ofNat_add]
    rw [show 16*u+(1024*poly.val+128*j)=128*j+(1024*poly.val+16*u) by omega_using []]
  rw [had]
  exact firstPass_read_written (by decide) hj ha hb poly ⟨u,hu⟩

/-- Final-pass output stores outside work preserve every strided inverse bank. -/
theorem readPair_workFrame {m m' : Mem} {p : Addr} {u : Nat} {W : List Region}
    (hu : u<8) (hf : Frame W m m')
    (hd : ∀r∈W,(⟨p,2048⟩ : Region).Disjoint r) :
    readPair m' (p+BitVec.ofNat 64 (16*u)) 128=readPair m (p+BitVec.ofNat 64 (16*u)) 128 := by
  funext poly
  apply Vector.ext
  intro j hj
  simp only [readPair,Vector.getElem_ofFn,BitVec.add_assoc,←BitVec.ofNat_add]
  exact hf.read (Offset.contains_base p (by omega_using [hu, hj] : 16*u+(1024*poly.val+128*j)+16≤2048) (by omega_using [hu, hj])) hd (by decide)
end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedProductField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith

theorem valuesAt_word (m : Mem) (a b : Addr) (poly : Fin 2) (j : Fin 8) {e : Nat} (he : e<4) :
    vword ((valuesAt m a b poly)[j.val]) e=centeredProduct
      (vword (m.read (a+BitVec.ofNat 64 (16*j.val)) 16) e)
      (vword (m.read (b+BitVec.ofNat 64 (1024*poly.val+16*j.val)) 16) e) := by
  simp only [valuesAt,Vector.getElem_ofFn]
  rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl <;> simp only [vword_ofVWords_0,vword_ofVWords_1,vword_ofVWords_2,vword_ofVWords_3]

/-- The paired SIMD layout contains the same pointwise products as the scalar polynomial view. -/
theorem valuesAt_coeff (m : Mem) (a b : Addr) (u : Nat) (poly : Fin 2) (j : Fin 8)
    {e : Nat} (he : e<4) :
    vword ((valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) poly)[j.val]) e=
      centeredProduct (coeffAt m a (32*u+4*j.val+e))
        (coeffAt m (b+BitVec.ofNat 64 (1024*poly.val)) (32*u+4*j.val+e)) := by
  rw [valuesAt_word _ _ _ _ _ he,VG.Proof.MlDsa.AArch64.Arith.Neon.vword_read16 _ _ he,VG.Proof.MlDsa.AArch64.Arith.Neon.vword_read16 _ _ he]
  simp only [coeffAt,BitVec.add_assoc,←BitVec.ofNat_add]
  rw [show 128*u+16*j.val+4*e=4*(32*u+4*j.val+e) by omega_using [],
    show 128*u+(1024*poly.val+16*j.val)+4*e=1024*poly.val+4*(32*u+4*j.val+e) by omega_using []]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedLowRun`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedCallFrame`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

structure CallFrame (gr : List Reg) (vr : List VReg) (s t : State) : Prop where
  gpr : ∀r,r∉gr → t.gpr r=s.gpr r
  rd : t.rd=s.rd
  wr : t.wr=s.wr
  sp : t.sp=s.sp
  vec : ∀r,r∉vr → t.v r=s.v r

theorem CallFrame.ofStep {vr : List VReg} {s t : State} (h : StepFrame vr s t) : CallFrame [] vr s t :=
  ⟨fun _ _ => congrFun h.gpr _,h.rd,h.wr,h.sp,h.vec⟩
theorem CallFrame.ofKeep {gr : List Reg} {s t : State} (h : Keep gr s t) (hv : t.v=s.v) : CallFrame gr [] s t :=
  ⟨fun r hr => h.get r hr,h.rd,h.wr,h.sp,fun _ _ => congrFun hv _⟩
theorem CallFrame.trans {gr gs : List Reg} {vr vs : List VReg} {s t u : State}
    (h : CallFrame gr vr s t) (h' : CallFrame gs vs t u) : CallFrame (gr++gs) (vr++vs) s u := by
  refine ⟨?_,h'.rd.trans h.rd,h'.wr.trans h.wr,h'.sp.trans h.sp,?_⟩
  · intro r hr
    rw [h'.gpr r (fun hm => hr (List.mem_append_right _ hm)),h.gpr r (fun hm => hr (List.mem_append_left _ hm))]
  · intro r hr
    rw [h'.vec r (fun hm => hr (List.mem_append_right _ hm)),h.vec r (fun hm => hr (List.mem_append_left _ hm))]
theorem CallFrame.mono {gr gs : List Reg} {vr vs : List VReg} {s t : State}
    (h : CallFrame gr vr s t) (hg : gr⊆gs) (hv : vr⊆vs) : CallFrame gs vs s t :=
  ⟨fun r hr => h.gpr r (fun hm => hr (hg hm)),h.rd,h.wr,h.sp,
    fun r hr => h.vec r (fun hm => hr (hv hm))⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedFinalAdvance`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

def finalAdvance : List Instr :=
  [.addImm .x .x2 .x2 16,.addImm .x .x15 .x15 16,.addImm .x .x16 .x16 16,.subImm .x .x12 .x12 1]

theorem finalAdvance_ok (s : State) : WP isa (.block finalAdvance) s fun t =>
    ((t.gpr .x2=s.gpr .x2+16 ∧ t.gpr .x15=s.gpr .x15+16 ∧
      t.gpr .x16=s.gpr .x16+16 ∧ t.gpr .x12=s.gpr .x12-1 ∧ t.mem=s.mem) ∧
      Keep [.x2,.x12,.x15,.x16] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv:=rfl)
  unfold finalAdvance
  arun
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem final_eq : VG.Impl.MlDsa.AArch64.Optimized.Paired.final=
    finalCheckCode++finalAdvance := by
  unfold VG.Impl.MlDsa.AArch64.Optimized.Paired.final finalCheckCode
  rw [finalPrefix_eq]
  have he : ([0,1].flatMap fun p => (List.range 8).flatMap fun j =>
      VG.Impl.MlDsa.AArch64.Optimized.Paired.check p j)=checkRunCode allChecks := by
    simp only [hCheck_eq]
    decide +kernel
  rw [he]
  simp only [List.append_assoc]
  rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

/-- Earlier z/h output writes leave the raw inverse source unchanged. -/
theorem finalPass_readPair (work out aux : Addr) (c : CheckConstants)
    (d : CheckData) {u k : Nat} (hu : u≤8) (hk : k<8)
    (hd : (⟨work,2048⟩ : Region).Disjoint ⟨out,2048⟩) :
    readPair (finalPassData work out aux c d u).mem (work+BitVec.ofNat 64 (16*k)) 128 =
      readPair d.mem (work+BitVec.ofNat 64 (16*k)) 128 := by
  exact readPair_workFrame hk (finalPass_frame work out aux c d hu)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hd)

/-- Each z/h iteration uses the same original transform result. -/
theorem finalPass_step (work out aux : Addr) (c : CheckConstants)
    (d : CheckData) {u : Nat} (hu : u<8)
    (hd : (⟨work,2048⟩ : Region).Disjoint ⟨out,2048⟩) :
    finalPassData work out aux c d (u+1)=
      checkRun (fun p => Inverse.rawFinalValues (readPair d.mem (work+BitVec.ofNat 64 (16*u)) 128 p))
        (out+BitVec.ofNat 64 (16*u)) (aux+BitVec.ofNat 64 (16*u)) c
        (finalPassData work out aux c d u) allChecks := by
  dsimp only [finalPassData]; rw [finalPass_readPair work out aux c d (by omega_using [hu]) hu hd]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedFinish`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlDsa.AArch64.Optimized.Response (finishValue hintFinishValue exec_umov_word)

def returnCode : List Instr :=
 [.umov .w .x0 .v30 0,.umov .w .x9 .v30 1,.logic .orr .w .x0 .x0 .x9,
 .umov .w .x9 .v30 2,.logic .orr .w .x0 .x0 .x9,.umov .w .x9 .v30 3,
 .logic .orr .w .x0 .x0 .x9,.addImm .w .x0 .x0 1] ++
 [.lsl .x .x0 .x0 32,
 .umov .w .x9 .v14 0,.umov .w .x10 .v14 1,.add .w .x9 .x9 .x10,
 .umov .w .x10 .v14 2,.add .w .x9 .x9 .x10,.umov .w .x10 .v14 3,
 .add .w .x9 .x9 .x10,.logic .orr .x .x0 .x0 .x9]
def restoreCode : List Instr := saved.zipIdx.map (fun (r,i) => .ldrq r .x2 (1920+16*i))

theorem finish_split : finish=returnCode++restoreCode := rfl

/-- Both polynomial norm flags are accumulated before returning. The hint
kernel returns the combined count in low32 and success in bit32. -/
theorem return_ok (s : State) :
    WP isa (.block (returnCode)) s fun t =>
      ((t.gpr .x0=hintFinishValue (s.v .v14) (s.v .v30) ∧ t.mem=s.mem) ∧ Keep [.x0,.x9,.x10] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  unfold returnCode hintFinishValue
  arun [exec_umov_word (i := 0) (hi := by decide),exec_umov_word (i := 1) (hi := by decide),
    exec_umov_word (i := 2) (hi := by decide),exec_umov_word (i := 3) (hi := by decide)]
  exact BitVec.or_comm _ _

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ## From `PairedExtra.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg VMem)
open VG.Impl.MlDsa.AArch64.Optimized.Paired

def extraSlots (off : Nat) : List (VReg × Nat) :=
  saved.zipIdx.map fun (r,i) => (r,off+16*i)

theorem save_code : save=(extraSlots 2048).map (fun p => Instr.strq p.1 .x0 p.2) := rfl
theorem restore_code : restoreCode=(extraSlots 1920).map (fun p => Instr.ldrq p.1 .x2 p.2) := rfl

theorem save_ok {s : State}
    (hr : ∀p∈extraSlots 2048,InRegions s.wr (s.gpr .x0+BitVec.ofNat 64 p.2) 16)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VMem s t (writeSlice (extraSlots 2048) (s.gpr .x0) s.v s.mem) →
      WP isa (.block rest) t Q) : WP isa (.block (save++rest)) s Q := by
  rw [save_code]
  exact store_many_ok _ _ (by decide) hr k

theorem restore_ok {s : State}
    (hr : ∀p∈extraSlots 1920,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 p.2) 16)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VChg saved s t →
      (∀p∈extraSlots 1920,t.v p.1=s.mem.read (s.gpr .x2+BitVec.ofNat 64 p.2) 16) →
      WP isa (.block rest) t Q) : WP isa (.block (restoreCode++rest)) s Q := by
  rw [restore_code]
  exact load_many_ok _ _ (by decide) (by decide) hr k

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedSavedMemory.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired

private theorem read_write_self (m : Mem) (a : Addr) (v : BitVec 128) :
    (m.write a 16 v).read a 16 = v := by
  simpa only [Mem.writeW,Mem.readW,BitVec.setWidth_eq] using
    Mem.readW_writeW_self m a 16 v (by decide)

theorem writeSlice_read_other (xs : List (VReg × Nat)) (base a : Addr)
    (v : VReg → BitVec 128) (m : Mem)
    (hs : ∀ p∈xs,Mem.Sep a 16 (base+BitVec.ofNat 64 p.2) 16) :
    (writeSlice xs base v m).read a 16=m.read a 16 := by
  induction xs generalizing m with
  | nil => rfl
  | cons p xs ih =>
    change (writeSlice xs base v (m.write (base+BitVec.ofNat 64 p.2) 16 (v p.1))).read a 16=_
    rw [ih _ (fun q hq => hs q (List.mem_cons_of_mem _ hq)),
      Mem.read_write_sep (hs p (by simp)) (by decide)]

theorem writeSlice_read_slot (xs : List (VReg × Nat)) (base : Addr)
    (v : VReg → BitVec 128) (m : Mem) (p : VReg × Nat) (hp : p∈xs)
    (hs : ∀ q∈xs,q≠p → Mem.Sep (base+BitVec.ofNat 64 p.2) 16
      (base+BitVec.ofNat 64 q.2) 16) :
    (writeSlice xs base v m).read (base+BitVec.ofNat 64 p.2) 16=v p.1 := by
  induction xs generalizing m with
  | nil => simp at hp
  | cons q xs ih =>
    change (writeSlice xs base v (m.write (base+BitVec.ofNat 64 q.2) 16 (v q.1))).read _ 16=_
    by_cases ht : p∈xs
    · exact ih _ ht (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    · have he : p=q := (List.mem_cons.mp hp).resolve_right ht
      subst q
      rw [writeSlice_read_other _ _ _ _ _ (fun r hr => hs r (List.mem_cons_of_mem _ hr)
        (by intro h; subst r; exact ht hr)),read_write_self]

theorem writeSlice_frame (xs : List (VReg × Nat)) (base : Addr)
    (v : VReg → BitVec 128) (m : Mem) (r : Region)
    (hc : ∀ p∈xs,r.Contains (base+BitVec.ofNat 64 p.2) 16) :
    Frame [r] m (writeSlice xs base v m) := by
  induction xs generalizing m with
  | nil => exact Frame.refl _ _
  | cons p xs ih =>
    change Frame [r] m (writeSlice xs base v (m.write (base+BitVec.ofNat 64 p.2) 16 (v p.1)))
    exact ((Frame.refl [r] m).write (List.mem_singleton_self _) _ (hc p (by simp))).trans
      (ih _ (fun q hq => hc q (List.mem_cons_of_mem _ hq)))

/-- An explicit index for each callee-saved vector. -/
def savedReg (i : Fin 8) : VReg := saved[i.val]!

theorem extraSlots_mem (off : Nat) (p : VReg × Nat) :
    p∈extraSlots off ↔ ∃ i : Fin 8,p=(savedReg i,off+16*i.val) := by
  have he : extraSlots off = (List.finRange 8).map (fun i => (savedReg i,off+16*i.val)) := rfl
  rw [he]
  simp only [List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,hi.symm⟩
  · rintro ⟨i,hi⟩; exact ⟨i,hi.symm⟩
end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedSaved.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired

/-- Saved full-width caller vectors at the end of the paired work buffer. -/
def Saved (m : Mem) (work : Addr) (v : VReg → BitVec 128) : Prop :=
  ∀ i : Fin 8,m.read (work+BitVec.ofNat 64 (2048+16*i.val)) 16=v (savedReg i)

theorem saved_after (m : Mem) (work : Addr) (v : VReg → BitVec 128) :
    Saved (writeSlice (extraSlots 2048) work v m) work v := by
  intro i
  refine writeSlice_read_slot _ _ _ _ (savedReg i,2048+16*i.val)
    ((extraSlots_mem _ _).mpr ⟨i,rfl⟩) ?_
  intro p hp hne
  obtain ⟨j,rfl⟩ := (extraSlots_mem _ _).mp hp
  have hij : i.val≠j.val := by
    intro he
    have he' : i=j := Fin.ext he
    subst j
    exact hne rfl
  exact Offset.sep work (by omega) (by omega_using []) (by omega_using [])

theorem saved_frame (m : Mem) (work : Addr) (v : VReg → BitVec 128) :
    Frame [⟨work+BitVec.ofNat 64 2048,128⟩] m (writeSlice (extraSlots 2048) work v m) := by
  refine writeSlice_frame _ _ _ _ _ ?_
  intro p hp
  obtain ⟨i,rfl⟩ := (extraSlots_mem _ _).mp hp
  exact Offset.contains work (e := 2048) (by omega_using []) (by omega_using []) (by decide)

theorem Saved.frame {m m' : Mem} {work : Addr} {v : VReg → BitVec 128}
    {rs : List Region} (h : Saved m work v) (hf : Frame rs m m')
    (hd : ∀r∈rs,(⟨work+BitVec.ofNat 64 2048,128⟩ : Region).Disjoint r) : Saved m' work v := by
  intro i
  have hc : (⟨work+BitVec.ofNat 64 2048,128⟩ : Region).Contains
      (work+BitVec.ofNat 64 (2048+16*i.val)) (128/8) :=
    Offset.contains work (e := 2048) (by omega_using []) (by omega_using []) (by decide)
  have he := hf.readW hc hd (by decide : 128/8<2^64)
  have hr : m'.read (work+BitVec.ofNat 64 (2048+16*i.val)) 16 =
      m.read (work+BitVec.ofNat 64 (2048+16*i.val)) 16 := by
    simpa only [Mem.readW,BitVec.setWidth_eq] using he
  exact hr.trans (h i)

/-- The inverse passes only write the first 2048 bytes of the work buffer. -/
theorem Saved.workFrame {m m' : Mem} {work : Addr} {v : VReg → BitVec 128}
    (h : Saved m work v) (hf : Frame [⟨work,2048⟩] m m') : Saved m' work v := by
  refine h.frame hf ?_
  intro r hr
  have he : r=⟨work,2048⟩ := List.mem_singleton.mp hr
  subst r
  exact Offset.disjoint_base work (d := 2048) (by decide) (by decide)

/-- At return x2 has advanced by 128 bytes, so restore offset1920 addresses the saved area. -/
theorem restore_saved {s : State} {work : Addr} {v : VReg → BitVec 128}
    (hx : s.gpr .x2=work+BitVec.ofNat 64 128) (hs : Saved s.mem work v)
    (hr : ∀p∈extraSlots 1920,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 p.2) 16)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VG.Proof.MlKem.AArch64.VChg saved s t →
      (∀r∈saved,t.v r=v r) → WP isa (.block rest) t Q) :
    WP isa (.block (restoreCode++rest)) s Q := by
  refine restore_ok hr fun t ht hv => k t ht ?_
  intro r hr'
  have hex : ∃ i : Fin 8,r=savedReg i := by
    have he : saved=(List.finRange 8).map savedReg := rfl
    rw [he] at hr'
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hr'
    exact ⟨i,hi.symm⟩
  obtain ⟨i,rfl⟩ := hex
  have hh := hv (savedReg i,1920+16*i.val) ((extraSlots_mem _ _).mpr ⟨i,rfl⟩)
  rw [hx,BitVec.add_assoc,← BitVec.ofNat_add] at hh
  have he : 128+(1920+16*i.val)=2048+16*i.val := by omega_using []
  simpa only [he,hs i] using hh

theorem save_saved {s : State}
    (hr : ∀p∈extraSlots 2048,InRegions s.wr (s.gpr .x0+BitVec.ofNat 64 p.2) 16)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VG.Proof.MlKem.AArch64.VMem s t
        (writeSlice (extraSlots 2048) (s.gpr .x0) s.v s.mem) →
      Saved t.mem (s.gpr .x0) s.v →
      Frame [⟨s.gpr .x0+BitVec.ofNat 64 2048,128⟩] s.mem t.mem →
      WP isa (.block rest) t Q) : WP isa (.block (save++rest)) s Q := by
  refine save_ok hr fun t ht => k t ht ?_ ?_
  · rw [ht.mem]; exact saved_after _ _ _
  · rw [ht.mem]; exact saved_frame _ _ _

theorem restore_preservedV {s₀ s : State} {work : Addr}
    (hx : s.gpr .x2=work+BitVec.ofNat 64 128) (hs : Saved s.mem work s₀.v)
    (hr : ∀p∈extraSlots 1920,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 p.2) 16)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VG.Proof.MlKem.AArch64.VChg saved s t →
      (∀r∈preservedV,(t.v r).extractLsb' 0 64=(s₀.v r).extractLsb' 0 64) →
      WP isa (.block rest) t Q) : WP isa (.block (restoreCode++rest)) s Q := by
  refine restore_saved hx hs hr fun t ht hv => k t ht ?_
  intro r hr'
  rw [hv r hr']
end VG.Proof.MlDsa.AArch64.Optimized.Paired

end
