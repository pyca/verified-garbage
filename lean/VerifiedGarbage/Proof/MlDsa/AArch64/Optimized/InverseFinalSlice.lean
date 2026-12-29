module

import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Slice
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InversePackedRun
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Schedule
meta import VerifiedGarbage.Proof.Framework.Lit

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc groups layers finalRoot times)
open VG.Proof.MlKem.AArch64 (VChg VMem wp_vop wp_strq)

/-- What a slice of the last pass writes. -/
def finalRegs : List VReg := dataRegs++[.v27,.v28]

/-! ## The scale -/

/-- One lane of a vector, in every lane of another. -/
theorem dupLane_ok (d a : VReg) (j : Nat) (hj : j<4) {s : State} {rest : List Instr} {Q : State → Prop}
    (k : ∀ t, VChg [d] s t → (∀ e<4, vword (t.v d) e=vword (s.v a) j) → WP isa (.block rest) t Q) :
    WP isa (.block (.vop (.dupE .s4 d a j) :: rest)) s Q := by
  have he : (VOp.dupE .s4 d a j).eval s=some (d,
      VArr.s4.map2 (fun w _ _ => (s.v a).extractLsb' (w*j) w) 0 0) := by
    simp only [reduceVOpEval,VArr.esize,show 128/32=4 by decide,hj,ite_true]
  refine wp_vop he fun t h => k t h.chg fun e he => ?_
  rw [h.v,VG.AArch64.vword_map2 _ _ _ he]
  rfl

def scaleValues (v : Vector (BitVec 128) 8) : Vector (BitVec 128) 8 :=
  Vector.ofFn fun j => if j.val<4 then fastVector v[j.val] (fun _ => 16382) else v[j.val]

def ScaleRoots (s : State) : Prop :=
  vword (s.v .v30) 0=BitVec.ofInt 32 16382 ∧
  vword (s.v .v30) 1=BitVec.ofInt 32 (reciprocal 16382)

/-- Several vectors multiplied by one root, in turn. -/
theorem timesRun_ok {A : Alloc} (hA : AllocOk A) {zr br : VReg} {z : Nat → Int} (js : List (Fin 8))
    (hn : js.Nodup) {s : State} {rest : List Instr} {Q : State → Prop} (hz : RootIn s zr br z)
    (k : ∀ t, VChg dataRegs s t →
      (∀ j : Fin 8, t.v A.regs[j.val]=if j∈js then fastVector (s.v A.regs[j.val]) z else s.v A.regs[j.val]) →
      WP isa (.block rest) t Q) :
    WP isa (.block (js.flatMap (fun j => times A.regs[j.val] A.free zr br) ++ rest)) s Q := by
  induction js generalizing s with
  | nil => exact k s (VChg.refl _ _) (by simp)
  | cons i js ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    refine times_ok (hA.mem i) hA.free (hA.apart i) hz fun a ha hv => ?_
    have ha' : VChg dataRegs s a := VChg.sub_data ha (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hA.free
      · rw [List.mem_singleton.mp hr]; exact hA.mem i)
    refine ih hn (hz.frame ha') fun t ht hvt => k t ((ha'.trans ht).mono (by simp)) fun j => ?_
    rw [hvt j]
    by_cases hji : j=i
    · subst j
      simp only [hi,ite_false,List.mem_cons,true_or,ite_true]
      exact hv
    · have hr : A.regs[j.val]∉[A.free,A.regs[i.val]] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨hA.apart j,fun h => hji (hA.inj h)⟩
      simp only [List.mem_cons,hji,false_or,ha.get _ hr]

theorem scale_flat (A : Alloc) : VG.Impl.MlDsa.AArch64.Optimized.Inverse.scale A=
    .vop (.dupE .s4 .v27 .v30 0) :: .vop (.dupE .s4 .v28 .v30 1) ::
      ([0,1,2,3] : List (Fin 8)).flatMap (fun j => times A.regs[j.val] A.free .v27 .v28) := by rfl

theorem scale_ok {A : Alloc} (hA : AllocOk A)
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8}
    (hb : Bank s A.regs v) (hs : ScaleRoots s)
    (hq : ∀ e<4, vword (s.v .v31) e=8380417#32)
    (k : ∀ t, VChg finalRegs s t → Bank t A.regs (scaleValues v) → WP isa (.block rest) t Q) :
    WP isa (.block (VG.Impl.MlDsa.AArch64.Optimized.Inverse.scale A ++ rest)) s Q := by
  rw [scale_flat,List.cons_append,List.cons_append]
  refine dupLane_ok .v27 .v30 0 (by decide) fun a ha hz => ?_
  refine dupLane_ok .v28 .v30 1 (by decide) fun b hb' hr => ?_
  have hc : VChg [.v27,.v28] s b := ha.trans hb'
  have hroot : RootIn b .v27 .v28 (fun _ => 16382) := by
    refine ⟨by decide,by decide,fun e _ => by decide,fun e he => ?_,fun e he => ?_,fun e he => ?_⟩
    · rw [hb'.get .v27 (by decide),hz e he]
      exact hs.1
    · rw [hr e he,ha.get .v30 (by decide)]
      exact hs.2
    · rw [hc.get .v31 (by decide)]
      exact hq e he
  refine timesRun_ok hA [0,1,2,3] (by decide) hroot fun t ht hv => ?_
  refine k t ((hc.trans ht).mono (by decide)) fun j => ?_
  have hj : A.regs[j.val]∉[VReg.v27,.v28] := fun h =>
    (show ∀ r∈[VReg.v27,.v28], r∉dataRegs by decide) _ h (hA.mem j)
  change t.v A.regs[j.val]=(scaleValues v)[j.val]
  have hbj : s.v A.regs[j.val]=v[j.val] := hb j
  rw [hv j,hc.get _ hj,hbj]
  simp only [scaleValues,Vector.getElem_ofFn]
  have hm : j∈([0,1,2,3] : List (Fin 8)) ↔ j.val<4 :=
    (show ∀ j : Fin 8, j∈([0,1,2,3] : List (Fin 8)) ↔ j.val<4 by decide) j
  simp only [hm]

/-! ## The last pass's roots -/

def finalValue (i : Nat) : Nat :=
  if i<4 then VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (7-i)
  else if i<6 then VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (3-(i-4))
  else (VG.Impl.MlDsa.AArch64.Optimized.Inverse.z 1*16382)%8380417

def finalZ (i : Nat) (_e : Nat) : Int := finalValue i

/-- The first five groups' roots fill registers; the last two are lanes. -/
structure FinalRoots (s : State) : Prop where
  root : ∀ i : Fin 5, ∀ e<4, vword (s.v (finalRoot i.val).zr) e=BitVec.ofInt 32 (finalZ i.val 0)
  recip : ∀ i : Fin 5, ∀ e<4, vword (s.v (finalRoot i.val).br) e=BitVec.ofInt 32 (reciprocal (finalZ i.val 0))
  five : vword (s.v .v29) 0=BitVec.ofInt 32 (finalZ 5 0) ∧
    vword (s.v .v29) 1=BitVec.ofInt 32 (reciprocal (finalZ 5 0))
  six : vword (s.v .v30) 2=BitVec.ofInt 32 (finalZ 6 0) ∧
    vword (s.v .v30) 3=BitVec.ofInt 32 (reciprocal (finalZ 6 0))
  q : ∀ e<4, vword (s.v .v31) e=8380417#32

def finalConstants : List VReg :=
  [.v17,.v18,.v19,.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v29,.v30,.v31]

theorem finalRoot_regs : ∀ i : Fin 5, (finalRoot i.val).zr∈finalConstants ∧ (finalRoot i.val).br∈finalConstants ∧
    (finalRoot i.val).zr∉dataRegs ∧ (finalRoot i.val).br∉dataRegs := by decide +kernel

theorem FinalRoots.of_eq {s t : State} (h : FinalRoots s) (hv : ∀ r∈finalConstants, t.v r=s.v r) :
    FinalRoots t where
  root i := by rw [hv _ (finalRoot_regs i).1]; exact h.root i
  recip i := by rw [hv _ (finalRoot_regs i).2.1]; exact h.recip i
  five := by rw [hv .v29 (by decide)]; exact h.five
  six := by rw [hv .v30 (by decide)]; exact h.six
  q := by rw [hv .v31 (by decide)]; exact h.q

theorem FinalRoots.frame {s t : State} {vs : List VReg} (h : FinalRoots s)
    (hc : VChg vs s t) (hv : ∀ r∈finalConstants, r∉vs) : FinalRoots t :=
  h.of_eq fun r hr => hc.get r (hv r hr)

theorem finalZ_range (i e : Nat) : 0≤finalZ i e ∧ finalZ i e<8380417 := by
  have hz (j : Nat) : VG.Impl.MlDsa.AArch64.Optimized.Inverse.z j<8380417 := Nat.mod_lt _ (by decide)
  have hv : finalValue i<8380417 := by
    unfold finalValue
    repeat' split
    · exact hz _
    · exact hz _
    · exact Nat.mod_lt _ (by decide)
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr hv⟩

/-- A root and its reciprocal, copied from neighbouring lanes. -/
theorem laneRoot_ok (a : VReg) (j i : Nat) (hj : j+1<4) (ha : a≠.v27)
    {s : State} {rest : List Instr} {Q : State → Prop} (hf : FinalRoots s)
    (hz : vword (s.v a) j=BitVec.ofInt 32 (finalZ i 0))
    (hr : vword (s.v a) (j+1)=BitVec.ofInt 32 (reciprocal (finalZ i 0)))
    (k : ∀ t, VChg [.v27,.v28] s t → FinalRoots t → RootIn t .v27 .v28 (finalZ i) → WP isa (.block rest) t Q) :
    WP isa (.block (.vop (.dupE .s4 .v27 a j) :: .vop (.dupE .s4 .v28 a (j+1)) :: rest)) s Q := by
  refine dupLane_ok .v27 a j (by omega_using [hj]) fun b hb hbz => ?_
  refine dupLane_ok .v28 a (j+1) hj fun t ht htz => ?_
  have hc : VChg [.v27,.v28] s t := hb.trans ht
  have hft := hf.frame hc (by decide)
  refine k t hc hft ⟨by decide,by decide,fun e _ => finalZ_range i e,fun e he => ?_,fun e he => ?_,hft.q⟩
  · rw [ht.get .v27 (by decide),hbz e he]
    exact hz
  · rw [htz e he,hb.get a (by simpa using ha)]
    exact hr

def finalPlan : RootPlan where
  root := finalRoot
  clob := [.v27,.v28]
  value := finalZ
  invariant := FinalRoots
  apart := by decide
  stable hc hs := hs.frame hc (by decide)
  load_ok i s rest Q hs k := by
    by_cases hi : i.val<5
    · have hl : (finalRoot i.val).load=[] := (show ∀ i : Fin 5, (finalRoot i.val).load=[] by
        intro i; match i with | 0 | 1 | 2 | 3 | 4 => rfl) ⟨i.val,hi⟩
      rw [hl]
      have hr := finalRoot_regs ⟨i.val,hi⟩
      exact k s (VChg.refl _ _) hs ⟨hr.2.2.1,hr.2.2.2,fun e _ => finalZ_range i.val e,
        hs.root ⟨i.val,hi⟩,hs.recip ⟨i.val,hi⟩,hs.q⟩
    · have h2 : i=5 ∨ i=6 := by
        have := i.isLt
        rcases (show i.val=5 ∨ i.val=6 by omega_using [hi, this]) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases h2 with rfl | rfl
      · exact laneRoot_ok .v29 0 5 (by decide) (by decide) hs hs.five.1 hs.five.2 k
      · exact laneRoot_ok .v30 2 6 (by decide) (by decide) hs hs.six.1 hs.six.2 k

/-! ## Canonical representatives, and the stores -/

/-- The lanes' unsigned minimum. -/
def uminVector (x y : BitVec 128) : BitVec 128 :=
  VArr.s4.map2 (fun _ x y => if x.toNat≤y.toNat then x else y) x y

def raisedVector (v q : BitVec 128) : BitVec 128 := uminVector v (VArr.s4.map2 (fun _ x y => x+y) v q)

def canonicalVector (v q : BitVec 128) : BitVec 128 :=
  uminVector (raisedVector v q) (VArr.s4.map2 (fun _ x y => x-y) (raisedVector v q) q)

theorem canonical_ok {d t : VReg} (hdt : d≠t) (hd : d≠.v31) (ht : t≠.v31)
    {s : State} {rest : List Instr} {Q : State → Prop}
    (k : ∀ s', VChg [t,d] s s' → s'.v d=canonicalVector (s.v d) (s.v .v31) → WP isa (.block rest) s' Q) :
    WP isa (.block (VG.Impl.MlDsa.AArch64.Optimized.Inverse.canonical d t ++ rest)) s Q := by
  refine wp_vop (d := t) rfl fun s₁ h₁ => wp_vop (d := d) rfl fun s₂ h₂ =>
    wp_vop (d := t) rfl fun s₃ h₃ => wp_vop (d := d) rfl fun s₄ h₄ => ?_
  have e₂ : s₂.v d=raisedVector (s.v d) (s.v .v31) := by
    rw [h₂.v,h₁.v,h₁.get d hdt]
    rfl
  refine k s₄ (VChg.mono (((h₁.chg.trans h₂.chg).trans h₃.chg).trans h₄.chg) ?_) ?_
  · intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    grind only
  · rw [h₄.v,h₃.v,h₃.get d hdt,e₂,h₂.get .v31 (Ne.symm hd),h₁.get .v31 (Ne.symm ht)]
    rfl

theorem raisedVector_word (v q : BitVec 128) {e : Nat} (he : e<4)
    (hq : vword q e=8380417#32) : vword (raisedVector v q) e=raised (vword v e) := by
  rw [raisedVector,uminVector,VG.AArch64.vword_map2 _ _ _ he,umin_word,VG.AArch64.vword_map2 _ _ _ he,hq]
  rfl

theorem canonicalVector_word (v q : BitVec 128) {e : Nat} (he : e<4)
    (hq : vword q e=8380417#32) :
    vword (canonicalVector v q) e=canonicalWord (vword v e) := by
  rw [canonicalVector,uminVector,VG.AArch64.vword_map2 _ _ _ he,umin_word,
    VG.AArch64.vword_map2 _ _ _ he,hq,raisedVector_word _ _ he hq]
  rfl

def canonicalValues (v : Vector (BitVec 128) 8) (q : BitVec 128) : Vector (BitVec 128) 8 :=
  Vector.ofFn fun j => canonicalVector v[j.val] q

/-- Arithmetic and stores may be interleaved without weakening the final
register frame: memory is restored only in the intermediate witness. -/
theorem frame_store_trans {rs : List VReg} {s a b c t : State} {m₁ m₂ : Mem}
    (ha : VChg rs s a) (hb : VMem a b m₁)
    (hc : VChg rs b c) (ht : VMem c t m₂) :
    ∃ mid, VChg rs s mid ∧ VMem mid t m₂ := by
  refine ⟨{c with mem := s.mem},?_,?_⟩
  · refine ⟨?_,hc.gpr.trans (hb.gpr.trans ha.gpr),rfl,
      hc.rd.trans (hb.rd.trans ha.rd),hc.wr.trans (hb.wr.trans ha.wr),
      hc.sp.trans (hb.sp.trans ha.sp)⟩
    intro r hr
    change c.v r=s.v r
    rw [hc.get r hr,hb.v,ha.get r hr]
  · exact ⟨ht.gpr,ht.v,ht.mem,ht.rd,ht.wr,ht.sp⟩

def finalStoreCode (A : Alloc) (js : List (Fin 8)) : List Instr :=
  js.flatMap fun j => VG.Impl.MlDsa.AArch64.Optimized.Inverse.canonical A.regs[j.val] A.free ++
    [.strq A.regs[j.val] .x2 (128*j.val)]

def finalStoreMem (v : Vector (BitVec 128) 8) (q : BitVec 128) (p : Addr) (js : List (Fin 8)) (m : Mem) : Mem :=
  js.foldl (fun m j => m.write (p+BitVec.ofNat 64 (128*j.val)) 16 (canonicalVector v[j.val] q)) m

/-- Each vector is made canonical and stored before the next. -/
theorem finalStore_ok {A : Alloc} (hA : AllocOk A) (js : List (Fin 8)) (hn : js.Nodup)
    {s : State} {rest : List Instr} {Q : State → Prop}
    {v : Vector (BitVec 128) 8} (hb : ∀ j∈js, s.v A.regs[j.val]=v[j.val])
    (hw : ∀ i : Fin 8, InRegions s.wr (s.gpr .x2+BitVec.ofNat 64 (128*i.val)) 16)
    (k : ∀ t, (∃ mid, VChg dataRegs s mid ∧
        VMem mid t (finalStoreMem v (s.v .v31) (s.gpr .x2) js s.mem)) → WP isa (.block rest) t Q) :
    WP isa (.block (finalStoreCode A js ++ rest)) s Q := by
  induction js generalizing s with
  | nil => exact k s ⟨s,VChg.refl _ _,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  | cons i js ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have h31 {r : VReg} (hr : r∈dataRegs) : r≠.v31 := fun h => absurd (h ▸ hr) (by decide)
    simp only [finalStoreCode,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]
    refine canonical_ok (hA.apart i) (h31 (hA.mem i)) (h31 hA.free) fun a ha hv => ?_
    have ha' : VChg dataRegs s a := VChg.sub_data ha (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hA.free
      · rw [List.mem_singleton.mp hr]; exact hA.mem i)
    refine wp_strq (by omega_using []) rfl (by rw [ha.wr,ha.gpr]; exact hw i) fun b hm => ?_
    have hbv : b.v .v31=s.v .v31 := by rw [hm.v,ha'.get .v31 (by decide)]
    refine ih hn ?_ ?_ fun t ⟨mid,hmid,hmem⟩ => ?_
    · intro j hj
      have hji : j≠i := fun h => hi (h ▸ hj)
      rw [hm.v,ha.get _ (by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨hA.apart j,fun h => hji (hA.inj h)⟩)]
      exact hb j (List.mem_cons_of_mem _ hj)
    · simpa only [hm.wr,hm.gpr,ha.wr,ha.gpr] using hw
    · refine k t (frame_store_trans ha' hm hmid ?_)
      rw [hbv,hm.gpr,hm.mem,hv,hb i (by simp),ha.gpr,ha.mem] at hmem
      exact hmem

/-! ## One slice of the last pass -/

def finalLoads : List Instr := (bankLoads Alloc.first.regs 128).map (fun p => Instr.ldrq p.1 .x2 p.2)
def finalSliceCode : List Instr := finalLoads ++ layers finalRoot 0 .first groups ++
  VG.Impl.MlDsa.AArch64.Optimized.Inverse.scale Alloc.first.done ++
  finalStoreCode Alloc.first.done (List.finRange 8)
def finalAdvance : List Instr := [.addImm .x .x2 .x2 16,.subImm .x .x12 .x12 1]

def finalValues (v : Vector (BitVec 128) 8) (q : BitVec 128) : Vector (BitVec 128) 8 :=
  canonicalValues (scaleValues (runValues finalZ 0 7 v)) q

def finalSliceMem (s : State) : Mem :=
  writeBank (finalValues (readBank s.mem (s.gpr .x2) 128) (s.v .v31)) (s.gpr .x2) 128 s.mem

theorem finalStoreMem_bank (v : Vector (BitVec 128) 8) (q : BitVec 128) (p : Addr) (m : Mem) :
    finalStoreMem v q p (List.finRange 8) m=writeBank (canonicalValues v q) p 128 m := by
  simp only [finalStoreMem,writeBank,canonicalValues,Vector.getElem_ofFn]

/-- `finalSliceCode` in the order it runs in. -/
def finalSliceOrdered : List Instr :=
  VG.Impl.AArch64Schedule.schedule VG.Impl.MlDsa.AArch64.Optimized.Inverse.finalOrder finalSliceCode

theorem finalBody_eq : VG.Impl.MlDsa.AArch64.Optimized.Inverse.finalBody=
    finalSliceOrdered ++ finalAdvance := by rfl

private theorem finalOrder_ok : Schedule.ok .x2 VG.Impl.MlDsa.AArch64.Optimized.Inverse.finalOrder finalSliceCode=true := by
  lit_decide

theorem finalSlice_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (hf : FinalRoots s) (hs : ScaleRoots s)
    (hr : ∀ i : Fin 8, InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 (128*i.val)) 16)
    (hw : ∀ i : Fin 8, InRegions s.wr (s.gpr .x2+BitVec.ofNat 64 (128*i.val)) 16)
    (k : ∀ t, (∃ mid, VChg finalRegs s mid ∧ VMem mid t (finalSliceMem s)) → WP isa (.block rest) t Q) :
    WP isa (.block (finalSliceOrdered ++ rest)) s Q := by
  refine Schedule.WP.schedule finalOrder_ok ?_
  have ho : ∀ i : Fin 8, (128*i.val)%16=0 ∧ 128*i.val<65536 := by intro i; omega_using []
  have hsub : ((bankLoads Alloc.first.regs 128).map Prod.fst)⊆dataRegs := by decide +kernel
  have hrun : ∀ r∈dataRegs, r∈finalRegs := fun r hr => List.mem_append_left _ hr
  simp only [finalSliceCode,finalLoads,List.append_assoc]
  refine loadBank_ok Alloc.first.regs 128 .x2 AllocOk.first.inj ho hr fun a hload hbank => ?_
  have hload' := hload.mono hsub
  refine run_ok finalPlan AllocOk.first hbank (hf.frame hload' (by decide)) fun b hrunb hfb hb => ?_
  have hfb : FinalRoots b := hfb
  have hv30 : b.v .v30=s.v .v30 := by rw [hrunb.get .v30 (by decide),hload'.get .v30 (by decide)]
  have hsf : ScaleRoots b := by simpa only [ScaleRoots,hv30] using hs
  refine scale_ok AllocOk.first.done hb hsf hfb.q fun c hscale hc => ?_
  refine finalStore_ok AllocOk.first.done (List.finRange 8) (List.nodup_finRange 8) (fun j _ => hc j) ?_
    fun t ⟨d,hcanon,hm⟩ => ?_
  · simpa only [hscale.wr,hscale.gpr,hrunb.wr,hrunb.gpr,hload.wr,hload.gpr] using hw
  · have hframe : VChg finalRegs s d := VChg.mono (((hload'.trans hrunb).trans hscale).trans hcanon) (by
      intro r h
      simp only [List.mem_append] at h
      rcases h with ((h | h) | h) | h
      · exact hrun r h
      · exact List.mem_append.mpr h
      · exact h
      · exact hrun r h)
    have hm' : VMem d t (finalSliceMem s) := by
      simpa only [finalStoreMem_bank,show finalPlan.value=finalZ from rfl,finalSliceMem,finalValues,
        hscale.mem,hscale.gpr,hscale.get .v31 (by decide),hrunb.mem,hrunb.gpr,hrunb.get .v31 (by decide),
        hload.mem,hload.gpr,hload'.get .v31 (by decide)] using hm
    exact k t ⟨d,hframe,hm'⟩

end VG.Proof.MlDsa.AArch64.Optimized.Inverse
