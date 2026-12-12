module

public import Mathlib.Tactic.SetNotationForOrder
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Paired
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Loads
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFinalMemory
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import Batteries.Data.List.Lemmas
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
import VerifiedGarbage.Proof.MlKem.Arith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFirstMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFinalLoad
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductLoad
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseVec
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowWord
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFrame
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackMath
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFinish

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
