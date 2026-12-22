module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
public import VerifiedGarbage.Proof.MlDsa.Local
public import VerifiedGarbage.Proof.Sha3.AArch64.Link
public import VerifiedGarbage.Proof.Framework.AArch64.Depth
public import VerifiedGarbage.Proof.Framework.AArch64.ModeSim
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejLit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParsePublic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejPrefix
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejThree
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejWideStep
public import VerifiedGarbage.Proof.MlDsa.Contract
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegSet
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.TaintSumGeneric
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejFourLoop
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejPhase
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejScalarLoop
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejSegmentLayout
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejWideLoop
import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
meta import Std.Tactic.BVDecide.Normalize.BitVec
meta import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Simd
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegSet
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.TaintSumGeneric
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejLit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParse
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParsePublic
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejPhase
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejScalarLoop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejSegmentLayout
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejThree
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejWideStep
meta import VerifiedGarbage.Proof.MlKem.Bits
meta import VerifiedGarbage.Proof.Sha3.AArch64.Sums

/-! ### `MlDsa.AArch64.Optimized.ResidentRejChoiceTiming`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def choicePublic (vs : List VReg) : VectorTaint.T :=
  (Taint.ofRegs [.x3,.x4,.x6,.x9],RegSet.ofList vs)

theorem fourChoice_ct : ConstantTime isa (fun _ => True)
    (VectorTaint.Agree (choicePublic [.v1]))
    (.ite (.zero .x .x6) (.block vectorAccept) (.block vectorReject)) :=
  VG.Taint.constantTime (A := VectorTaint.taint) (choicePublic [.v1])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem wideChoice_ct : ConstantTime isa (fun _ => True)
    (VectorTaint.Agree (choicePublic [.v16,.v17,.v18,.v19]))
    (.ite (.zero .x .x6) (.block wideAccept) (.block wideReject)) :=
  VG.Taint.constantTime (A := VectorTaint.taint) (choicePublic [.v16,.v17,.v18,.v19])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem vectorTry_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x2])) (.block vectorTry) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x2])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem wideTry_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x2])) (.block wideTry) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x2])
    (fun _ _ _ _ h => h) (by taint_decide)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

/-! ### `MlDsa.AArch64.Optimized.ResidentRejProbePublic`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def CandidatesEq (s t : State) (n : Nat) : Prop :=
  ∀j<n,candidate s.mem (s.gpr .x2+BitVec.ofNat 64 (3*j))=
    candidate t.mem (t.gpr .x2+BitVec.ofNat 64 (3*j))

theorem vector_eq_of_words {a b : BitVec 128}
    (h : ∀e<4,vword a e=vword b e) : a=b := by
  rw [← VG.AArch64.ofVWords_vword a,← VG.AArch64.ofVWords_vword b]
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]

theorem quarterValues_eq {s t : State} (hs : Constants s) (ht : Constants t)
    (he : CandidatesEq s t 16) {j : Nat} (hj : j<4) : quarterValues s j=quarterValues t j := by
  apply vector_eq_of_words
  intro e he4
  apply BitVec.eq_of_toNat_eq
  unfold quarterValues
  rw [candidates_word _ _ _ he4 (hs.mask e he4),candidates_word _ _ _ he4 (ht.mask e he4),
    Offset.add_add,Offset.add_add]
  rw [show 12*j+3*e=3*(4*j+e) by omega_using []]
  exact he _ (by omega_using [hj, he4])

theorem quarterMask_eq {s t : State} (hs : Constants s) (ht : Constants t)
    (he : CandidatesEq s t 16) : quarterMask (wideInitial s) 4=quarterMask (wideInitial t) 4 := by
  apply vector_eq_of_words
  intro e he4
  rw [quarterMask_word hs 4 he4,quarterMask_word ht 4 he4]
  congr 1
  apply propext
  have eqc (j : Nat) (hj : j<4) :
      candidate s.mem (s.gpr .x2+BitVec.ofNat 64 (12*j+3*e))=
      candidate t.mem (t.gpr .x2+BitVec.ofNat 64 (12*j+3*e)) := by
    rw [show 12*j+3*e=3*(4*j+e) by omega_using []]
    exact he _ (by omega_using [he4, hj])
  exact ⟨fun h j hj => by rw [← eqc j hj]; exact h j hj,
    fun h j hj => by rw [eqc j hj]; exact h j hj⟩

theorem fourDecoded_eq {s t : State} (hs : Constants s) (ht : Constants t)
    (he : CandidatesEq s t 4) :
    candidates (s.mem.read (s.gpr .x2) 16) (s.v .v4)=
    candidates (t.mem.read (t.gpr .x2) 16) (t.v .v4) := by
  apply vector_eq_of_words
  intro e he4
  apply BitVec.eq_of_toNat_eq
  rw [candidates_word _ _ _ he4 (hs.mask e he4),candidates_word _ _ _ he4 (ht.mask e he4)]
  exact he e he4

theorem modulusVector_eq {s t : State} (hs : Constants s) (ht : Constants t) : s.v .v5=t.v .v5 := by
  apply vector_eq_of_words
  intro e he
  rw [hs.modulus e he,ht.modulus e he]

theorem InputEq.candidate {σ τ : State} {b : Addr} {n j : Nat}
    (h : InputEq σ τ b n) (hj : j<n) :
    candidate σ.mem (b+BitVec.ofNat 64 (3*j))=candidate τ.mem (b+BitVec.ofNat 64 (3*j)) := by
  unfold ResidentRej.candidate
  have h1 : b+BitVec.ofNat 64 (3*j)+1=b+BitVec.ofNat 64 (3*j+1) := by bv_omega_arith
  have h2 : b+BitVec.ofNat 64 (3*j)+2=b+BitVec.ofNat 64 (3*j+2) := by bv_omega_arith
  rw [h1,h2,h _ (by omega_using [hj]),h _ (by omega_using [hj]),h _ (by omega_using [hj])]

theorem ParseInv.candidates_eq {σ τ s t : State} {b p : Addr} {n d k : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (he : InputEq σ τ b n) (ps : ParseInv σ b p n L d s) (pt : ParseInv τ b p n L d t)
    (hk : d+k≤n) : CandidatesEq s t k := by
  intro j hj
  rw [ps.candidate hs (by omega_using [hk, hj]),pt.candidate ht (by omega_using [hk, hj])]
  exact he.candidate (by omega_using [hk, hj])

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

/-! ## From `ResidentRejFourTiming.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def FourPublic (s t : State) : Prop :=
  Constants s ∧ Constants t ∧ CandidatesEq s t 4 ∧
  InRegions (s.rd++s.wr) (s.gpr .x2) 16 ∧ InRegions (t.rd++t.wr) (t.gpr .x2) 16 ∧
  VG.AArch64.Taint.Agree (Taint.ofRegs [.x2,.x3,.x4,.x9]) s t

theorem fourStep_relCT : RelCT isa FourPublic
    (.seq (.block vectorTry) (.ite (.zero .x .x6) (.block vectorAccept) (.block vectorReject)))
    (fun _ _ => True) := by
  intro s t tr ur s' t' hp es et
  obtain ⟨cs,ct,hcand,rs,rt,hpub⟩ := hp
  cases es with
  | seq ep ec =>
    cases et with
    | seq fp fc =>
      have hx (r : Reg) (hr : r∈[Reg.x2,.x3,.x4,.x9]) : s.gpr r=t.gpr r :=
        hpub.2 r (by simpa only [Taint.ofRegs,RegSet.mem_ofList] using hr)
      have htr := vectorTry_ct _ _ _ _ _ _ trivial trivial
        ⟨hpub.1,fun r hr => hx r (by
          simp only [Taint.ofRegs,RegSet.mem_ofList,List.mem_singleton] at hr
          subst r; simp)⟩ ep fp
      obtain ⟨_,a,ea,ha,ma,va,da,fa⟩ := vectorTry_ok rs cs.index
      obtain ⟨_,b,eb,hb,mb,vb,db,fb⟩ := vectorTry_ok rt ct.index
      have hd := fourDecoded_eq cs ct hcand
      have hf : a.gpr .x6=b.gpr .x6 := by
        rw [fa,fb,hd,modulusVector_eq cs ct,cs.ones,ct.ones]
      obtain ⟨_,rfl⟩ := Exec.det ep ea
      obtain ⟨_,rfl⟩ := Exec.det fp eb
      have hc := fourChoice_ct _ _ _ _ _ _ trivial trivial ?_ ec fc
      · exact ⟨by rw [htr,hc],trivial⟩
      · refine ⟨⟨ha.sp.trans (hpub.1.trans hb.sp.symm),?_⟩,?_⟩
        · intro r hr
          simp only [choicePublic,Taint.ofRegs,RegSet.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · rw [ha.get .x3,hb.get .x3]; exact hx .x3 (by simp)
          · rw [ha.get .x4,hb.get .x4]; exact hx .x4 (by simp)
          · exact hf
          · rw [ha.get .x9,hb.get .x9]; exact hx .x9 (by simp)
        · intro v hv
          simp only [choicePublic,RegSet.mem_ofList,List.mem_singleton] at hv
          subst v
          rw [da,db,hd]

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejWideTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def WidePublic (s t : State) : Prop :=
  Constants s ∧ Constants t ∧ CandidatesEq s t 16 ∧
  (∀j<4,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 (12*j)) 16) ∧
  (∀j<4,InRegions (t.rd++t.wr) (t.gpr .x2+BitVec.ofNat 64 (12*j)) 16) ∧
  VG.AArch64.Taint.Agree (Taint.ofRegs [.x2,.x3,.x4,.x9]) s t

theorem wideStep_relCT : RelCT isa WidePublic
    (.seq (.block wideTry) (.ite (.zero .x .x6) (.block wideAccept) (.block wideReject)))
    (fun _ _ => True) := by
  intro s t tr ur s' t' hp es et
  obtain ⟨cs,ct,hcand,rs,rt,hpub⟩ := hp
  cases es with
  | seq ep ec =>
    cases et with
    | seq fp fc =>
      have hx (r : Reg) (hr : r∈[Reg.x2,.x3,.x4,.x9]) : s.gpr r=t.gpr r :=
        hpub.2 r (by simpa only [Taint.ofRegs,RegSet.mem_ofList] using hr)
      have htr := wideTry_ct _ _ _ _ _ _ trivial trivial
        ⟨hpub.1,fun r hr => hx r (by
          simp only [Taint.ofRegs,RegSet.mem_ofList,List.mem_singleton] at hr
          subst r; simp)⟩ ep fp
      obtain ⟨_,a,ea,haf,da,fa⟩ := wideTry_ok cs.index rs
      have ha := haf.only
      obtain ⟨_,b,eb,hbf,db,fb⟩ := wideTry_ok ct.index rt
      have hb := hbf.only
      have hd := quarterMask_eq cs ct hcand
      have hf : a.gpr .x6=b.gpr .x6 := by
        rw [fa,fb,hd,cs.ones,ct.ones]
      obtain ⟨_,rfl⟩ := Exec.det ep ea
      obtain ⟨_,rfl⟩ := Exec.det fp eb
      have hc := wideChoice_ct _ _ _ _ _ _ trivial trivial ?_ ec fc
      · exact ⟨by rw [htr,hc],trivial⟩
      · refine ⟨⟨ha.sp.trans (hpub.1.trans hb.sp.symm),?_⟩,?_⟩
        · intro r hr
          simp only [choicePublic,Taint.ofRegs,RegSet.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · rw [ha.get .x3,hb.get .x3]; exact hx .x3 (by simp)
          · rw [ha.get .x4,hb.get .x4]; exact hx .x4 (by simp)
          · exact hf
          · rw [ha.get .x9,hb.get .x9]; exact hx .x9 (by simp)
        · intro v hv
          simp only [choicePublic,RegSet.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] at hv
          have hh (j : Nat) (hj : j<4) := (da j hj).trans ((quarterValues_eq cs ct hcand hj).trans (db j hj).symm)
          rcases hv with rfl | rfl | rfl | rfl
          · exact hh 0 (by decide)
          · exact hh 1 (by decide)
          · exact hh 2 (by decide)
          · exact hh 3 (by decide)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejBodyTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

private theorem keep_sp {P : State → State → Prop} {c : Prog isa}
    (h : RelCT isa P c (fun _ _ => True)) (hp : ∀s t,P s t → s.sp=t.sp) :
    RelCT isa P c (fun s t => s.sp=t.sp) := by
  intro s t tr ur s' t' hab es et
  exact ⟨(h _ _ _ _ _ _ hab es et).1,(AArch64.Exec.sp es).trans ((hp _ _ hab).trans (AArch64.Exec.sp et).symm)⟩

theorem fourBody_relCT : RelCT isa FourPublic vectorBody (fun _ _ => True) := by
  unfold vectorBody
  apply RelCT.assoc
  apply RelCT.seq (keep_sp fourStep_relCT (fun _ _ h => h.2.2.2.2.2.1))
  exact RelCT.taint (A := taint) (Taint.ofRegs [])
    (fun _ _ h => ⟨h,by simp [Taint.ofRegs,RegSet.mem_ofList]⟩) (by taint_decide)

theorem wideBody_relCT : RelCT isa WidePublic wideBody (fun _ _ => True) := by
  unfold wideBody
  apply RelCT.assoc
  apply RelCT.seq (keep_sp wideStep_relCT (fun _ _ h => h.2.2.2.2.2.1))
  exact RelCT.taint (A := taint) (Taint.ofRegs [])
    (fun _ _ h => ⟨h,by simp [Taint.ofRegs,RegSet.mem_ofList]⟩) (by taint_decide)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## MlDsa.AArch64.Optimized.ResidentRejFourLoopTiming -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (eval_nonzero)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

private theorem four_public {σ τ s t : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hd : d+4≤n)
    (ps : ParseInv σ b p n L d s) (pt : ParseInv τ b p n L d t) : FourPublic s t := by
  have hp := ps.publicRegs hm hsp pt
  refine ⟨ps.constants,pt.constants,ps.candidates_eq hs ht hm pt hd,?_,?_,hp.1,?_⟩
  · rw [ps.keep.rd,ps.keep.wr,ps.x2]; exact hs.read16 _ (by omega_using [hd])
  · rw [pt.keep.rd,pt.keep.wr,pt.x2]; exact ht.read16 _ (by omega_using [hd])
  · intro r hr'
    simp only [Taint.ofRegs,RegSet.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact hp.2 .x2 (by simp)
    · exact hp.2 .x3 (by simp)
    · exact hp.2 .x4 (by simp)
    · exact BitVec.eq_of_toNat_eq (ps.constants.qreg.trans pt.constants.qreg.symm)

theorem fourLoopStep_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hd : d+4≤n)
    (hc : (parsed σ b L d).length+4≤256) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t ∧
        s.gpr .x17=4 ∧ t.gpr .x17=4)
      vectorBody (fun s t => ParseInv σ b p n L (d+4) s ∧ ParseInv τ b p n L (d+4) t ∧
        s.gpr .x17=4 ∧ t.gpr .x17=4 ∧
        s.gpr .x16=(if 4≤256-(parsed σ b L (d+4)).length then s.gpr .x5 else 0) ∧
        t.gpr .x16=s.gpr .x16) := by
  intro s t tr ur s' t' hp es et
  have htr := (fourBody_relCT _ _ _ _ _ _ (four_public hs ht hm hsp hd hp.1 hp.2.1) es et).1
  obtain ⟨_,a,ea,ha,h17a,hga⟩ := fourLoopStep_ok hs hp.1 hp.2.2.1 hd hc
  obtain ⟨_,b,eb,hb,h17b,hgb⟩ := fourLoopStep_ok ht hp.2.1 hp.2.2.2 hd
    (by rw [← parsed_eq hm (by omega_using [hd]) L]; exact hc)
  obtain ⟨_,rfl⟩ := Exec.det es ea
  obtain ⟨_,rfl⟩ := Exec.det et eb
  refine ⟨htr,ha,hb,h17a,h17b,hga,?_⟩
  have hx5 := (ha.publicRegs hm hsp hb).2 .x5 (by simp)
  rw [hgb,hga,parsed_eq hm hd L,hx5]

theorem fourLoop_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hd : d+4≤n) (hmod : d%4=n%4)
    (hc : (parsed σ b L d).length+4≤256) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t ∧
        s.gpr .x17=4 ∧ t.gpr .x17=4)
      (.loop vectorBody (.nonzero .x .x16))
      (fun s t => ∃j,ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t) := by
  let I := fun m s t => ∃j,j+4≤n ∧ (parsed σ b L j).length+4≤256 ∧ j%4=n%4 ∧ n-j=m ∧
    ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t ∧ s.gpr .x17=4 ∧ t.gpr .x17=4
  have hstep : ∀m,RelCT isa (I m) vectorBody
      (fun s t => isa.eval (.nonzero .x .x16) s=isa.eval (.nonzero .x .x16) t ∧
        (isa.eval (.nonzero .x .x16) s=some false →
          ∃j,ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t) ∧
        (isa.eval (.nonzero .x .x16) s=some true → ∃m'<m,I m' s t)) := by
    intro m s t tr ur s' t' hp es et
    obtain ⟨j,hj,hc',hmod',rfl,hp⟩ := hp
    obtain ⟨htrace,ha,hb,h17a,h17b,hga,heq⟩ := fourLoopStep_relCT hs ht hm hsp hj hc' _ _ _ _ _ _ hp es et
    refine ⟨htrace,by rw [eval_nonzero,eval_nonzero,heq],fun _ => ⟨j+4,ha,hb⟩,?_⟩
    intro hcontinue
    have hnext : 4≤256-(parsed σ b L (j+4)).length := by
      by_contra hn
      rw [eval_nonzero,hga,ite_eq_right hn] at hcontinue
      contradiction
    have h5 : (s'.gpr .x5).toNat≠0 := by
      intro hz
      have hx : s'.gpr .x5=0#64 := BitVec.eq_of_toNat_eq hz
      rw [eval_nonzero,hga,ite_eq_left hnext,hx] at hcontinue
      contradiction
    rw [ha.x5] at h5
    exact ⟨n-(j+4),by omega_using [hj],j+4,by omega_using [hmod', h5],by omega_using [hnext],by omega_using [hmod'],rfl,ha,hb,h17a,h17b⟩
  exact (RelCT.loop I hstep (n-d)).mono
    (fun _ _ hp => ⟨d,hd,hc,hmod,rfl,hp⟩) (fun _ _ h => h)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## MlDsa.AArch64.Optimized.ResidentRejPublic -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.AArch64.Sample.Rej4 (F)

def Pub (v : Nat) (s t : State) : Prop :=
  seedP s=seedP t ∧ aP s=aP t ∧ scr s=scr t ∧ s.sp=t.sp ∧
    bytesAt s.mem (seedP s) (34*v)=bytesAt t.mem (seedP t) (34*v)

theorem Pub.seed {v k : Nat} {σ τ : State} (h : Pub v σ τ) (hk : k<v) : B σ k=B τ k := by
  change Proof.MlDsa.seed4 σ.mem (seedP σ) k=Proof.MlDsa.seed4 τ.mem (seedP τ) k
  unfold Proof.MlDsa.seed4
  rw [← VG.Proof.MlKem.bytesAt_slice σ.mem (seedP σ) (show 34*k+34≤34*v by omega_using [hk]),
    ← VG.Proof.MlKem.bytesAt_slice τ.mem (seedP τ) (show 34*k+34≤34*v by omega_using [hk]),h.2.2.2.2]

theorem Pub.byte {v k : Nat} {σ τ : State} (h : Pub v σ τ) (hk : k<v) (i : Nat) : F σ k i=F τ k i := by
  unfold F
  exact congrArg (fun xs => (Spec.MlDsa.G xs 1008).getD i 0) (h.seed hk)

theorem Pub.prefix {v k : Nat} {σ τ : State} (h : Pub v σ τ) (hk : k<v) (n : Nat) :
    prefixRow σ k n=prefixRow τ k n := by
  have he : streamBytes σ k 0 n=streamBytes τ k 0 n := by
    unfold streamBytes
    apply List.map_congr_left
    intro i hi
    exact h.byte hk _
  exact congrArg (VG.Proof.MlDsa.Sample.rnFold []) he

theorem Pub.buf {v : Nat} {σ τ : State} (h : Pub v σ τ) (k : Nat) : bufP σ k=bufP τ k := by
  change scr σ+BitVec.ofNat 64 (840+1008*k)=scr τ+BitVec.ofNat 64 (840+1008*k)
  rw [h.2.2.1]

theorem Pub.poly {v : Nat} {σ τ : State} (h : Pub v σ τ) (k : Nat) : polyP σ k=polyP τ k := by
  unfold polyP
  rw [h.2.1]

theorem rows_input_eq {v blocks k off n : Nat} {σ τ s t : State}
    {L R : Nat → List VG.Spec.MlDsa.Zq} (hp : Pub v σ τ)
    (hs : Rows v blocks σ L s) (ht : Rows v blocks τ R t)
    (hk : k<v) (hn : off+3*n≤168*blocks) :
    InputEq s t (bufP σ k+BitVec.ofNat 64 off) n := by
  intro i hi
  rw [Offset.add_add,hs.bytes k hk _ (by omega_using [hn, hi]),hp.buf k,ht.bytes k hk _ (by omega_using [hn, hi])]
  exact hp.byte hk _

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## MlDsa.AArch64.Optimized.ResidentRejWideLoopTiming -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (eval_nonzero)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

private theorem wide_public {σ τ s t : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hd : d+16≤n)
    (ps : ParseInv σ b p n L d s) (pt : ParseInv τ b p n L d t) : WidePublic s t := by
  have hr {σ s : State} (hl : StreamLayout σ b p n) (h : ParseInv σ b p n L d s) :
      ∀j<4,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 (12*j)) 16 := by
    intro j hj
    rw [h.keep.rd,h.keep.wr,h.x2,Offset.add_add,show 3*d+12*j=3*(d+4*j) by omega_using []]
    exact hl.read16 _ (by omega_using [hd, hj])
  have hp := ps.publicRegs hm hsp pt
  refine ⟨ps.constants,pt.constants,ps.candidates_eq hs ht hm pt hd,hr hs ps,hr ht pt,hp.1,?_⟩
  intro r hr'
  simp only [Taint.ofRegs,RegSet.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · exact hp.2 .x2 (by simp)
  · exact hp.2 .x3 (by simp)
  · exact hp.2 .x4 (by simp)
  · exact BitVec.eq_of_toNat_eq (ps.constants.qreg.trans pt.constants.qreg.symm)

theorem wideLoopStep_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hd : d+16≤n)
    (hc : (parsed σ b L d).length+16≤256) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t ∧
        s.gpr .x17=16 ∧ t.gpr .x17=16)
      wideBody (fun s t => ParseInv σ b p n L (d+16) s ∧ ParseInv τ b p n L (d+16) t ∧
        s.gpr .x17=16 ∧ t.gpr .x17=16 ∧
        s.gpr .x16=(if 16≤256-(parsed σ b L (d+16)).length ∧ 16≤n-(d+16) then 16 else 0) ∧
        t.gpr .x16=s.gpr .x16) := by
  intro s t tr ur s' t' hp es et
  have htr := (wideBody_relCT _ _ _ _ _ _ (wide_public hs ht hm hsp hd hp.1 hp.2.1) es et).1
  obtain ⟨_,a,ea,ha,h17a,hga⟩ := wideLoopStep_ok hs hp.1 hp.2.2.1 hd hc
  obtain ⟨_,b,eb,hb,h17b,hgb⟩ := wideLoopStep_ok ht hp.2.1 hp.2.2.2 hd
    (by rw [← parsed_eq hm (by omega_using [hd]) L]; exact hc)
  obtain ⟨_,rfl⟩ := Exec.det es ea
  obtain ⟨_,rfl⟩ := Exec.det et eb
  refine ⟨htr,ha,hb,h17a,h17b,hga,?_⟩
  rw [hgb,hga,parsed_eq hm hd L]

theorem wideLoop_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hd : d+16≤n)
    (hc : (parsed σ b L d).length+16≤256) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t ∧
        s.gpr .x17=16 ∧ t.gpr .x17=16)
      (.loop wideBody (.nonzero .x .x16))
      (fun s t => ∃j,ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t ∧ j%4=d%4) := by
  let I := fun m s t => ∃j,j+16≤n ∧ (parsed σ b L j).length+16≤256 ∧ j%4=d%4 ∧ n-j=m ∧
    ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t ∧ s.gpr .x17=16 ∧ t.gpr .x17=16
  have hstep : ∀m,RelCT isa (I m) wideBody
      (fun s t => isa.eval (.nonzero .x .x16) s=isa.eval (.nonzero .x .x16) t ∧
        (isa.eval (.nonzero .x .x16) s=some false →
          ∃j,ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t ∧ j%4=d%4) ∧
        (isa.eval (.nonzero .x .x16) s=some true → ∃m'<m,I m' s t)) := by
    intro m s t tr ur s' t' hp es et
    obtain ⟨j,hj,hc',hjmod,rfl,hp⟩ := hp
    obtain ⟨htrace,ha,hb,h17a,h17b,hga,heq⟩ := wideLoopStep_relCT hs ht hm hsp hj hc' _ _ _ _ _ _ hp es et
    refine ⟨htrace,by rw [eval_nonzero,eval_nonzero,heq],fun _ => ⟨j+16,ha,hb,by omega_using [hjmod]⟩,?_⟩
    intro hcontinue
    have hnext : 16≤256-(parsed σ b L (j+16)).length ∧ 16≤n-(j+16) := by
      by_contra hn
      rw [eval_nonzero,hga,ite_eq_right hn] at hcontinue
      contradiction
    exact ⟨n-(j+16),by omega_using [hj],j+16,by omega_using [hnext],by omega_using [hnext],by omega_using [hjmod],rfl,ha,hb,h17a,h17b⟩
  exact (RelCT.loop I hstep (n-d)).mono
    (fun _ _ hp => ⟨d,hd,hc,rfl,rfl,hp⟩) (fun _ _ h => h)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! # ML-DSA on AArch64: three polynomials of the matrix at a time leak only their seeds -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Sample
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

/-- Extraction may overread ignored bytes.  Its trace depends only on the input
and output cursors; candidate equality is re-established from the functional
three-byte extraction theorem before the next loop decision. -/
theorem scalarStep_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (VG.AArch64.Taint.ofRegs [.x2,.x3]))
    (.block (scalarChunk++rnAccept++([.mul .x .x16 .x4 .x5] : List Instr))) :=
  VG.Taint.constantTime (A := taint) (VG.AArch64.Taint.ofRegs [.x2,.x3])
    (fun _ _ _ _ h => h) (by taint_decide)

/-- Both executions take the same scalar iteration from equal meaningful input,
even when their original output buffers and ignored overread bytes differ. -/
theorem scalarLoopStep_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hd : d<n)
    (hc : (parsed σ b L d).length<256) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t)
      (.block (scalarChunk++rnAccept++([.mul .x .x16 .x4 .x5] : List Instr)))
      (fun s t => ParseInv σ b p n L (d+1) s ∧ ParseInv τ b p n L (d+1) t ∧
        s.gpr .x16=t.gpr .x16 ∧ s.gpr .x16=s.gpr .x4*s.gpr .x5 ∧
        t.gpr .x16=t.gpr .x4*t.gpr .x5) := by
  intro s t tr ur s' t' hp es et
  have he := hp.1.publicRegs hm hsp hp.2
  have ht' := scalarStep_ct s t tr ur s' t' trivial trivial
    ⟨he.1,fun r hr => he.2 r (by
      simp only [VG.AArch64.Taint.ofRegs,RegSet.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> simp)⟩ es et
  obtain ⟨_,u,eu,hu⟩ := scalarLoopStep_ok hs hp.1 hd hc
  obtain ⟨_,v,ev,hv⟩ := scalarLoopStep_ok ht hp.2 hd (by rw [← parsed_eq hm (by omega_arith) L]; exact hc)
  obtain ⟨_,rfl⟩ := Exec.det es eu
  obtain ⟨_,rfl⟩ := Exec.det et ev
  have hg := hu.1.publicRegs hm hsp hv.1
  exact ⟨ht',hu.1,hv.1,(by rw [hu.2,hv.2,hg.2 .x4 (by simp),hg.2 .x5 (by simp)]),hu.2,hv.2⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (eval_zero)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def WideReady (σ : State) (b p : Addr) (n d : Nat) (L : List VG.Spec.MlDsa.Zq) (s : State) : Prop :=
  ParseInv σ b p n L d s ∧ s.gpr .x17=16 ∧
    s.gpr .x16=(if 16≤(s.gpr .x4).toNat ∧ 16≤(s.gpr .x5).toNat then 16 else 0)

theorem widePhase_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) :
    RelCT isa (fun s t => WideReady σ b p n d L s ∧ WideReady τ b p n d L t)
      (.ite (.zero .x .x16) (.block []) (.loop wideBody (.nonzero .x .x16)))
      (fun s t => ∃j,ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t ∧ j%4=d%4) := by
  apply RelCT.ite
  · intro s t hp
    have hr := hp.1.1.publicRegs hm hsp hp.2.1
    rw [eval_zero,eval_zero,hp.1.2.2,hp.2.2.2,hr.2 .x4 (by simp),hr.2 .x5 (by simp)]
  · exact RelCT.block_nil (fun _ _ hp => ⟨d,hp.1.1.1,hp.1.2.1,rfl⟩)
  · intro s t tr ur s' t' hp es et
    have hg := hp.1.1.2.2
    rw [hp.1.1.1.x4,hp.1.1.1.x5] at hg
    have hgood : 16≤256-(parsed σ b L d).length ∧ 16≤n-d := by
      by_contra hn
      have he := hp.2
      rw [eval_zero,hg,ite_eq_right hn] at he
      contradiction
    exact wideLoop_relCT hs ht hm hsp (by omega_arith) (by omega_arith) _ _ _ _ _ _
      ⟨hp.1.1.1,hp.1.2.1,hp.1.1.2.1,hp.1.2.2.1⟩ es et

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (eval_zero)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def FourReady (σ : State) (b p : Addr) (n d : Nat) (L : List VG.Spec.MlDsa.Zq) (s : State) : Prop :=
  ParseInv σ b p n L d s ∧ s.gpr .x17=4 ∧
    s.gpr .x16=(if 4≤(s.gpr .x4).toNat then s.gpr .x5 else 0)

theorem fourPhase_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hmod : d%4=n%4) :
    RelCT isa (fun s t => FourReady σ b p n d L s ∧ FourReady τ b p n d L t)
      (.ite (.zero .x .x16) (.block []) (.loop vectorBody (.nonzero .x .x16)))
      (fun s t => ∃j,ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t  ) := by
  apply RelCT.ite
  · intro s t hp
    have hr := hp.1.1.publicRegs hm hsp hp.2.1
    rw [eval_zero,eval_zero,hp.1.2.2,hp.2.2.2,hr.2 .x4 (by simp),hr.2 .x5 (by simp)]
  · exact RelCT.block_nil (fun _ _ hp => ⟨d,hp.1.1.1,hp.1.2.1⟩)
  · intro s t tr ur s' t' hp es et
    have hg := hp.1.1.2.2
    rw [hp.1.1.1.x4] at hg
    have hcap : 4≤256-(parsed σ b L d).length := by
      by_contra hn
      have he := hp.2
      rw [eval_zero,hg,ite_eq_right hn] at he
      contradiction
    have hcount : n-d≠0 := by
      intro hn
      have hx : s.gpr .x5=0#64 := BitVec.eq_of_toNat_eq (hp.1.1.1.x5.trans hn)
      have he := hp.2
      rw [eval_zero,hg,ite_eq_left hcap,hx] at he
      contradiction
    have hb := hp.1.1.1.bound
    exact fourLoop_relCT hs ht hm hsp (by omega_arith) hmod (by omega_arith) _ _ _ _ _ _
      ⟨hp.1.1.1,hp.1.2.1,hp.1.1.2.1,hp.1.2.2.1⟩ es et

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (eval_nonzero)
open VG.Impl.MlDsa.AArch64.Sample
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

private theorem guard_nonzero {s : State} (he : isa.eval (.nonzero .x .x16) s=some true)
    (hg : s.gpr .x16=s.gpr .x4*s.gpr .x5) :
    (s.gpr .x4).toNat≠0 ∧ (s.gpr .x5).toNat≠0 := by
  have hn : s.gpr .x16≠0#64 := by
    intro hz
    rw [eval_nonzero,hz] at he
    contradiction
  constructor
  · intro hz
    have hx : s.gpr .x4=0#64 := BitVec.eq_of_toNat_eq hz
    apply hn
    rw [hg,hx,BitVec.zero_mul]
  · intro hz
    have hx : s.gpr .x5=0#64 := BitVec.eq_of_toNat_eq hz
    apply hn
    rw [hg,hx,BitVec.mul_zero]

theorem scalarLoop_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hd : d<n)
    (hc : (parsed σ b L d).length<256) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t)
      (.loop (.block (scalarChunk++rnAccept++([.mul .x .x16 .x4 .x5] : List Instr)))
        (.nonzero .x .x16)) (fun _ _ => True) := by
  let I := fun m s t => ∃j,j<n ∧ (parsed σ b L j).length<256 ∧ n-j=m ∧
    ParseInv σ b p n L j s ∧ ParseInv τ b p n L j t
  have hstep : ∀m,RelCT isa (I m)
      (.block (scalarChunk++rnAccept++([.mul .x .x16 .x4 .x5] : List Instr)))
      (fun s t => isa.eval (.nonzero .x .x16) s=isa.eval (.nonzero .x .x16) t ∧
        (isa.eval (.nonzero .x .x16) s=some false → True) ∧
        (isa.eval (.nonzero .x .x16) s=some true → ∃m'<m,I m' s t)) := by
    intro m s t tr ur s' t' hp es et
    obtain ⟨j,hj,hc',rfl,hp⟩ := hp
    obtain ⟨htrace,ha,hb,heq,hga,hgb⟩ := scalarLoopStep_relCT hs ht hm hsp hj hc' _ _ _ _ _ _ hp es et
    refine ⟨htrace,by rw [eval_nonzero,eval_nonzero,heq],fun _ => trivial,?_⟩
    intro hcontinue
    obtain ⟨h4,h5⟩ := guard_nonzero hcontinue hga
    rw [ha.x4] at h4
    rw [ha.x5] at h5
    have hj' : j+1<n := by have := ha.bound; omega_arith
    have hc'' : (parsed σ b L (j+1)).length<256 := by omega_arith
    exact ⟨n-(j+1),by omega_arith,j+1,hj',hc'',rfl,ha,hb⟩
  exact (RelCT.loop I hstep (n-d)).mono
    (fun _ _ hp => ⟨d,hd,hc,rfl,hp⟩) (fun _ _ h => h)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def ScalarReady (σ : State) (b p : Addr) (n d : Nat) (L : List VG.Spec.MlDsa.Zq) (s : State) : Prop :=
  ParseInv σ b p n L d s ∧ s.gpr .x16=s.gpr .x4*s.gpr .x5

theorem scalarBranch_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) :
    RelCT isa (fun s t => ScalarReady σ b p n d L s ∧ ScalarReady τ b p n d L t)
      (.ite (.zero .x .x16) (.block []) scalarLoop) (fun _ _ => True) := by
  apply RelCT.ite
  · intro s t hp
    have hr := hp.1.1.publicRegs hm hsp hp.2.1
    rw [eval_zero,eval_zero,hp.1.2,hp.2.2,hr.2 .x4 (by simp),hr.2 .x5 (by simp)]
  · exact RelCT.block_nil (fun _ _ _ => trivial)
  · intro s t tr ur s' t' hp es et
    have hnonzero : s.gpr .x16≠0#64 := by
      intro hz
      have hh := hp.2
      rw [eval_zero,hz] at hh
      contradiction
    have h4 : (s.gpr .x4).toNat≠0 := by
      intro hz
      apply hnonzero
      rw [hp.1.1.2,show s.gpr .x4=0#64 from BitVec.eq_of_toNat_eq hz,BitVec.zero_mul]
    have h5 : (s.gpr .x5).toNat≠0 := by
      intro hz
      apply hnonzero
      rw [hp.1.1.2,show s.gpr .x5=0#64 from BitVec.eq_of_toNat_eq hz,BitVec.mul_zero]
    rw [hp.1.1.1.x4] at h4
    rw [hp.1.1.1.x5] at h5
    have hb := hp.1.1.1.bound
    exact scalarLoop_relCT hs ht hm hsp (by omega_arith) (by omega_arith) _ _ _ _ _ _ ⟨hp.1.1.1,hp.1.2.1⟩ es et

private theorem scalarSetup_ok {σ s : State} {b p : Addr} {n d : Nat} {L : List VG.Spec.MlDsa.Zq}
    (h : ParseInv σ b p n L d s) :
    WP isa (.block [.mul .x .x16 .x4 .x5]) s (ScalarReady σ b p n d L) := by
  have hw : WP isa (.block [.mul .x .x16 .x4 .x5]) s fun t =>
      Only [.x16] s t ∧ t.gpr .x16=s.gpr .x4*s.gpr .x5 :=
    wp_mul fun t ht et => wp_nil ⟨ht,et⟩
  refine WP.mono (WP.keepV (by decide) hw) fun t ⟨⟨ht,hg⟩,hv⟩ => ?_
  exact ⟨h.of_control (ht.mono (by decide)) hv,by rw [ht.get .x4,ht.get .x5]; exact hg⟩

theorem scalarPhase_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t)
      (.seq (.block [.mul .x .x16 .x4 .x5])
        (.ite (.zero .x .x16) (.block []) scalarLoop)) (fun _ _ => True) := by
  apply RelCT.seq (R := fun s t => ScalarReady σ b p n d L s ∧ ScalarReady τ b p n d L t)
  · intro s t tr ur s' t' hp es et
    have hg := hp.1.publicRegs hm hsp hp.2
    have hct : RelCT isa (fun s t => s.sp=t.sp)
        (.block [.mul .x .x16 .x4 .x5]) (fun _ _ => True) :=
      RelCT.taint (A := taint) (Taint.ofRegs [])
        (fun _ _ h => ⟨h,by simp [Taint.ofRegs,RegSet.mem_ofList]⟩) (by taint_decide)
    obtain ⟨_,a,ea,ha⟩ := scalarSetup_ok hp.1
    obtain ⟨_,b,eb,hb⟩ := scalarSetup_ok hp.2
    obtain ⟨_,rfl⟩ := Exec.det es ea
    obtain ⟨_,rfl⟩ := Exec.det et eb
    exact ⟨(hct _ _ _ _ _ _ hg.1 es et).1,ha,hb⟩
  · exact scalarBranch_relCT hs ht hm hsp

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

theorem control_pair {P Q R S : State → Prop} {c : Prog isa}
    (hsp : ∀s t,P s → Q t → s.sp=t.sp)
    (hl : ∀s,P s → WP isa c s R) (hr : ∀s,Q s → WP isa c s S)
    {hint : VG.Taint.Hint VG.AArch64.Taint.T}
    (hc : (taint.check (Taint.ofRegs []) c hint).isSome=true) :
    RelCT isa (fun s t => P s ∧ Q t) c (fun s t => R s ∧ S t) := by
  have hh : RelCT isa (fun s t => P s ∧ Q t) c (fun _ _ => True) :=
    RelCT.taint (A := taint) (Taint.ofRegs [])
      (fun _ _ h => ⟨hsp _ _ h.1 h.2,by simp [Taint.ofRegs,RegSet.mem_ofList]⟩) hc
  exact (hh.wp (fun _ _ h => ⟨hl _ h.1,hr _ h.2⟩)).mono (fun _ _ h => h) (fun _ _ h => h.2)

theorem fourSetup_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hsp : σ.sp=τ.sp) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t)
      (.block (vectorSetup++guard))
      (fun s t => FourReady σ b p n d L s ∧ FourReady τ b p n d L t) :=
  control_pair (fun _ _ hs ht => hs.keep.sp.trans (hsp.trans ht.keep.sp.symm))
    (fun _ h => fourSetup_ok h) (fun _ h => fourSetup_ok h) (by taint_decide)

theorem wideControl_relCT {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hsp : σ.sp=τ.sp) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t)
      (.block (([.movz .x .x17 16 0] : List Instr)++wideGuard))
      (fun s t => WideReady σ b p n d L s ∧ WideReady τ b p n d L t) :=
  control_pair (fun _ _ hs ht => hs.keep.sp.trans (hsp.trans ht.keep.sp.symm))
    (fun _ h => wideControl_ok h) (fun _ h => wideControl_ok h) (by taint_decide)

theorem parseFour_relCT (v : Nat) {σ τ : State} {b p : Addr} {n d : Nat}
    {L : List VG.Spec.MlDsa.Zq} (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hmod : d%4=n%4) :
    RelCT isa (fun s t => ParseInv σ b p n L d s ∧ ParseInv τ b p n L d t)
      (parse4 v) (fun _ _ => True) := by
  unfold parse4
  apply RelCT.seq (fourSetup_relCT hsp)
  apply RelCT.seq (fourPhase_relCT hs ht hm hsp hmod)
  exact RelCT.exists_ (fun j => scalarPhase_relCT hs ht hm hsp (d := j))

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def Start (s : State) (b p : Addr) (n : Nat) (L : List Zq) : Prop :=
  s.gpr .x2=b ∧ s.gpr .x3=coeffAddr p L.length ∧ (s.gpr .x4).toNat=256-L.length ∧
    (s.gpr .x5).toNat=n ∧ (s.gpr .x9).toNat=q ∧ Stored s.mem p L

theorem vectorSetup_start {σ : State} {b p : Addr} {n : Nat} {L : List Zq}
    (h : Start σ b p n L) : WP isa (.block vectorSetup) σ (ParseInv σ b p n L 0) := by
  refine WP.mono (vectorSetup_ok (s := σ) h.2.2.2.2.1) fun a ⟨ha,hc,_,h0,h10⟩ => ?_
  refine ⟨ha.only.keep.mono (by decide),by rw [ha.only.mem]; exact Frame.refl _ _,hc,
    Nat.zero_le _,?_,?_,?_,?_,h10,h0,?_⟩
  · rw [ha.only.get .x2,h.1]; exact (ptr_zero b).symm
  · rw [ha.only.get .x3]; exact h.2.1
  · rw [ha.only.get .x4]; exact h.2.2.1
  · rw [ha.only.get .x5]; exact h.2.2.2.1
  · rw [ha.only.mem]; exact h.2.2.2.2.2

theorem parse_relCT (v : Nat) {σ τ : State} {b p : Addr} {n : Nat} {L : List Zq}
    (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (ss : Start σ b p n L) (st : Start τ b p n L)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hmod : n%4=0) :
    RelCT isa (fun s t => s=σ ∧ t=τ) (parse v) (fun _ _ => True) := by
  unfold parse
  apply RelCT.seq (R := fun s t => WideReady σ b p n 0 L s ∧ WideReady τ b p n 0 L t)
  · rw [List.append_assoc]
    apply RelCT.block_append
    apply RelCT.seq (R := fun s t => ParseInv σ b p n L 0 s ∧ ParseInv τ b p n L 0 t)
    · exact control_pair (fun _ _ h1 h2 => by subst h1; subst h2; exact hsp)
        (fun s h => by subst s; exact vectorSetup_start ss)
        (fun t h => by subst t; exact vectorSetup_start st) (by taint_decide)
    · exact wideControl_relCT hsp
  · apply RelCT.seq (widePhase_relCT hs ht hm hsp)
    intro s t tr ur s' t' hp es et
    obtain ⟨j,hj,hk,hjm⟩ := hp
    exact parseFour_relCT v hs ht hm hsp (by rw [hjm,hmod]) _ _ _ _ _ _ ⟨hj,hk⟩ es et

/-- A call that keeps the link in `x1`, in two runs, from its code's two runs. -/
theorem viaX1_relCT {name : String} {c : Prog isa} {σ τ : State}
    (h : RelCT isa (fun s t => s=parseEntry σ ∧ t=parseEntry τ) c (fun _ _ => True)) :
    RelCT isa (fun s t => s=σ ∧ t=τ) (Impl.CallLink.AArch64.viaReg .x1 name c) (fun _ _ => True) := by
  have hmov (d m : Reg) {P : State → State → Prop} :
      RelCT isa P (.block [.addImm .x d m 0]) (fun _ _ => True) :=
    VG.Proof.MlDsa.AArch64.block_nomem_tr fun i hi _ => by
      rw [List.mem_singleton.mp hi]; rfl
  refine RelCT.seq (R := fun s t => s=σ.write .x .x1 (σ.gpr .x30) ∧ t=τ.write .x .x1 (τ.gpr .x30)) ?_
    (RelCT.seq (R := fun _ _ => True) ?_ (hmov _ _))
  · refine ((hmov .x1 .x30).wp (F₁ := fun s => s=σ.write .x .x1 (σ.gpr .x30))
      (F₂ := fun t => t=τ.write .x .x1 (τ.gpr .x30)) fun s t h => ?_).mono (fun _ _ h => h) (fun _ _ h => h.2)
    rcases h with ⟨rfl,rfl⟩
    exact ⟨WP.of_runBlock ⟨_,CallLink.run_mov _ _ _,rfl⟩,WP.of_runBlock ⟨_,CallLink.run_mov _ _ _,rfl⟩⟩
  · intro s t tr ur s' t' hp es et
    obtain ⟨rfl,rfl⟩ := hp
    cases es with
    | call c₁ b₁ r₁ =>
      cases et with
      | call c₂ b₂ r₂ =>
        rw [call_callEntry,Option.some.injEq] at c₁ c₂
        subst c₁ c₂
        have e := (h _ _ _ _ _ _ ⟨rfl,rfl⟩ b₁ b₂).1
        subst e
        exact ⟨rfl,trivial⟩

theorem parseCall_relCT (v : Nat) {σ τ : State} {b p : Addr} {n : Nat} {L : List Zq}
    (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (ss : Start σ b p n L) (st : Start τ b p n L)
    (hm : InputEq σ τ b n) (hsp : σ.sp=τ.sp) (hmod : n%4=0) :
    RelCT isa (fun s t => s=σ ∧ t=τ) (parseCall v) (fun _ _ => True) := by
  have start {a : State} (h : Start a b p n L) : Start (parseEntry a) b p n L := by
    refine ⟨(parseEntry_gpr a (by decide)).trans h.1,(parseEntry_gpr a (by decide)).trans h.2.1,?_,?_,?_,h.2.2.2.2.2⟩
    · rw [parseEntry_gpr a (by decide)]; exact h.2.2.1
    · rw [parseEntry_gpr a (by decide)]; exact h.2.2.2.1
    · rw [parseEntry_gpr a (by decide)]; exact h.2.2.2.2.1
  exact viaX1_relCT (parse_relCT v (parseEntry_layout hs) (parseEntry_layout ht) (start ss) (start st)
    hm hsp hmod)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

private theorem layout_only {s t : State} {b p : Addr} {n : Nat} {rs : List Reg}
    (h : StreamLayout s b p n) (ht : Only rs s t) : StreamLayout t b p n := by
  refine ⟨h.bound,?_,?_,?_,?_,h.disjoint⟩
  · intro j hj; rw [ht.rd,ht.wr]; exact h.read16 j hj
  · intro j hj; rw [ht.rd,ht.wr]; exact h.read4 j hj
  · intro j hj; rw [ht.wr]; exact h.write4 j hj
  · intro j hj; rw [ht.wr]; exact h.write16 j hj

/-- Segment timing needs equality only for the consumed candidate bytes, not
for preexisting output bytes or the ignored fourth byte of scalar loads. -/
theorem segment_relCT (v n : Nat) (hn : n<65536)
    {hintSetup hintNext : VG.Taint.Hint VG.AArch64.Taint.T}
    (checkSetup : (taint.check (Taint.ofRegs [.x26]) (.block (setup n)) hintSetup).isSome=true)
    (checkNext : (taint.check (Taint.ofRegs [.x26]) (.block segmentNext) hintNext).isSome=true)
    {σ τ : State} {b p c : Addr} {L : List Zq} (hL : L.length≤256) (hmod : n%4=0)
    (hsp : σ.sp=τ.sp)
    (s24 : σ.gpr .x24=b) (s25 : σ.gpr .x25=p) (s26 : σ.gpr .x26=c)
    (t24 : τ.gpr .x24=b) (t25 : τ.gpr .x25=p) (t26 : τ.gpr .x26=c)
    (hs : StreamLayout σ b p n) (ht : StreamLayout τ b p n)
    (hrs : InRegions (σ.rd++σ.wr) c 8) (hrt : InRegions (τ.rd++τ.wr) c 8)
    (hcs : (σ.mem.readW c 64).toNat=256-L.length)
    (hct : (τ.mem.readW c 64).toNat=256-L.length)
    (hss : Stored σ.mem p L) (hst : Stored τ.mem p L)
    (hm : InputEq σ τ b n) :
    RelCT isa (fun s t => s=σ ∧ t=τ) (segment v n) (fun _ _ => True) := by
  let P (a : State) (s : State) :=
    Only [.x2,.x3,.x4,.x5,.x6,.x9,.x10] a s ∧ Start s b p n L
  have ws : WP isa (.block (setup n)) σ (P σ) := by
    refine WP.mono (setup_ok n hn hL s24 s25 s26 hrs hcs) fun s ⟨hh,h2,h3,h4,h5,h9⟩ => ?_
    exact ⟨hh,h2,h3,h4,h5,h9,by rw [hh.mem]; exact hss⟩
  have wt : WP isa (.block (setup n)) τ (P τ) := by
    refine WP.mono (setup_ok n hn hL t24 t25 t26 hrt hct) fun s ⟨hh,h2,h3,h4,h5,h9⟩ => ?_
    exact ⟨hh,h2,h3,h4,h5,h9,by rw [hh.mem]; exact hst⟩
  unfold segment
  apply RelCT.seq (R := fun s t => P σ s ∧ P τ t)
  · have hc : RelCT isa (fun s t => s=σ ∧ t=τ) (.block (setup n)) (fun _ _ => True) :=
      RelCT.taint (A := taint) (Taint.ofRegs [.x26])
        (fun s t h => by
          rcases h with ⟨rfl,rfl⟩
          exact ⟨hsp,by simp [Taint.ofRegs,RegSet.mem_ofList,s26,t26]⟩) checkSetup
    exact (hc.wp (fun s t h => by rcases h with ⟨rfl,rfl⟩; exact ⟨ws,wt⟩)).mono
      (fun _ _ h => h) (fun _ _ h => h.2)
  · intro s t tr ur s' t' hh es et
    have ls := layout_only hs hh.1.1
    have lt := layout_only ht hh.2.1
    have im : InputEq s t b n := by
      intro i hb
      rw [hh.1.1.mem,hh.2.1.mem]
      exact hm i hb
    have sp : s.sp=t.sp := hh.1.1.sp.trans (hsp.trans hh.2.1.sp.symm)
    have wpS := parseCall_ok v ls hmod hL hh.1.2.1 hh.1.2.2.1 hh.1.2.2.2.1
      hh.1.2.2.2.2.1 hh.1.2.2.2.2.2.1 hh.1.2.2.2.2.2.2
    have wpT := parseCall_ok v lt hmod hL hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1
      hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2
    have pc := (parseCall_relCT v ls lt hh.1.2 hh.2.2 im sp hmod).wp
      (fun a b h => by rcases h with ⟨rfl,rfl⟩; exact ⟨wpS,wpT⟩)
    apply RelCT.seq pc ?_ s t tr ur s' t' ⟨rfl,rfl⟩ es et
    exact RelCT.taint (A := taint) (Taint.ofRegs [.x26])
      (fun a b h => ⟨h.2.1.1.sp.trans (sp.trans h.2.2.1.sp.symm),by
        simp only [Taint.ofRegs,RegSet.mem_ofList,List.mem_singleton]
        intro r hr
        subst r
        rw [h.2.1.1.get .x26,h.2.2.1.get .x26,hh.1.1.get .x26,hh.2.1.get .x26,s26,t26]⟩)
      checkNext

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Spec.MlDsa (Zq)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

 theorem Pub.rowResult {v k off n : Nat} {σ τ : State} (h : Pub v σ τ)
    (hk : k<v) (L : List Zq) : rowResult σ k off n L=rowResult τ k off n L := by
  have hb : streamBytes σ k off (3*n)=streamBytes τ k off (3*n) := by
    unfold streamBytes
    apply List.map_congr_left
    intro i hi
    exact h.byte hk _
  exact congrArg (VG.Proof.MlDsa.Sample.rnFold L) hb

theorem Pub.ptrs {v off k : Nat} {σ τ : State} (h : Pub v σ τ) :
    bufP σ k+BitVec.ofNat 64 off=bufP τ k+BitVec.ofNat 64 off ∧ polyP σ k=polyP τ k ∧
      countP σ k=countP τ k := by
  refine ⟨by rw [h.buf k],h.poly k,?_⟩
  change scr σ+BitVec.ofNat 64 (counts+8*k)=scr τ+BitVec.ofNat 64 (counts+8*k)
  rw [h.2.2.1]

/-- One stream's segment of the loop, in two runs. -/
theorem segAt_relCT {v blocks off n k : Nat} {σ τ : State} {L : Nat → List Zq}
    (hp : Pre v σ) (hq : Pre v τ) (pub : Pub v σ τ) (hk : k<v)
    (hn : off+3*n≤168*blocks) (hmod : n%4=0) (variant : Nat)
    {hintSetup hintNext : VG.Taint.Hint VG.AArch64.Taint.T}
    (checkSetup : (taint.check (Taint.ofRegs [.x26]) (.block (setup n)) hintSetup).isSome=true)
    (checkNext : (taint.check (Taint.ofRegs [.x26]) (.block segmentNext) hintNext).isSome=true) :
    RelCT isa (fun s t => SegAt v blocks off n σ σ L k s ∧ SegAt v blocks off n τ σ L k t)
      (segment variant n)
      (fun s t => SegAt v blocks off n σ σ L (k+1) s ∧ SegAt v blocks off n τ σ L (k+1) t) := by
  have ct : RelCT isa (fun s t => SegAt v blocks off n σ σ L k s ∧ SegAt v blocks off n τ σ L k t)
      (segment variant n) (fun _ _ => True) := by
    intro s t tr ur s' t' h es et
    have hb : off+3*n≤1008 := by have:=h.1.1.blockBound; omega_arith
    have hs := h.1.1
    have ht := h.2.1
    have hks : (doneRows σ off n k L k).length≤256 := hs.length k hk
    have ls := segment_layout hp hs.env hk hb
    have lt := segment_layout hq ht.env hk hb
    rw [segment_input_eq hs.env,segment_output_eq hs.env] at ls
    rw [segment_input_eq ht.env,segment_output_eq ht.env] at lt
    obtain ⟨pb,pp,pc⟩ := pub.ptrs (off := off) (k := k)
    rw [←pb,←pp] at lt
    have crs : InRegions (s.rd++s.wr) (countP σ k) 8 :=
      in_scr_rd hp hs.env.wr (by unfold counts; have:=hp.streams; omega_arith)
    have crt : InRegions (t.rd++t.wr) (countP σ k) 8 := by
      rw [pc]; exact in_scr_rd hq ht.env.wr (by unfold counts; have:=hq.streams; omega_arith)
    have hm : InputEq s t (bufP σ k+BitVec.ofNat 64 off) n := rows_input_eq pub hs ht hk hn
    exact segment_relCT variant n (by omega_arith) checkSetup checkNext hks hmod
      (hs.env.sp.trans (pub.2.2.2.1.trans ht.env.sp.symm))
      h.1.2.1.1 h.1.2.1.2.1 h.1.2.1.2.2
      (h.2.2.1.1.trans pb.symm) (h.2.2.1.2.1.trans pp.symm) (h.2.2.1.2.2.trans pc.symm)
      ls lt crs crt (hs.counts k hk) (by rw [pc]; exact ht.counts k hk)
      (hs.stored k hk) (by rw [pp]; exact ht.stored k hk)
      hm _ _ _ _ _ _ ⟨rfl,rfl⟩ es et
  refine (ct.wp (fun s t h => ⟨segAt_step hp (fun _ _ _ => rfl) hk hn hmod variant h.1,
    segAt_step hq (fun j hj M => (pub.rowResult hj M).symm) hk hn hmod variant h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => h.2)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Spec.MlDsa (Zq)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

structure SegmentChecks (n : Nat) where
  setupHint : VG.Taint.Hint VG.AArch64.Taint.T
  setup : (taint.check (Taint.ofRegs [.x26]) (.block (setup n)) setupHint).isSome=true

structure InitCheck (off count : Nat) where
  hint : VG.Taint.Hint VG.AArch64.Taint.T
  init : (taint.check (Taint.ofRegs []) (.block (segmentsInit off count)) hint).isSome=true

theorem segmentNext_check : ∃ h : VG.Taint.Hint VG.AArch64.Taint.T,
    (taint.check (Taint.ofRegs [.x26]) (.block segmentNext) h).isSome=true :=
  ⟨_,by taint_decide⟩

theorem segments_relCT {v blocks off n count : Nat} {σ τ : State} {L : Nat → List Zq}
    (hp : Pre v σ) (hq : Pre v τ) (pub : Pub v σ τ) (hv : count=v)
    (hn : off+3*n≤168*blocks) (hmod : n%4=0) (variant : Nat)
    (checks : SegmentChecks n) (init : InitCheck off count) :
    RelCT isa (fun s t => Rows v blocks σ L s ∧ Rows v blocks τ L t)
      (segments variant off n count)
      (fun s t => Rows v blocks σ (fun k => rowResult σ k off n (L k)) s ∧
        Rows v blocks τ (fun k => rowResult σ k off n (L k)) t) := by
  have hv4 : v≤4 := by have:=hp.streams; omega_arith
  obtain ⟨_,checkNext⟩ := segmentNext_check
  unfold segments
  apply RelCT.seq (R := fun s t => SegAt v blocks off n σ σ L 0 s ∧ SegAt v blocks off n τ σ L 0 t)
  · have hc : RelCT isa (fun s t => Rows v blocks σ L s ∧ Rows v blocks τ L t)
        (.block (segmentsInit off count)) (fun _ _ => True) :=
      RelCT.taint (A := taint) (Taint.ofRegs [])
        (fun s t h => ⟨h.1.env.sp.trans (pub.2.2.2.1.trans h.2.env.sp.symm),
          by simp [Taint.ofRegs,RegSet.mem_ofList]⟩) init.init
    exact (hc.wp (fun s t h =>
      ⟨segAt_init n hp h.1 hv (by have:=h.1.blockBound; omega_arith),
       segAt_init n hq h.2 hv (by have:=h.1.blockBound; omega_arith)⟩)).mono
      (fun _ _ h => h) (fun _ _ h => h.2)
  · refine (RelCT.loop (M := isa) (fun m s t => ∃ k, k<v ∧ m=v-k ∧
        SegAt v blocks off n σ σ L k s ∧ SegAt v blocks off n τ σ L k t)
      (fun m => ?_) v).mono (fun s t h => ⟨0,by have:=hp.streams; omega_arith,by omega_arith,h⟩)
      (fun _ _ h => h)
    apply RelCT.exists_
    intro k
    refine RelCT.mono (P := fun s t => k<v ∧ m=v-k ∧
        (SegAt v blocks off n σ σ L k s ∧ SegAt v blocks off n τ σ L k t)) ?_
      (fun _ _ h => h) (fun _ _ h => h)
    intro s t tr ur s' t' ⟨hk,hm,h⟩ es et
    obtain ⟨htr,h1,h2⟩ := segAt_relCT hp hq pub hk hn hmod variant checks.setup checkNext
      s t tr ur s' t' h es et
    refine ⟨htr,?_,?_,?_⟩
    · rw [segAt_eval h1 (by omega_arith) hv4,segAt_eval h2 (by omega_arith) hv4]
    · intro he
      rw [segAt_eval h1 (by omega_arith) hv4] at he
      have hl : k+1=v := by simp at he; omega_arith
      subst hl
      exact ⟨h1.last,h2.last⟩
    · intro he
      rw [segAt_eval h1 (by omega_arith) hv4] at he
      have hl : k+1<v := by simp at he; omega_arith
      exact ⟨v-(k+1),by omega_arith,k+1,hl,rfl,h1,h2⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## The whole sampler -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (eval_zero eval_nonzero wp_addImm wp_movz wp_subImm)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej (step serialize squeezeN segments flags sixth start rejNTT3 rejNTT3Main)
open VG.Spec.MlDsa (Zq)

abbrev PointerCT (rs : List Reg) (c : Prog isa) :=
  ConstantTime isa (fun _ => True) (VG.AArch64.Taint.Agree (Taint.ofRegs rs)) c

theorem env_relCT {v : Nat} {σ τ : State} {P Q R S : State → Prop} {c : Prog isa}
    (pub : Pub v σ τ) (hs : ∀s,P s → Env v σ s) (ht : ∀s,Q s → Env v τ s)
    (hc : PointerCT [.x19] c) (ws : ∀s,P s → WP isa c s R)
    (wt : ∀t,Q t → WP isa c t S) :
    RelCT isa (fun s t => P s ∧ Q t) c (fun s t => R s ∧ S t) := by
  have ct : RelCT isa (fun s t => P s ∧ Q t) c (fun _ _ => True) := by
    intro s t tr ur s' t' h es et
    have se := hs s h.1
    have te := ht t h.2
    have ha : VG.AArch64.Taint.Agree (Taint.ofRegs [.x19]) s t := by
      refine ⟨se.sp.trans (pub.2.2.2.1.trans te.sp.symm),?_⟩
      simp only [Taint.ofRegs,RegSet.mem_ofList,List.mem_singleton]
      intro r hr
      subst r
      rw [se.x19,te.x19,pub.2.2.1]
    exact ⟨hc s t tr ur s' t' True.intro True.intro ha es et,True.intro⟩
  exact (ct.wp (fun s t h => ⟨ws s h.1,wt t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => h.2)

theorem start_relCT {σ τ : State} (hp : Pre 3 σ) (hq : Pre 3 τ) (pub : Pub 3 σ τ) :
    RelCT isa (Eq2 σ τ) (.block start) (fun s t => Rows 3 0 σ (fun _ => []) s ∧ Rows 3 0 τ (fun _ => []) t) := by
  refine ((rel_taint [.x0, .x1, .x2] pub.2.2.2.1 (fun r hr => ?_) ⟨_, by taint_decide⟩).wp
    fun s t h => ?_).mono (fun _ _ h => h) fun _ _ h => h.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact pub.1
    · exact pub.2.1
    · exact pub.2.2.1
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨start_ok hp, start_ok hq⟩

theorem step_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {σ τ s t : State} {b : Nat} {L M : Nat → List Zq} (hp : Pre 3 σ) (hq : Pre 3 τ)
    (pub : Pub 3 σ τ) (hs : Rows 3 b σ L s) (ht : Rows 3 b τ M t) (h24 : s.gpr .x24 = t.gpr .x24) :
    RelCT isa (Eq2 s t) (step sha3) TT := by
  have e : scr τ = scr σ := pub.2.2.1.symm
  have ha := callAt hp hs.env
  have hb := callAt hq ht.env
  have hb' : Sha3.AArch64.Hybrid.X3.CallAt .x19 400 3872 (stateP σ 0) (stateP σ 1) (scr σ + BitVec.ofNat 64 3872) t := by
    have e0 : stateP τ 0 = stateP σ 0 := congrArg (· + BitVec.ofNat 64 (400 * 0)) e
    have e1 : stateP τ 1 = stateP σ 1 := congrArg (· + BitVec.ofNat 64 (400 * 1)) e
    rw [e, e0, e1] at hb; exact hb
  have hsp : s.sp = t.sp := hs.env.sp.trans (pub.2.2.2.1.trans ht.env.sp.symm)
  have hPs := hs.pairs 0 (by decide)
  have hPt := ht.pairs 0 (by decide)
  have e0 : stateP τ 0 = stateP σ 0 := congrArg (· + BitVec.ofNat 64 (400 * 0)) e
  rw [e0] at hPt
  have check : ∃ h, (VG.AArch64.taint.check (Taint.ofRegs [.x19, .x24]) (.block serialize) h).isSome = true :=
    ⟨_, by taint_decide⟩
  refine rel_seq (Sha3.AArch64.Hybrid.X3.call_relCT ha hb' (by decide) (by decide) (by decide) (by decide) hsp
      ⟨_, by taint_decide⟩ ⟨_, by taint_decide⟩)
    (Sha3.AArch64.Hybrid.X3.call_ok ha (by decide) (by decide) (by decide) (by decide) (by decide) hPs)
    (Sha3.AArch64.Hybrid.X3.call_ok hb' (by decide) (by decide) (by decide) (by decide) (by decide) hPt)
    fun u v hu hv => rel_taint [.x19, .x24] (hu.1.sp.trans (hsp.trans hv.1.sp.symm)) (fun r hr => ?_) check
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hu.1.gpr _ (by decide), hv.1.gpr _ (by decide), ha.base, hb'.base]
  · rw [hu.1.gpr _ (by decide), hv.1.gpr _ (by decide), h24]

theorem squeezeN_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {σ τ : State} {b n : Nat} {L M : Nat → List Zq} (hp : Pre 3 σ) (hq : Pre 3 τ)
    (pub : Pub 3 σ τ) (hn : 0 < n) (hb : b + n ≤ 6)
    (check : ∃ h, (VG.AArch64.taint.check (Taint.ofRegs [.x19])
      (.block [.addImm .x .x24 .x19 (840 + 168 * b), .movz .x .x22 (BitVec.ofNat 16 n) 0]) h).isSome = true) :
    RelCT isa (fun s t => Rows 3 b σ L s ∧ Rows 3 b τ M t) (squeezeN sha3 (168 * b) n)
      (fun s t => Rows 3 (b + n) σ L s ∧ Rows 3 (b + n) τ M t) := by
  have ct : RelCT isa (fun s t => Rows 3 b σ L s ∧ Rows 3 b τ M t) (squeezeN sha3 (168 * b) n) (fun _ _ => True) := by
    let I (σ : State) (L : Nat → List Zq) (j : Nat) (s : State) : Prop :=
      Rows 3 (b + j) σ L s ∧ s.gpr .x24 = blk σ (b + j) 0 ∧ s.gpr .x22 = BitVec.ofNat 64 (n - j)
    have init {σ s : State} {L : Nat → List Zq} (h : Rows 3 b σ L s) :
        WP isa (.block [.addImm .x .x24 .x19 (840 + 168 * b), .movz .x .x22 (BitVec.ofNat 16 n) 0]) s (I σ L 0) :=
      squeezeInit_ok h hn hb
    unfold squeezeN
    refine RelCT.seq (R := fun s t => I σ L 0 s ∧ I τ M 0 t) ?_ ?_
    · intro s t tr ur s' t' h es et
      refine (((rel_taint [.x19] (h.1.env.sp.trans (pub.2.2.2.1.trans h.2.env.sp.symm)) (fun r hr => ?_) check).wp
        fun a c e => ?_).mono (fun _ _ h => h) fun _ _ h => h.2) s t tr ur s' t' ⟨rfl, rfl⟩ es et
      · rw [List.mem_singleton.mp hr, h.1.env.x19, h.2.env.x19, pub.2.2.1]
      · obtain ⟨rfl, rfl⟩ := e
        exact ⟨init h.1, init h.2⟩
    · refine (RelCT.loop (M := isa) (fun m s t => ∃ j, j < n ∧ m = n - j ∧ I σ L j s ∧ I τ M j t) (fun m => ?_) n).mono
        (fun s t h => ⟨0, hn, rfl, h⟩) (fun _ _ h => h)
      rintro s t tr ur s' t' ⟨j, hj, hm, hs, ht⟩ es et
      have hblk : blk σ (b + j) 0 = blk τ (b + j) 0 := congrArg (· + BitVec.ofNat 64 _) pub.2.2.1
      have h24 : s.gpr .x24 = t.gpr .x24 := by rw [hs.2.1, ht.2.1, hblk]
      have hl := (step_relCT (sha3 := sha3) hp hq pub hs.1 ht.1 h24 _ _ _ _ _ _ ⟨rfl, rfl⟩ es et).1
      obtain ⟨_, u, eu, hu⟩ := stepI_ok (sha3 := sha3) hp hs.1 (by omega) hs.2.1 hs.2.2 hj
      obtain ⟨_, v, ev, hv⟩ := stepI_ok (sha3 := sha3) hq ht.1 (by omega) ht.2.1 ht.2.2 hj
      obtain ⟨_, rfl⟩ := Exec.det es eu
      obtain ⟨_, rfl⟩ := Exec.det et ev
      refine ⟨hl, by rw [eval_nonzero, eval_nonzero, hu.2.2, hv.2.2], fun _ => trivial, fun he => ?_⟩
      have hne : j + 1 < n := by
        rw [eval_nonzero, hu.2.2] at he
        by_contra hc
        rw [show n - (j + 1) = 0 by omega] at he
        exact absurd he (by decide)
      exact ⟨n - (j + 1), by omega, j + 1, hne, rfl, hu, hv⟩
  exact (ct.wp fun s t h => ⟨squeezeN_ok hp h.1 hn hb, squeezeN_ok hq h.2 hn hb⟩).mono (fun _ _ h => h) fun _ _ h => h.2

/-- What the prefixes of the streams give, in two runs. -/
abbrev PrefixPair (blocks n : Nat) (σ τ s t : State) :=
  Rows 3 blocks σ (fun k => prefixRow σ k n) s ∧ Rows 3 blocks τ (fun k => prefixRow τ k n) t

theorem prefix_relCT {blocks off n : Nat} {σ τ : State} (hp : Pre 3 σ) (hq : Pre 3 τ) (pub : Pub 3 σ τ)
    (hn : off + 3 * n ≤ 168 * blocks) (hmod : n % 4 = 0) (ho : off % 3 = 0) (checks : SegmentChecks n)
    (init : InitCheck off 3) :
    RelCT isa (PrefixPair blocks off σ τ) (segments 0 off n 3) (PrefixPair blocks (off + 3 * n) σ τ) := by
  refine (segments_relCT (L := fun k => prefixRow σ k off) hp hq pub rfl hn hmod 0 checks init).mono ?_ ?_
  · intro s t h
    exact ⟨h.1, h.2.congr fun k hk => (pub.prefix hk off).symm⟩
  · intro s t h
    exact ⟨h.1.congr fun k _ => rowResult_prefix σ k off n ho,
      h.2.congr fun k hk => (rowResult_prefix σ k off n ho).trans (pub.prefix hk _)⟩

theorem flags_zero_eq {v n : Nat} {σ τ s t : State} (pub : Pub v σ τ)
    (hs : Flags v (fun k => prefixRow σ k n) s)
    (ht : Flags v (fun k => prefixRow τ k n) t) :
    (s.gpr .x27==0#64)=(t.gpr .x27==0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,hs.zero,ht.zero]
  constructor
  · intro h k hk; rw [←pub.prefix hk n]; exact h k hk
  · intro h k hk; rw [pub.prefix hk n]; exact h k hk

abbrev Flagged (blocks n : Nat) (σ s : State) :=
  Rows 3 blocks σ (fun k => prefixRow σ k n) s ∧ Flags 3 (fun k => prefixRow σ k n) s

theorem flags_relCT {blocks n : Nat} {σ τ : State} (hp : Pre 3 σ) (hq : Pre 3 τ) (pub : Pub 3 σ τ) :
    RelCT isa (PrefixPair blocks n σ τ) (.block flags) (fun s t => Flagged blocks n σ s ∧ Flagged blocks n τ t) :=
  env_relCT pub (fun _ h => h.env) (fun _ h => h.env)
    (VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h => h) (by taint_decide))
    (fun _ h => flagsSemantic_ok hp h) (fun _ h => flagsSemantic_ok hq h)

theorem sixth_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {σ τ : State} (hp : Pre 3 σ) (hq : Pre 3 τ) (pub : Pub 3 σ τ) :
    RelCT isa (fun s t => Flagged 5 840 σ s ∧ Flagged 5 840 τ t) (sixth sha3) (fun s t => Done 3 σ s ∧ Done 3 τ t) := by
  have ct : RelCT isa (fun s t => Flagged 5 840 σ s ∧ Flagged 5 840 τ t) (sixth sha3) (fun _ _ => True) := by
    apply RelCT.ite
    · intro s t h
      rw [eval_zero, eval_zero]
      exact congrArg some (flags_zero_eq pub h.1.2 h.2.2)
    · exact RelCT.block_nil fun _ _ _ => True.intro
    · refine RelCT.seq (R := PrefixPair 6 840 σ τ) ?_ ?_
      · exact (squeezeN_relCT (b := 5) (n := 1) hp hq pub (by decide) (by decide) ⟨_, by taint_decide⟩).mono
          (fun _ _ h => ⟨h.1.1.1, h.1.2.1⟩) fun _ _ h => h
      · refine RelCT.seq (prefix_relCT hp hq pub (by decide : 840 + 3 * 56 ≤ 168 * 6) (by decide) (by decide)
          (by apply SegmentChecks.mk; taint_decide) (by apply InitCheck.mk; taint_decide)) ?_
        exact (flags_relCT hp hq pub).mono (fun _ _ h => h) fun _ _ _ => True.intro
  exact (ct.wp fun _ _ h => ⟨sixth_ok hp h.1.1 h.1.2, sixth_ok hq h.2.1 h.2.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2

/-- The sampler leaks only the seeds, its pointers and `sp`. -/
theorem three_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {σ τ : State} (hp : Pre 3 σ) (hq : Pre 3 τ) (pub : Pub 3 σ τ) :
    RelCT isa (Eq2 σ τ) (rejNTT3Main sha3) TT := by
  refine RelCT.seq (start_relCT hp hq pub) ?_
  refine RelCT.seq (squeezeN_relCT (b := 0) (n := 5) hp hq pub (by decide) (by decide) ⟨_, by taint_decide⟩) ?_
  refine RelCT.seq (prefix_relCT (blocks := 5) (off := 0) (n := 280) hp hq pub (by decide) (by decide) (by decide)
    (by apply SegmentChecks.mk; taint_decide) (by apply InitCheck.mk; taint_decide)) ?_
  refine RelCT.seq (flags_relCT hp hq pub) (RelCT.seq (sixth_relCT hp hq pub) ?_)
  exact (env_relCT pub (fun _ h => h.env) (fun _ h => h.env)
    (VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h => h) (by taint_decide))
    (fun _ h => finish_ok hp h) (fun _ h => finish_ok hq h)).mono (fun _ _ h => h) fun _ _ _ => True.intro

theorem three_ct (sha3 : Impl.Sha3.AArch64.PairKernel) : ConstantTime isa (Pre 3) (Pub 3) (rejNTT3Main sha3) :=
  VG.Proof.AesGcm.AArch64.ct_of fun _ _ hp hq pub => three_relCT hp hq pub

def threePreProps (s : State) : Prop := s.rd=[seedsR 3 s] ∧ s.wr=[aR 3 s,scrR s] ∧
  (seedsR 3 s).Disjoint (aR 3 s) ∧ (seedsR 3 s).Disjoint (scrR s) ∧
  (aR 3 s).Disjoint (scrR s) ∧ 48 ≤ s.sp.toNat ∧ Region.Disjoint ⟨s.sp - 48, 48⟩ (seedsR 3 s) ∧
  Region.Disjoint ⟨s.sp - 48, 48⟩ (aR 3 s) ∧ Region.Disjoint ⟨s.sp - 48, 48⟩ (scrR s)

theorem pre_three {S : Nat} (hS : 48 ≤ S) (hS' : S < 2 ^ 64) {σ : State}
    (h : (Proof.MlDsa.rejNTT3Contract AArch64.abi S).pre σ) : Pre 3 σ := by
  have hp : ∀s,(Proof.MlDsa.rejNTT3Contract AArch64.abi 48).pre s → threePreProps s := by
    sig_implies_pre [Proof.MlDsa.rejNTT3Contract,Proof.MlDsa.rejNTT3Sig,threePreProps,
      seedsR,aR,scrR,seedP,aP,scr,AArch64.abi,AArch64.argRegs,
      VG.Proof.MlDsa.AArch64.Sample.Rej4.seedP,VG.Proof.MlDsa.AArch64.Sample.Rej4.aP,
      VG.Proof.MlDsa.AArch64.Sample.Rej4.scr,VG.Proof.MlDsa.AArch64.Sample.Rej4.scrR]
  obtain ⟨hr,hw,hsa,hss,has,hsp,k1,k2,k3⟩ := hp σ (pre_stack hS hS' h)
  exact ⟨rfl,hr,hw,hsa,hss,has,hsp,k1.symm,k2.symm,k3.symm⟩

theorem pub_three {S : Nat} {σ τ : State} (h : (Proof.MlDsa.rejNTT3Contract AArch64.abi S).pub σ τ) :
    Pub 3 σ τ := by
  sig_pub [Proof.MlDsa.rejNTT3Contract,Proof.MlDsa.rejNTT3Sig,AArch64.abi,AArch64.argRegs] at h
  obtain ⟨hsp,hb,h0,h1,h2⟩ := h
  exact ⟨h0,h1,h2,hsp,VG.Proof.MlKem.map_toNat_inj hb⟩

/-- The result depends only on the seeds. -/
theorem Result.status_pub {σ τ t u : State} (h : Result 3 σ t) (h' : Result 3 τ u) (pub : Pub 3 σ τ) :
    t.gpr .x0 = u.gpr .x0 := by
  have e : ∀k<3,(prefixRow σ k 1008).length = (prefixRow τ k 1008).length := fun k hk => by
    rw [prefixRow_spec,prefixRow_spec]
    exact congrArg (fun b => (VG.Proof.MlDsa.Sample.rnFold [] (Spec.MlDsa.G b 1008)).length) (pub.seed hk)
  rw [h.status,h'.status]
  by_cases hall : ∀k<3,(prefixRow σ k 1008).length=256
  · rw [ite_eq_left hall,ite_eq_left fun k hk => (e k hk).symm.trans (hall k hk)]
  · rw [ite_eq_right hall,ite_eq_right fun hh => hall fun k hk => (e k hk).trans (hh k hk)]

/-- The sampler succeeds only if `RejNTTPoly` does within `maxBounds`. -/
theorem Result.status_max {σ t : State} (h : Result 3 σ t) (h1 : (t.gpr .x0).setWidth 32 = 1) {k : Nat} (hk : k<3) :
    (Spec.MlDsa.rejNTTPoly Spec.MlDsa.maxBounds.rejNTT (Proof.MlDsa.seed4 σ.mem (seedP σ) k)).isSome := by
  by_cases hall : ∀k<3,(prefixRow σ k 1008).length=256
  · have hs := hall k hk
    rw [prefixRow_spec] at hs
    rw [Proof.MlDsa.KeyGen.rejNTTPoly_mono (by decide) (VG.Proof.MlDsa.Sample.rejNTT_some hs)]; rfl
  · rw [h.status,ite_eq_right hall] at h1; exact absurd h1 (by decide)

def threeSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x4000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000,102⟩]
  wr := [⟨0x2000,3072⟩,⟨0x4000,8192⟩]

theorem threeMain_verified (sha3 : Impl.Sha3.AArch64.PairKernel) : Verified target (rejNTT3Main sha3) (Proof.MlDsa.rejNTT3Contract abi 64) := by
  refine ⟨?_,?_,?_⟩
  · intro s hs
    obtain ⟨tr,t,he,ht⟩ := three_ok (sha3 := sha3) (pre_three (by decide) (by decide) hs)
    refine ⟨tr,t,he,ht.abi,?_⟩
    sig_post [Proof.MlDsa.rejNTT3Contract,Proof.MlDsa.rejNTT3Sig,abi,argRegs]
    exact ht.outcome
  · intro s t tr ur s' t' hs ht hp es et
    exact three_ct sha3 _ _ _ _ _ _ (pre_three (by decide) (by decide) hs) (pre_three (by decide) (by decide) ht) (pub_three hp) es et
  · sig_implies_sat [Proof.MlDsa.rejNTT3Contract,Proof.MlDsa.rejNTT3Sig,abi,argRegs]
      [threeSat] using threeSat

theorem three_verified (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) : Verified target (rejNTT3 sha3 fr) (Proof.MlDsa.rejNTT3Contract abi 80) :=
  Proof.Sha3.AArch64.Verified.linkL .abi (rejNTT3_local _) (by decide) _ (threeMain_verified (.of sha3 fr))
    (by sig_implies_sat [Proof.MlDsa.rejNTT3Contract,Proof.MlDsa.rejNTT3Sig,abi,argRegs]
      [threeSat] using threeSat)

theorem three_depth (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) : (rejNTT3 sha3 fr).aarch64Depth ≤ 4 := by
  have h : (rejNTT3Main (.of sha3 fr)).aarch64Depth ≤ 3 := by cases sha3 <;> cases fr <;> lit_decide
  rw [rejNTT3, Proof.Sha3.AArch64.depth_link]
  split <;> omega

theorem three_noDit (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) : (rejNTT3 sha3 fr).all (fun i => !i.touchesDit) = true :=
  (Proof.Sha3.AArch64.noDit_link _ _).trans (by cases sha3 <;> cases fr <;> lit_decide)

/-- What the sampler does, from a state of the contract's precondition: what its code does, from
the state the code runs from. -/
theorem three_run {sha3 : Bool} {fr : Impl.Frame.AArch64.Frames} {s s' : State} {t : List Leak}
    (h : (Proof.MlDsa.rejNTT3Contract AArch64.abi 80).pre s) (e : Exec isa (rejNTT3 sha3 fr) s t s') :
    ∃ u, Result 3 (Proof.Sha3.AArch64.linkState fr s) u ∧ s'.gpr .x0 = u.gpr .x0 := by
  obtain ⟨hp, _, u, e₀, hx⟩ := Proof.Sha3.AArch64.link_run .abi (by decide) (threeMain_verified (.of sha3 fr)) h e
  obtain ⟨_, _, x, r⟩ := three_ok (sha3 := .of sha3 fr) (pre_three (by decide) (by decide) hp)
  obtain ⟨_, rfl⟩ := Exec.det e₀ x
  exact ⟨u, r, hx⟩

/-- The sampler succeeds only if `RejNTTPoly` does within `maxBounds`. -/
theorem three_max {sha3 : Bool} {fr : Impl.Frame.AArch64.Frames} {s s' : State} {t : List Leak}
    (h : (Proof.MlDsa.rejNTT3Contract AArch64.abi 80).pre s) (e : Exec isa (rejNTT3 sha3 fr) s t s')
    (h1 : (s'.gpr .x0).setWidth 32 = 1) {k : Nat} (hk : k < 3) :
    (Spec.MlDsa.rejNTTPoly Spec.MlDsa.maxBounds.rejNTT (Proof.MlDsa.seed4 s.mem (s.gpr .x0) k)).isSome := by
  obtain ⟨u, r, hx⟩ := three_run h e
  have := r.status_max (hx ▸ h1) hk
  rwa [Proof.Sha3.AArch64.linkState_mem, show seedP _ = _ from Proof.Sha3.AArch64.linkState_gpr _ _ (by decide)] at this

/-- The result is public. -/
theorem three_ret (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) : RetPub (Proof.MlDsa.rejNTT3Contract AArch64.abi 80) (rejNTT3 sha3 fr) :=
  RetPub.of_noDit (three_noDit _ _) (fun _ d h => pre_withDit d h) fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁,h₂,hp⟩ e₁ e₂ => by
    obtain ⟨u₁, r₁, x₁⟩ := three_run h₁ e₁
    obtain ⟨u₂, r₂, x₂⟩ := three_run h₂ e₂
    refine ⟨(three_verified sha3 fr).2.1 _ _ _ _ _ _ h₁ h₂ hp e₁ e₂, congrArg (BitVec.setWidth 32) ?_⟩
    rw [x₁, x₂]
    exact r₁.status_pub r₂ (pub_three (S := 64) (Proof.Sha3.AArch64.link_pub .abi (by decide) fr hp))

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end
