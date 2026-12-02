module

public import VerifiedGarbage.Proof.MlDsa.BoundedFourContract
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BoundedFourSqueezePast
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BoundedFourMaskFour
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Rej4.Env
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejFlagValue
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentBytes
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejEpi
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BoundedFourParse
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BoundedFourInit

/-! ### `MlDsa.AArch64.Optimized.BoundedFourShake`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.BoundedFourBatch`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.BoundedFourBatchState`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.AArch64 (Keep)

theorem Layout.frame {s t : State} {table p q : Addr} {X : List Byte} (h : Layout s table p q X)
    {regs : List Reg} {rs : List Region} (hk : Keep regs s t) (hf : Frame rs s.mem t.mem)
    (ha : ∀r∈rs,(⟨q,X.length+2⟩ : Region).Disjoint r) : Layout t table p q X := by
  rcases h with ⟨hs,he,hx,ho,ht,hr,htr,hw⟩
  refine ⟨hs,he,?_,ho,ht,by simpa only [hk.rd,hk.wr] using hr,
    by simpa only [hk.rd,hk.wr] using htr,by simpa only [hk.wr] using hw⟩
  intro i hi
  rw [hf.bytes ha (by change X.length+2≤2^64; omega_using [hs]) (by change i<X.length+2; omega_using [hi])]
  exact hx i hi

theorem ScalarLayout.frame {s t : State} {p q : Addr} {X : List Byte} (h : ScalarLayout s p q X)
    {regs : List Reg} {rs : List Region} (hk : Keep regs s t) (hf : Frame rs s.mem t.mem)
    (ha : ∀r∈rs,(⟨q,X.length+2⟩ : Region).Disjoint r) : ScalarLayout t p q X := by
  rcases h with ⟨hs,hx,ho,hr,hw⟩
  refine ⟨hs,?_,ho,by simpa only [hk.rd,hk.wr] using hr,by simpa only [hk.wr] using hw⟩
  intro i hi
  rw [hf.bytes ha (by change X.length+2≤2^64; omega_using [hs]) (by change i<X.length+2; omega_using [hi])]
  exact hx i hi

structure BatchLayout (σ : State) (b p : Addr) (X : Nat→List Byte) : Prop where
 length : ∀i<4,(X i).length=272
 vector : ∀i<4,Layout σ (b+6000) (outputAt p i) (inputAt b i) (X i)
 scalar : ∀i<4,ScalarLayout σ (outputAt p i) (inputAt b i) (X i)
 streamsApart : ∀i<4,∀r∈batchWrites b p,(⟨inputAt b i,(X i).length+2⟩ : Region).Disjoint r
 tableApart : ∀r∈batchWrites b p,(⟨b+6000,1024⟩ : Region).Disjoint r
 outputCount : ∀i<4,∀j<4,(polyR (outputAt p i)).Disjoint ⟨countAt b j,8⟩
 countRead : ∀i<4,InRegions (σ.rd++σ.wr) (countAt b i) 8
 countWrite : ∀i<4,InRegions σ.wr (countAt b i) 8

structure BatchFields (m : Mem) (b p : Addr) (L : Nat→List Zq) : Prop where
 bound : ∀i<4,(L i).length≤256
 stored : ∀i<4,Stored m (outputAt p i) (L i)
 count : ∀i<4,m.readW (countAt b i) 64=BitVec.ofNat 64 (256-(L i).length)

structure BatchInv (σ s : State) (b p : Addr) (L : Nat→List Zq) : Prop where
 keep : Keep batchRegs σ s
 frame : Frame (batchWrites b p) σ.mem s.mem
 base : s.gpr .x19=b
 output : s.gpr .x21=p
 table : TableAt s.mem (b+6000)
 fields : BatchFields s.mem b p L

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

end

/-! ## From `BoundedFourBatchStep.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.AArch64

def updateBatch (η i : Nat) (L : Nat→List Zq) (X : Nat→List Byte) : Nat→List Zq :=
 fun j=>if j=i then rbFold η (L i) (X i) else L j

theorem batchStep_ok {σ s : State} {b p : Addr} {η i : Nat} (he : η=2∨η=4)
    (hi : i<4) {L : Nat→List Zq} {X : Nat→List Byte}
    (hy : BatchLayout σ b p X) (hs : BatchInv σ s b p L)
    (h24 : s.gpr .x24=inputAt b i) (h25 : s.gpr .x25=outputAt p i)
    (h26 : s.gpr .x26=countAt b i) :
    WP isa (Impl.MlDsa.AArch64.Optimized.BoundedFour.parse true η) s fun t=>
      BatchInv σ t b p (updateBatch η i L X) ∧
      t.gpr .x24=inputAt b i+BitVec.ofNat 64 544 ∧
      t.gpr .x25=outputAt p i+BitVec.ofNat 64 1024 ∧
      t.gpr .x26=countAt b i+BitVec.ofNat 64 8 ∧ t.gpr .x27=s.gpr .x27-BitVec.ofNat 64 1 := by
  refine WP.mono (parse_ok he (hs.fields.bound i hi) (hy.length i hi)
    ((hy.vector i hi).frame hs.keep hs.frame (hy.streamsApart i hi))
    ((hy.scalar i hi).frame hs.keep hs.frame (hy.streamsApart i hi))
    hs.table (hs.fields.stored i hi) h24 h25 h26
    (by rw [hs.base]) (hs.fields.count i hi)
    (by rw [hs.keep.rd,hs.keep.wr]; exact hy.countRead i hi)
    (by rw [hs.keep.wr]; exact hy.countWrite i hi) (hy.outputCount i hi i hi))
    fun t ⟨ht,hf,hstore,hcount,t24,t25,t26,t27⟩=>?_
  refine ⟨?_,t24,t25,t26,t27⟩
  have hwide:=parseFrame_batch hi hf
  refine ⟨(hs.keep.trans ht).mono (by decide),hs.frame.trans hwide,?_,?_,
    hs.table.frame hwide hy.tableApart,?_⟩
  · rw [ht.gpr .x19 (by decide)]; exact hs.base
  · rw [ht.gpr .x21 (by decide)]; exact hs.output
  constructor
  · intro j hj
    unfold updateBatch
    split
    · exact rbFold_length_le (hs.fields.bound i hi) _
    · exact hs.fields.bound j hj
  · intro j hj
    by_cases heq : j=i
    · subst j
      simpa only [updateBatch,ite_true] using hstore
    · simp only [updateBatch,heq,ite_false]
      refine stored_frame hf ?_ (hs.fields.stored j hj) (hs.fields.bound j hj)
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact outputs_apart p hj hi heq
      · exact hy.outputCount j hj i hi
  · intro j hj
    by_cases heq : j=i
    · subst j
      simpa only [updateBatch,ite_true] using hcount
    · simp only [updateBatch,heq,ite_false]
      rw [hf.readW (Region.contains_self (countAt b j) 8) (fun r hr=>?_) (by decide)]
      · exact hs.fields.count j hj
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl
        · exact (hy.outputCount i hi j hj).symm
        · exact counts_apart b hj hi heq

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourBatch.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.AArch64

theorem BatchInv.congr {σ s : State} {b p : Addr} {L L' : Nat→List Zq}
    (h : BatchInv σ s b p L) (he : ∀i<4,L i=L' i) : BatchInv σ s b p L' := by
  refine {h with fields := ⟨?_,?_,?_⟩}
  · intro i hi; rw [←he i hi]; exact h.fields.bound i hi
  · intro i hi; rw [←he i hi]; exact h.fields.stored i hi
  · intro i hi; rw [←he i hi]; exact h.fields.count i hi

/-- The rows after the first `i` streams' parses. -/
def doneBatch (η i : Nat) (L : Nat→List Zq) (X : Nat→List Byte) : Nat→List Zq :=
 fun j=>if j<i then rbFold η (L j) (X j) else L j

/-- The batch loop before stream `i`'s parse. -/
def BatchAt (σ : State) (b p : Addr) (η : Nat) (L : Nat→List Zq) (X : Nat→List Byte)
    (i : Nat) (s : State) : Prop :=
 BatchInv σ s b p (doneBatch η i L X) ∧ s.gpr .x24=inputAt b i ∧
   s.gpr .x25=outputAt p i ∧ s.gpr .x26=countAt b i ∧ s.gpr .x27=BitVec.ofNat 64 (4-i)

theorem BatchInv.only {σ s t : State} {b p : Addr} {L : Nat→List Zq} {rs : List Reg}
    (h : BatchInv σ s b p L) (ht : Only rs s t) (hr : ∀r∈rs,r∈batchRegs := by decide) :
    BatchInv σ t b p L :=
  ⟨(h.keep.trans ht.keep).mono (fun r hm=>by
      rcases List.mem_append.mp hm with hm|hm
      · exact hm
      · exact hr r hm),by rw [ht.mem]; exact h.frame,
    by rw [ht.get .x19 (fun hm=>absurd (hr _ hm) (by decide))]; exact h.base,
    by rw [ht.get .x21 (fun hm=>absurd (hr _ hm) (by decide))]; exact h.output,
    by rw [ht.mem]; exact h.table,
    by rw [ht.mem]; exact h.fields⟩

theorem batchAt_init {σ s : State} {b p : Addr} {η : Nat}
    {L : Nat→List Zq} {X : Nat→List Byte} (hs : BatchInv σ s b p L) :
    WP isa (.block Impl.MlDsa.AArch64.Optimized.BoundedFour.batchInit) s
      (BatchAt σ b p η L X 0) := by
  unfold Impl.MlDsa.AArch64.Optimized.BoundedFour.batchInit
  refine wp_addImm (by decide) fun a ha ea=>wp_mov fun c hc ec=>
    wp_addImm (by decide) fun d hd ed=>wp_addImm (by decide) fun e he ee=>
    wp_movz fun t ht et=>wp_nil ?_
  have hO : Only [.x24,.x25,.x26,.x27] s t :=
    ((((ha.trans hc).trans hd).trans he).trans ht).mono (by decide)
  refine ⟨(hs.only hO).congr fun j _=>by simp [doneBatch],?_,?_,?_,?_⟩
  · rw [ht.get .x24,he.get .x24,hd.get .x24,hc.get .x24,ea,hs.base]
    rfl
  · rw [ht.get .x25,he.get .x25,hd.get .x25,ec,ha.get .x21,hs.output]
    exact (BitVec.add_zero _).symm
  · rw [ht.get .x26,ee,ed,hc.get .x19,ha.get .x19,hs.base,Offset.add_add]
    change _=b+BitVec.ofNat 64 (7904+8*0)
    exact congrArg (fun d=>b+BitVec.ofNat 64 d)
      (by unfold Impl.MlDsa.AArch64.Optimized.BoundedFour.counts; omega_using [])
  · rw [et]; decide

theorem batchAt_step {σ s : State} {b p : Addr} {η i : Nat} (he : η=2∨η=4) (hi : i<4)
    {L : Nat→List Zq} {X : Nat→List Byte} (hy : BatchLayout σ b p X)
    (h : BatchAt σ b p η L X i s) :
    WP isa (Impl.MlDsa.AArch64.Optimized.BoundedFour.parse true η) s
      (BatchAt σ b p η L X (i+1)) := by
  refine WP.mono (batchStep_ok he hi hy h.1 h.2.1 h.2.2.1 h.2.2.2.1)
    fun t ⟨ht,t24,t25,t26,t27⟩=>?_
  refine ⟨ht.congr fun j _=>?_,?_,?_,?_,?_⟩
  · unfold updateBatch doneBatch
    by_cases hj : j=i
    · subst hj; simp
    · by_cases hji : j<i
      · simp [hj,hji,show j<i+1 by omega_using [hji]]
      · simp [hj,hji,show ¬j<i+1 by omega_using [hj, hji]]
  · rw [t24]; unfold inputAt; rw [Offset.add_add]
    exact congrArg (fun d=>b+BitVec.ofNat 64 d) (by omega_using [])
  · rw [t25]; unfold outputAt; rw [Offset.add_add]
    exact congrArg (fun d=>p+BitVec.ofNat 64 d) (by omega_using [])
  · rw [t26]; unfold countAt; rw [Offset.add_add]
    exact congrArg (fun d=>b+BitVec.ofNat 64 d) (by omega_using [])
  · rw [t27,h.2.2.2.2,show 4-i=(4-(i+1))+1 by omega_using [hi],BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

private theorem ofNat_bne_zero {k : Nat} (h : k<2^64) :
    (BitVec.ofNat 64 k != 0)=decide (k≠0) := by
  by_cases hk : k=0
  · subst hk; rfl
  · have : BitVec.ofNat 64 k≠0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega_using [h, hk, this]
    rw [show (BitVec.ofNat 64 k != 0)=true from bne_iff_ne.mpr this]
    simp [hk]

theorem batchAt_eval {σ s : State} {b p : Addr} {η i : Nat}
    {L : Nat→List Zq} {X : Nat→List Byte} (h : BatchAt σ b p η L X i s) :
    isa.eval (.nonzero .x .x27) s=some (decide (4-i≠0)) := by
  show some (s.read .x .x27 != 0)=_
  have hrd : s.read .x .x27=s.gpr .x27 := rfl
  rw [hrd,h.2.2.2.2,ofNat_bne_zero (by omega_using [])]

theorem BatchAt.last {σ s : State} {b p : Addr} {η : Nat}
    {L : Nat→List Zq} {X : Nat→List Byte} (h : BatchAt σ b p η L X 4 s) :
    BatchInv σ s b p (fun i=>rbFold η (L i) (X i)) :=
  h.1.congr fun j hj=>by simp [doneBatch,hj]

theorem batch_ok {σ s : State} {b p : Addr} {η : Nat} (he : η=2∨η=4)
    {L : Nat→List Zq} {X : Nat→List Byte}
    (hy : BatchLayout σ b p X) (hs : BatchInv σ s b p L) :
    WP isa (Impl.MlDsa.AArch64.Optimized.BoundedFour.batch true η) s fun t=>
      BatchInv σ t b p (fun i=>rbFold η (L i) (X i)) := by
  unfold Impl.MlDsa.AArch64.Optimized.BoundedFour.batch
  refine WP.seq (WP.mono (batchAt_init (η := η) (X := X) hs) fun e he0=>?_)
  refine WP.loop (M := isa) (fun m t=>∃ i,i<4 ∧ m=4-i ∧ BatchAt σ b p η L X i t)
    (fun m t ⟨i,hi,hm,ht⟩=>?_) 4 e ⟨0,by decide,rfl,he0⟩
  subst hm
  refine WP.mono (batchAt_step he hi hy ht) fun t' ht'=>?_
  rw [batchAt_eval ht']
  by_cases hl : i+1=4
  · left
    rw [hl] at ht'
    exact ⟨by simp [hl],ht'.last⟩
  · right
    exact ⟨by simp; omega_using [hi, hl],4-(i+1),by omega_using [hi],i+1,by omega_using [hi, hl],rfl,ht'⟩

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

end

end

/-! ### `MlDsa.AArch64.Optimized.BoundedFourRound`, which only this module used -/

section

/-! ## From `BoundedFourSqueezeReady.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon

theorem squeezeLayout_covers (c : SqueezeCfg) {j : Nat} (hj : j<2) :
    ∀r∈c.stepWrites j,∃t∈c.writes,Region.Sub r t := by
  intro r hr
  simp only [SqueezeCfg.stepWrites,pairWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  have hout (i : Nat) : Region.Sub (rateR (c.at i j)) ⟨c.out i,272⟩ :=
    Offset.sub_base _ (by omega_arith)
  rcases hr with ((rfl|rfl|rfl)|(rfl|rfl|rfl))|rfl
  · exact ⟨pairR c.p,by simp [SqueezeCfg.writes],fun _ h=>h⟩
  · exact ⟨⟨c.out 0,272⟩,by simp [SqueezeCfg.out,SqueezeCfg.writes],hout 0⟩
  · exact ⟨⟨c.out 1,272⟩,by simp [SqueezeCfg.out,SqueezeCfg.writes],hout 1⟩
  · exact ⟨pairR c.q,by simp [SqueezeCfg.writes],fun _ h=>h⟩
  · exact ⟨⟨c.out 2,272⟩,by simp [SqueezeCfg.out,SqueezeCfg.writes],hout 2⟩
  · exact ⟨⟨c.out 3,272⟩,by simp [SqueezeCfg.out,SqueezeCfg.writes],hout 3⟩
  · exact ⟨X2.callR c.w,by simp [SqueezeCfg.writes],fun _ h=>h⟩

theorem squeezeLayout_call {s : State} {b : Addr} {d : Nat} (hd : d+400≤3024)
    (hw : ∀o n,o+n≤8192→InRegions s.wr (b+BitVec.ofNat 64 o) n) :
    Covers [pairR (b+BitVec.ofNat 64 d),X2.callR (squeezeCfg b).w] s.wr := by
  refine Covers.of_forall fun r hr => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact Covers.one (hw d 400 (by omega_arith))
  · exact Covers.one (hw 3024 136 (by decide))

theorem squeezeLayout_ok {s : State} {b : Addr} (hb : s.gpr .x19=b)
    (hw : ∀o n,o+n≤8192→InRegions s.wr (b+BitVec.ofNat 64 o) n) :
    SqueezeLayout s (squeezeCfg b) :=
  ⟨fun _ hj=>squeezeLayout_left hj hw,fun _ hj=>squeezeLayout_right hj hw,
    fun _ hj=>squeezeLayout_apart b hj,
    fun _ hi _ _ hkj hj=>squeezeLayout_past b hi hkj hj,
    fun _ hj=>squeezeLayout_covers _ hj,by rw [hb]; rfl,
    fun _ hj=>squeezeLayout_scratch b hj,
    by have h := squeezeLayout_call (d := 0) (by decide) hw
       rwa [BitVec.add_zero] at h,
    squeezeLayout_call (d := 400) (by decide) hw⟩

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourBatchLayout.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sample

theorem sampler_work_read {σ s : State} (hp : SamplerPre σ) (hw : s.wr=σ.wr)
    {d n : Nat} (hd : d+n≤8192) : InRegions (s.rd++s.wr) (samplerAt σ d) n := by
  obtain ⟨r,hr,hc⟩:=sampler_in_work hp hw hd
  exact ⟨r,List.mem_append_right _ hr,hc⟩

theorem inputAt_sub (b : Addr) {i : Nat} (hi : i<4) :
    Region.Sub (⟨inputAt b i,274⟩ : Region) ⟨b,8192⟩ :=
  Offset.sub_base b (d := 840+544*i) (n := 274) (k := 8192) (by omega_arith)

theorem samplerBatchLayout_ok {σ s : State} (hp : SamplerPre σ) (hw : s.wr=σ.wr)
    {X : Nat→List Byte}
    (hlen : ∀i<4,(X i).length=272)
    (hbytes : ∀i<4,∀j<272,s.mem (inputAt (samplerScratch σ) i+BitVec.ofNat 64 j)=(X i)[j]!) :
    BatchLayout s (samplerScratch σ) (samplerOut σ) X := by
  let b:=samplerScratch σ
  let p:=samplerOut σ
  have hstream (i : Nat) (hi : i<4) :
      (⟨inputAt b i,(X i).length+2⟩ : Region).Disjoint (polyR (outputAt p i)) := by
    rw [hlen i hi]
    exact (hp.output_work.symm.sub_left (inputAt_sub _ hi)).sub_right (outputAt_sub _ hi)
  have htable (i : Nat) (hi : i<4) :
      (⟨b+6000,1024⟩ : Region).Disjoint (polyR (outputAt p i)) :=
    (hp.output_work.symm.sub_left (Offset.sub_base b (d := 6000) (n := 1024) (k := 8192)
      (by decide))).sub_right (outputAt_sub _ hi)
  have hout (i : Nat) (hi : i<4) (j n : Nat) (hj : 4*j+n≤1024) :
      InRegions s.wr (coeffAddr (outputAt p i) j) n := by
    rw [hw,hp.wr]
    refine ⟨samplerOutput σ,by simp,?_⟩
    change Region.Contains ⟨p,4096⟩ ((p+BitVec.ofNat 64 (1024*i))+BitVec.ofNat 64 (4*j)) n
    rw [Offset.add_add]
    exact Offset.contains_base p (by omega_arith) (by omega_arith)
  constructor
  · exact hlen
  · intro i hi
    refine ⟨by rw [hlen i hi],by rw [hlen i hi],?_,hstream i hi,htable i hi,?_,?_,?_⟩
    · intro j hj; exact hbytes i hi j (by simpa only [hlen i hi] using hj)
    · intro d hd
      rw [hlen i hi] at hd
      change InRegions (s.rd++s.wr) ((b+BitVec.ofNat 64 (840+544*i))+BitVec.ofNat 64 d) 4
      rw [Offset.add_add]
      exact sampler_work_read hp hw (by omega_arith)
    · intro m hm
      constructor
      · change InRegions (s.rd++s.wr) ((b+BitVec.ofNat 64 6000)+BitVec.ofNat 64 (64*m)) 16
        rw [Offset.add_add]
        exact sampler_work_read hp hw (by omega_arith)
      · change InRegions (s.rd++s.wr) (((b+BitVec.ofNat 64 6000)+BitVec.ofNat 64 (64*m))+BitVec.ofNat 64 32) 8
        rw [Offset.add_add,Offset.add_add]
        exact sampler_work_read hp hw (by omega_arith)
    · intro j hj; exact hout i hi j 16 (by omega_arith)
  · intro i hi
    refine ⟨by rw [hlen i hi],?_,?_,?_,?_⟩
    · intro j hj; exact hbytes i hi j (by simpa only [hlen i hi] using hj)
    · exact (hstream i hi).sub_left (Region.sub_prefix (by omega_arith))
    · intro d hd
      rw [hlen i hi] at hd
      change InRegions (s.rd++s.wr) ((b+BitVec.ofNat 64 (840+544*i))+BitVec.ofNat 64 d) 1
      rw [Offset.add_add]
      exact sampler_work_read hp hw (by omega_arith)
    · intro j hj; exact hout i hi j 4 (by omega_arith)
  · intro i hi r hr
    rw [hlen i hi]
    rcases (show r=⟨p,4096⟩∨r=⟨b+7904#64,32⟩ by simpa [batchWrites] using hr) with rfl|rfl
    · exact hp.output_work.symm.sub_left (inputAt_sub _ hi)
    · exact Offset.disjoint b (d := 840+544*i) (e := 7904) (n := 274) (k := 32)
        (by omega_arith) (by omega_arith) (by decide)
  · intro r hr
    rcases (show r=⟨p,4096⟩∨r=⟨b+7904#64,32⟩ by simpa [batchWrites] using hr) with rfl|rfl
    · exact hp.output_work.symm.sub_left (Offset.sub_base b (d := 6000) (n := 1024) (k := 8192) (by decide))
    · exact Offset.disjoint b (d := 6000) (e := 7904) (n := 1024) (k := 32) (by decide) (by decide) (by decide)
  · intro i hi j hj
    exact (hp.output_work.sub_left (outputAt_sub _ hi)).sub_right
      (Offset.sub_base b (d := 7904+8*j) (n := 8) (k := 8192) (by omega_arith))
  · intro i hi; exact sampler_work_read hp hw (by omega_arith)
  · intro i hi; exact sampler_in_work hp hw (by omega_arith)

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourSqueezeTwo.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon

def squeezeAllRegs : List Reg := squeezeRegs++[.x22,.x23]

structure SqueezePost (s t : State) (b : Addr) (A : Nat→Spec.Sha3.State) : Prop where
 keep : RegKeep squeezeAllRegs s t
 frame : Frame (squeezeCfg b).writes s.mem t.mem
 first : PairAt t.mem b (Resident.permuted (A 0) 2) (Resident.permuted (A 1) 2)
 second : PairAt t.mem (b+400#64) (Resident.permuted (A 2) 2) (Resident.permuted (A 3) 2)
 streams : ∀i<4,Stream136 t.mem ((squeezeCfg b).out i) 2 (A i)

theorem squeezeTwo_ok (sha3 : Bool) {s : State} {b : Addr} {A : Nat→Spec.Sha3.State}
    (hb : s.gpr .x19=b)
    (hP : PairAt s.mem b (A 0) (A 1)) (hQ : PairAt s.mem (b+400#64) (A 2) (A 3))
    (hw : ∀o n,o+n≤8192→InRegions s.wr (b+BitVec.ofNat 64 o) n) :
    WP isa (Impl.MlDsa.AArch64.Optimized.BoundedFour.squeezeTwo sha3) s fun t=>
      SqueezePost s t b A := by
  unfold Impl.MlDsa.AArch64.Optimized.BoundedFour.squeezeTwo
  refine WP.seq (WP.mono (squeezeArgs_ok s) fun u ⟨⟨⟨h22,h23,h24,h25,h26,h27,h28,hm⟩,hk⟩,_⟩=>?_)
  rw [hb] at h22 h23 h24 h25 h26 h27
  have hi : SqueezeInv u u (squeezeCfg b) A 0 := by
    refine ⟨by decide,RegKeep.refl _ _,Frame.refl _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hm]; exact hP
    · rw [hm]; exact hQ
    · intro i hi; exact stream136_zero _ _ _
    · exact h22
    · exact h23
    · simpa only [SqueezeCfg.at,SqueezeCfg.out,squeezeCfg,Nat.reduceEqDiff,ite_true,
        Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h24
    · simpa only [SqueezeCfg.at,SqueezeCfg.out,squeezeCfg,Nat.reduceEqDiff,ite_true,ite_false,
        Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h25
    · simpa only [SqueezeCfg.at,SqueezeCfg.out,squeezeCfg,Nat.reduceEqDiff,ite_true,ite_false,
        Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h26
    · simpa only [SqueezeCfg.at,SqueezeCfg.out,squeezeCfg,Nat.reduceEqDiff,ite_false,
        Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h27
    · exact h28
  have hl : SqueezeLayout u (squeezeCfg b) := squeezeLayout_ok
    (by rw [hk.gpr .x19 (by decide),hb]) (fun o n hn=>by
    rw [hk.wr]; exact hw o n hn)
  refine WP.mono (squeezeLoop_ok sha3 hl hi (by decide)) fun t ht=>?_
  have hr : RegKeep [.x22,.x23,.x24,.x25,.x26,.x27,.x28] s u := ⟨hk.gpr,hk.rd,hk.wr,hk.sp⟩
  refine ⟨(hr.trans ht.keep).mono (by decide),?_,ht.first,ht.second,ht.streams⟩
  rw [←hm]; exact ht.frame

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourRunState.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.Sha3.AArch64.Neon

structure SamplerRun (κ : BitVec 64) (σ s : State) (A : Nat→Spec.Sha3.State) (L : Nat→List Zq) : Prop where
 env : ResidentRej.EnvAt κ 4 σ s
 pair0 : PairAt s.mem (samplerScratch σ) (A 0) (A 1)
 pair1 : PairAt s.mem (samplerScratch σ+400#64) (A 2) (A 3)
 table : TableAt s.mem (samplerScratch σ+6000)
 fields : BatchFields s.mem (samplerScratch σ) (samplerOut σ) L

theorem Ready.running {σ s : State} (h : Ready σ s) : SamplerRun (samplerSeed σ) σ s (samplerA σ) (fun _=>[]) := by
  refine ⟨h.env,?_,?_,h.table,⟨by simp,by intro i hi j hj; simp at hj,?_⟩⟩
  · have hh:=h.pair 0 (by decide)
    change PairAt s.mem (samplerScratch σ+0#64) (samplerA σ 0) (samplerA σ 1) at hh
    rw [BitVec.add_zero] at hh
    exact hh
  · exact h.pair 1 (by decide)
  · intro i hi; exact h.counts i hi

theorem squeezeWrites_sub {b : Addr} {r : Region}
    (hr : r∈(squeezeCfg b).writes) : Region.Sub r ⟨b,4096⟩ := by
  simp only [SqueezeCfg.writes,squeezeCfg,pairR,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Region.sub_prefix (by decide)
  · exact Offset.sub_base b (d := 400) (n := 400) (k := 4096) (by decide)
  · exact Offset.sub_base b (d := 840) (n := 272) (k := 4096) (by omega_arith)
  · exact Offset.sub_base b (d := 1384) (n := 272) (k := 4096) (by omega_arith)
  · exact Offset.sub_base b (d := 1928) (n := 272) (k := 4096) (by omega_arith)
  · exact Offset.sub_base b (d := 2472) (n := 272) (k := 4096) (by omega_arith)
  · exact Offset.sub_base b (d := 3024) (n := 136) (k := 4096) (by decide)

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourSqueezeStage.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sample
open VG.Proof.Sha3.AArch64.Neon

theorem squeezeStage_ok {κ : BitVec 64} (sha3 : Bool) {σ s : State} (hp : SamplerPre σ)
    {A : Nat→Spec.Sha3.State} {L : Nat→List Zq} (hs : SamplerRun κ σ s A L) :
    WP isa (Impl.MlDsa.AArch64.Optimized.BoundedFour.squeezeTwo sha3) s fun t=>
      SamplerRun κ σ t (fun i=>Resident.permuted (A i) 2) L ∧
      (∀i<4,Stream136 t.mem (inputAt (samplerScratch σ) i) 2 (A i)) := by
  refine WP.mono (squeezeTwo_ok sha3 hs.env.x19 hs.pair0 hs.pair1
    (fun o n h=>sampler_in_work hp hs.env.wr h)) fun t ht=>?_
  have hlow : ∀r∈(squeezeCfg (samplerScratch σ)).writes,
      Region.Sub r ⟨samplerScratch σ,4096⟩ := fun _ hr=>squeezeWrites_sub hr
  have ho' : (samplerOutput σ).Disjoint (⟨samplerScratch σ,4096⟩ : Region) :=
    hp.output_work.sub_right (Region.sub_prefix (by decide))
  have htable : (⟨samplerScratch σ+6000,1024⟩ : Region).Disjoint ⟨samplerScratch σ,4096⟩ := by
    have hh := (Offset.disjoint (samplerScratch σ)
      (d := 6000) (e := 0) (n := 1024) (k := 4096) (by decide) (by decide) (by decide))
    simp only [BitVec.add_zero] at hh
    exact hh
  refine ⟨⟨?_,ht.first,ht.second,hs.table.frame ht.frame (fun r hr=>htable.sub_right (hlow r hr)),?_,⟩,?_⟩
  · exact hs.env.lowStep ht.frame (fun r hr=>fun x hx=>
      (Region.sub_prefix (by decide : 4096≤7968)) x (hlow r hr x hx))
      ht.keep.rd ht.keep.wr ht.keep.sp (fun r hr=>ht.keep.gpr r (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl <;> decide))
  · refine ⟨hs.fields.bound,?_,?_⟩
    · intro i hi
      exact stored_frame ht.frame (fun r hr=>(ho'.sub_left (outputAt_sub _ hi)).sub_right (hlow r hr))
        (hs.fields.stored i hi) (hs.fields.bound i hi)
    · intro i hi
      have hc : (⟨countAt (samplerScratch σ) i,8⟩ : Region).Disjoint ⟨samplerScratch σ,4096⟩ := by
        have hh := (Offset.disjoint (samplerScratch σ)
          (d := 7904+8*i) (e := 0) (n := 8) (k := 4096) (by omega_arith) (by omega_arith) (by decide))
        simp only [BitVec.add_zero] at hh
        exact hh
      rw [ht.frame.readW (Region.contains_self _ _) (fun r hr=>hc.sub_right (hlow r hr)) (by decide)]
      exact hs.fields.count i hi
  · intro i hi
    simpa only [squeezeCfg_out _ hi,inputAt] using ht.streams i hi

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourBatchStage.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon

theorem batchStage_ok {κ : BitVec 64} {η : Nat} (hη : η=2∨η=4) {σ s : State} (hp : SamplerPre σ)
    {A : Nat→Spec.Sha3.State} {L : Nat→List Zq} (hs : SamplerRun κ σ s A L)
    {X : Nat→List Byte}
    (hl : BatchLayout s (samplerScratch σ) (samplerOut σ) X) :
    WP isa (Impl.MlDsa.AArch64.Optimized.BoundedFour.batch true η) s fun t=>
      SamplerRun κ σ t A (fun i=>rbFold η (L i) (X i)) := by
  have hi : BatchInv s s (samplerScratch σ) (samplerOut σ) L :=
    ⟨Keep.refl _ _,Frame.refl _ _,hs.env.x19,hs.env.x21,hs.table,hs.fields⟩
  refine WP.mono (batch_ok hη hl hi) fun t ht=>?_
  have hcount : (⟨samplerScratch σ+7904#64,32⟩ : Region).Sub (samplerWorkspace σ) :=
    Offset.sub_base _ (d := 7904) (n := 32) (k := 8192) (by decide)
  have hout : (ResidentRej.saveR σ).Disjoint (samplerOutput σ) :=
    (hp.output_work.sub_right (Offset.sub_base _ (d := 7968) (n := 144) (k := 8192) (by decide))).symm
  have hsave : (ResidentRej.saveR σ).Disjoint (⟨samplerScratch σ+7904#64,32⟩ : Region) :=
    Offset.disjoint _ (d := 7968) (e := 7904) (n := 144) (k := 32) (by decide) (by decide) (by decide)
  have hpair (p : Nat) (hpn : p<2) :
      (pairR (ResidentRej.stateP σ p)).Disjoint (samplerOutput σ) :=
    (hp.output_work.sub_right (Offset.sub_base _ (d := 400*p) (n := 400) (k := 8192) (by omega_arith))).symm
  have pairKeep (p : Nat) (hpn : p<2) (a b : Spec.Sha3.State)
      (hh : PairAt s.mem (ResidentRej.stateP σ p) a b) :
      PairAt t.mem (ResidentRej.stateP σ p) a b := by
    intro i hii
    rw [ht.frame.read (pair_contains _ hii) (fun r hr=>by
      rcases (show r=samplerOutput σ∨r=⟨samplerScratch σ+7904#64,32⟩ by simpa [batchWrites,samplerOutput] using hr) with rfl|rfl
      · exact hpair p hpn
      · exact Offset.disjoint _ (d := 400*p) (e := 7904) (n := 400) (k := 32) (by omega_arith) (by omega_arith) (by decide)) (by decide)]
    exact hh i hii
  refine ⟨?_,?_,?_,ht.table,ht.fields⟩
  · exact hs.env.frameStep ht.frame (fun r hr=>by
      rcases (show r=samplerOutput σ∨r=⟨samplerScratch σ+7904#64,32⟩ by simpa [batchWrites,samplerOutput] using hr) with rfl|rfl
      · exact ⟨ResidentRej.aR 4 σ,by simp,fun _ h=>h⟩
      · exact ⟨ResidentRej.scrR σ,by simp,hcount⟩)
      (fun r hr=>by
        rcases (show r=samplerOutput σ∨r=⟨samplerScratch σ+7904#64,32⟩ by simpa [batchWrites,samplerOutput] using hr) with rfl|rfl
        · exact hout
        · exact hsave)
      ht.keep.rd ht.keep.wr ht.keep.sp (fun r hr=>ht.keep.get r (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl <;> decide))
  · have he : ResidentRej.stateP σ 0=samplerScratch σ := by change samplerScratch σ+0#64=_; exact BitVec.add_zero _
    have h0:=hs.pair0
    rw [←he] at h0 ⊢
    exact pairKeep 0 (by decide) _ _ h0
  · exact pairKeep 1 (by decide) _ _ hs.pair1

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourRound.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sample

def chunkBytes (A : Spec.Sha3.State) : List Byte :=
 List.ofFn fun i : Fin 272=>Proof.Sha3.byteOf (Resident.permuted A (i.val/136+1)) (i.val%136)

theorem chunkBytes_length (A : Spec.Sha3.State) : (chunkBytes A).length=272 := List.length_ofFn

theorem chunkBytes_get (A : Spec.Sha3.State) {i : Nat} (hi : i<272) :
    (chunkBytes A)[i]! =Proof.Sha3.byteOf (Resident.permuted A (i/136+1)) (i%136) := by
  simp only [chunkBytes,List.getElem!_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some]

theorem sampleRound_ok {κ : BitVec 64} (sha3 : Bool) {η : Nat} (hη : η=2∨η=4) {σ s : State}
    (hp : SamplerPre σ) {A : Nat→Spec.Sha3.State} {L : Nat→List Zq} (hs : SamplerRun κ σ s A L) :
    WP isa (.seq (Impl.MlDsa.AArch64.Optimized.BoundedFour.squeezeTwo sha3)
      (Impl.MlDsa.AArch64.Optimized.BoundedFour.batch true η)) s fun t=>
      SamplerRun κ σ t (fun i=>Resident.permuted (A i) 2) (fun i=>rbFold η (L i) (chunkBytes (A i))) := by
  refine WP.seq (WP.mono (squeezeStage_ok sha3 hp hs) fun t ⟨ht,hstreams⟩=>?_)
  have hl : BatchLayout t (samplerScratch σ) (samplerOut σ) (fun i=>chunkBytes (A i)) :=
    samplerBatchLayout_ok hp ht.env.wr (fun _ _=>chunkBytes_length _) (fun i hi j hj=>by
      rw [chunkBytes_get _ hj]
      exact stream136_byte (hstreams i hi) (by omega_arith))
  exact batchStage_ok hη hp ht hl

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

end

end

/-! ## From `BoundedFourCore.lean` -/

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/BoundedFourAdaptive.lean`, which only this module imported.
section

/-! ## From `BoundedFourRunFlags.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlKem.AArch64

theorem SamplerRun.only {κ : BitVec 64} {σ s t : State} {A : Nat→Spec.Sha3.State} {L : Nat→List Zq}
    (h : SamplerRun κ σ s A L) {rs : List Reg} (ht : Only rs s t)
    (hr : ∀r∈[Reg.x19,.x20,.x21,.x30],r∉rs) : SamplerRun κ σ t A L := by
  refine ⟨h.env.lowStep (rs := []) (by rw [ht.mem]; exact Frame.refl _ _) (by simp)
    ht.rd ht.wr ht.sp (fun r h=>ht.get r (hr r h)),?_,?_,?_,?_⟩ <;>
    rw [ht.mem]
  · exact h.pair0
  · exact h.pair1
  · exact h.table
  · exact h.fields

def countFlag (L : Nat→List Zq) : BitVec 64 := foldedFlags (fun i=>BitVec.ofNat 64 (256-(L i).length)) 3

theorem countFlag_zero {L : Nat→List Zq} (h : ∀i<4,(L i).length≤256) :
    countFlag L=0#64 ↔∀i<4,(L i).length=256 := by
  rw [countFlag,ResidentRej.foldedFlags_zero]
  constructor
  · intro hz i hi
    have hh:=congrArg BitVec.toNat (hz i hi)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega_using [])] at hh
    change 256-(L i).length=0 at hh
    have:=h i hi
    omega_using [hh, this]
  · intro hz i hi
    rw [hz i hi]

theorem flagsStage_ok {κ : BitVec 64} {σ s : State} (hp : SamplerPre σ) {A : Nat→Spec.Sha3.State}
    {L : Nat→List Zq} (hs : SamplerRun κ σ s A L) :
    WP isa (.block Impl.MlDsa.AArch64.Optimized.BoundedFour.flags) s fun t=>
      SamplerRun κ σ t A L ∧t.gpr .x27=countFlag L := by
  refine WP.mono (flags_ok hs.env.x19 hs.fields.count
    (fun i hi=>sampler_work_read hp hs.env.wr (by omega_using [hi]))) fun t ⟨⟨ht,hflag⟩,_⟩=>?_
  exact ⟨hs.only ht (by decide),hflag⟩

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourAdaptive.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.AArch64

theorem SamplerRun.congr {κ : BitVec 64} {σ s : State} {A : Nat→Spec.Sha3.State} {L K : Nat→List Zq}
    (h : SamplerRun κ σ s A L) (he : ∀i<4,L i=K i) : SamplerRun κ σ s A K := by
  refine ⟨h.env,h.pair0,h.pair1,h.table,⟨?_,?_,?_⟩⟩
  · intro i hi; rw [←he i hi]; exact h.fields.bound i hi
  · intro i hi; rw [←he i hi]; exact h.fields.stored i hi
  · intro i hi; rw [←he i hi]; exact h.fields.count i hi

theorem countFlag_congr {L K : Nat→List Zq} (he : ∀i<4,L i=K i) : countFlag L=countFlag K := by
  unfold countFlag foldedFlags
  change ((BitVec.ofNat 64 (256-(L 0).length)|||BitVec.ofNat 64 (256-(L 1).length))|||
    BitVec.ofNat 64 (256-(L 2).length))|||BitVec.ofNat 64 (256-(L 3).length)=_
  rw [he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide)]
  rfl

theorem rowsFull_congr {η : Nat} {L : Nat→List Zq} {X : Nat→List Byte} (hb : ∀i<4,(L i).length≤256)
    (hz : countFlag L=0#64) : ∀i<4,L i=rbFold η (L i) (X i) := fun i hi=>
  (rbFold_full ((countFlag_zero hb).mp hz i hi) _).symm

/-- A pass, with `κ` passes left before it. -/
structure Passed (κ : BitVec 64) (σ t : State) (A : Nat→Spec.Sha3.State) (L : Nat→List Zq) : Prop where
 run : SamplerRun (κ-1#64) σ t A L
 flag : t.gpr .x27=countFlag L
 more : t.gpr .x8=(κ-1#64)*countFlag L

theorem passEnd_ok {κ : BitVec 64} {σ s : State} {A : Nat→Spec.Sha3.State} {L : Nat→List Zq}
    (hs : SamplerRun κ σ s A L) (hf : s.gpr .x27=countFlag L) :
    WP isa (.block Impl.MlDsa.AArch64.Optimized.BoundedFour.passEnd) s fun t=>Passed κ σ t A L := by
  refine wp_subImm (by decide) fun a ha ea=>wp_mul fun t ht et=>wp_nil ?_
  have e20 : t.gpr .x20=κ-1#64 := by rw [ht.get .x20,ea,hs.env.x20]
  have hm : t.mem=s.mem := ht.mem.trans ha.mem
  refine ⟨⟨⟨by rw [ht.rd,ha.rd]; exact hs.env.rd,by rw [ht.wr,ha.wr]; exact hs.env.wr,
    by rw [ht.sp,ha.sp]; exact hs.env.sp,by rw [ht.get .x19,ha.get .x19]; exact hs.env.x19,e20,
    by rw [ht.get .x21,ha.get .x21]; exact hs.env.x21,
    by rw [ht.get .x30,ha.get .x30]; exact hs.env.x30,by rw [hm]; exact hs.env.savedG,
    by rw [hm]; exact hs.env.savedV,by rw [hm]; exact hs.env.frame⟩,by rw [hm]; exact hs.pair0,
    by rw [hm]; exact hs.pair1,by rw [hm]; exact hs.table,by rw [hm]; exact hs.fields⟩,?_,?_⟩
  · rw [ht.get .x27,ha.get .x27]; exact hf
  · rw [et,ea,hs.env.x20,ha.get .x27,hf]

theorem pass_ok (sha3 : Bool) {η : Nat} (hη : η=2∨η=4) {κ : BitVec 64} {σ s : State}
    (hp : SamplerPre σ) {A : Nat→Spec.Sha3.State} {L : Nat→List Zq} (hs : SamplerRun κ σ s A L) :
    WP isa (Impl.MlDsa.AArch64.Optimized.BoundedFour.pass sha3 true η) s fun t=>
      Passed κ σ t (fun i=>Resident.permuted (A i) 2) (fun i=>rbFold η (L i) (chunkBytes (A i))) := by
  have hc:=WP.seq (WP.mono (sampleRound_ok sha3 hη hp hs) fun t ht=>
    WP.seq (WP.mono (flagsStage_ok hp ht) fun u ⟨hu,hf⟩=>passEnd_ok hu hf))
  unfold Impl.MlDsa.AArch64.Optimized.BoundedFour.pass
  simpa only [WP.seq_iff (M := isa)] using hc

theorem Passed.eval {κ : BitVec 64} {σ t : State} {A : Nat→Spec.Sha3.State} {L : Nat→List Zq}
    (h : Passed κ σ t A L) : isa.eval (.nonzero .x .x8) t=some ((κ-1#64)*countFlag L != 0) := by
  rw [eval_nonzero,h.more]

/-- The rows after both passes. -/
def twoPasses (η : Nat) (A : Nat→Spec.Sha3.State) (L : Nat→List Zq) : Nat→List Zq :=
 fun i=>rbFold η (rbFold η (L i) (chunkBytes (A i))) (chunkBytes (Resident.permuted (A i) 2))

def Done (σ t : State) (L : Nat→List Zq) : Prop :=
 ∃κ A',SamplerRun κ σ t A' L ∧ t.gpr .x27=countFlag L

/-- The loop's states: before the first pass, and before the second if it runs. -/
def PassInv (η : Nat) (σ : State) (A : Nat→Spec.Sha3.State) (L : Nat→List Zq) (m : Nat) (s : State) : Prop :=
 (m=2 ∧ SamplerRun 2#64 σ s A L) ∨
 (m=1 ∧ SamplerRun 1#64 σ s (fun i=>Resident.permuted (A i) 2) (fun i=>rbFold η (L i) (chunkBytes (A i))))

theorem Passed.first {η : Nat} {σ t : State} {A : Nat→Spec.Sha3.State} {L : Nat→List Zq}
    (h : Passed 2#64 σ t (fun i=>Resident.permuted (A i) 2) (fun i=>rbFold η (L i) (chunkBytes (A i)))) :
    (isa.eval (.nonzero .x .x8) t=some false→Done σ t (twoPasses η A L)) ∧
    (isa.eval (.nonzero .x .x8) t=some true→PassInv η σ A L 1 t) := by
  rw [h.eval,show (2#64-1#64)=1#64 from rfl,BitVec.one_mul]
  refine ⟨fun hz=>?_,fun _=>.inr ⟨rfl,h.run⟩⟩
  have hz' : countFlag (fun i=>rbFold η (L i) (chunkBytes (A i)))=0#64 := by simpa using hz
  have he := rowsFull_congr (η := η) (X := fun i=>chunkBytes (Resident.permuted (A i) 2)) h.run.fields.bound hz'
  exact ⟨_,_,h.run.congr he,h.flag.trans (countFlag_congr he)⟩

theorem Passed.second {η : Nat} {σ t : State} {A : Nat→Spec.Sha3.State} {L : Nat→List Zq}
    (h : Passed 1#64 σ t (fun i=>Resident.permuted (Resident.permuted (A i) 2) 2) (twoPasses η A L)) :
    isa.eval (.nonzero .x .x8) t=some false ∧ Done σ t (twoPasses η A L) := by
  refine ⟨?_,_,_,h.run,h.flag⟩
  rw [h.eval,show (1#64-1#64)=0#64 from rfl,BitVec.zero_mul]
  rfl

theorem passes_ok (sha3 : Bool) {η : Nat} (hη : η=2∨η=4) {σ s : State}
    (hp : SamplerPre σ) {A : Nat→Spec.Sha3.State} {L : Nat→List Zq} (hs : SamplerRun 2#64 σ s A L) :
    WP isa (.loop (Impl.MlDsa.AArch64.Optimized.BoundedFour.pass sha3 true η) (.nonzero .x .x8)) s fun t=>
      Done σ t (twoPasses η A L) := by
  refine WP.loop (M := isa) (PassInv η σ A L) (fun m t ht=>?_) 2 s (.inl ⟨rfl,hs⟩)
  rcases ht with ⟨rfl,ht⟩|⟨rfl,ht⟩
  · refine WP.mono (pass_ok sha3 hη hp ht) fun u hu=>?_
    cases he : isa.eval (.nonzero .x .x8) u with
    | none => rw [hu.eval] at he; exact absurd he (by simp)
    | some b =>
      cases b with
      | false => exact .inl ⟨rfl,hu.first.1 he⟩
      | true => exact .inr ⟨rfl,1,by decide,hu.first.2 he⟩
  · exact WP.mono (pass_ok sha3 hη hp ht) fun u hu=>.inl hu.second

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/BoundedFourFinish.lean`, which only this module imported.
section

/-! ## From `BoundedFourMasked.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sample

def resultWord (L : List Zq) (j : Nat) : BitVec 32 := if L.length=256 then zw (L.getD j 0) else 0#32

/-! ## The calls of the shared setup and masking -/

/-- The state in which a leaf that a call keeping the link in `x12` runs starts. -/
def leafEntry (s : State) : State := (s.write .x .x12 (s.gpr .x30)).callEntry

theorem leafEntry_gpr (s : State) {r : Reg} (h : r∉[Reg.x12,.x16,.x17,.x30]) :
    (leafEntry s).gpr r=s.gpr r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  rw [leafEntry,State.callEntry_gpr _ (by simp [linkRegs,h.2.1,h.2.2.1,h.2.2.2]),
    RegUpd.gpr_write_of_ne _ _ _ h.1]

theorem leafEntry_mem (s : State) : (leafEntry s).mem=s.mem := rfl
theorem leafEntry_rd (s : State) : (leafEntry s).rd=s.rd := rfl
theorem leafEntry_wr (s : State) : (leafEntry s).wr=s.wr := rfl
theorem leafEntry_sp (s : State) : (leafEntry s).sp=s.sp := rfl
theorem leafEntry_v (s : State) : (leafEntry s).v=s.v := rfl

/-- `x30` restored after the leaf. -/
abbrev relink (s u : State) : State := u.write .x .x30 (s.gpr .x30)

theorem relink_gpr (s u : State) {r : Reg} (h : r≠.x30) : (relink s u).gpr r=u.gpr r :=
  RegUpd.gpr_write_of_ne _ _ _ h

theorem leafEntry_seed (σ : State) : samplerSeed (leafEntry σ)=samplerSeed σ := leafEntry_gpr σ (by decide)
theorem leafEntry_out (σ : State) : samplerOut (leafEntry σ)=samplerOut σ := leafEntry_gpr σ (by decide)
theorem leafEntry_scr (σ : State) : samplerScratch (leafEntry σ)=samplerScratch σ := leafEntry_gpr σ (by decide)

theorem leafEntry_pre {σ : State} (hp : SamplerPre σ) : SamplerPre (leafEntry σ) := by
  have h1 : samplerSeeds (leafEntry σ)=samplerSeeds σ := by unfold samplerSeeds; rw [leafEntry_seed]
  have h2 : samplerOutput (leafEntry σ)=samplerOutput σ := by unfold samplerOutput; rw [leafEntry_out]
  have h3 : samplerWorkspace (leafEntry σ)=samplerWorkspace σ := by unfold samplerWorkspace; rw [leafEntry_scr]
  exact ⟨by rw [leafEntry_rd,h1]; exact hp.rd,by rw [leafEntry_wr,h2,h3]; exact hp.wr,
    by rw [h1,h2]; exact hp.seed_output,by rw [h1,h3]; exact hp.seed_work,by rw [h2,h3]; exact hp.output_work⟩

theorem saved_kept : ∀i<10,Impl.MlDsa.AArch64.Sample.Rej4.saved[i]!∉[Reg.x12,.x16,.x17,.x30] := by decide

theorem leafEntry_ready {σ u : State} (h : Ready (leafEntry σ) u) : Ready σ (relink σ u) := by
  have hat (o : Nat) : ResidentRej.at' (leafEntry σ) o=ResidentRej.at' σ o :=
    congrArg (· + BitVec.ofNat 64 o) (leafEntry_scr σ)
  have hA (i : Nat) : samplerA (leafEntry σ) i=samplerA σ i := by
    unfold samplerA samplerSeedAt; rw [leafEntry_seed,leafEntry_mem]
  have e := h.env
  refine ⟨⟨⟨e.rd.trans (leafEntry_rd σ),e.wr.trans (leafEntry_wr σ),e.sp.trans (leafEntry_sp σ),?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_⟩
  · rw [relink_gpr _ _ (by decide),e.x19]; exact leafEntry_scr σ
  · rw [relink_gpr _ _ (by decide),e.x20]; exact leafEntry_seed σ
  · rw [relink_gpr _ _ (by decide),e.x21]; exact leafEntry_out σ
  · exact (RegUpd.gpr_write_self _ _ _ _).trans (BitVec.setWidth_eq _)
  · intro i hi
    have := e.savedG i hi
    rw [hat,leafEntry_gpr σ (saved_kept i hi)] at this
    exact this
  · intro i hi
    have := e.savedV i hi
    rw [hat,leafEntry_v] at this
    exact this
  · have hf := e.frame
    unfold ResidentRej.aR ResidentRej.scrR at hf
    have h1 : (⟨ResidentRej.aP (leafEntry σ),1024*4⟩ : Region)=⟨ResidentRej.aP σ,1024*4⟩ := by
      rw [show ResidentRej.aP (leafEntry σ)=ResidentRej.aP σ from leafEntry_out σ]
    have h2 : VG.Proof.MlDsa.AArch64.Sample.Rej4.scrR (leafEntry σ)=
        VG.Proof.MlDsa.AArch64.Sample.Rej4.scrR σ := by
      unfold VG.Proof.MlDsa.AArch64.Sample.Rej4.scrR
      rw [show VG.Proof.MlDsa.AArch64.Sample.Rej4.scr (leafEntry σ)=
        VG.Proof.MlDsa.AArch64.Sample.Rej4.scr σ from leafEntry_scr σ]
    rw [h1,h2,leafEntry_mem] at hf
    exact hf
  · intro p hp
    have hh := h.pair p hp
    rw [hA,hA,show ResidentRej.stateP (leafEntry σ) p=ResidentRej.stateP σ p from hat _] at hh
    exact hh
  · intro i hi
    have hh := h.counts i hi
    rw [show ResidentRej.scr (leafEntry σ)=ResidentRej.scr σ from leafEntry_scr σ] at hh
    exact hh
  · have hh := h.table
    rw [show ResidentRej.scr (leafEntry σ)=ResidentRej.scr σ from leafEntry_scr σ] at hh
    exact hh

theorem setup_leaf : CallLink.Leaf [.x12] (.block samplerSetup) := ⟨rfl,by lit_decide⟩
theorem mask_leaf : CallLink.Leaf [.x12] maskFour := ⟨rfl,by lit_decide⟩

theorem setupCall_ok {σ : State} (hp : SamplerPre σ) :
    WP isa (Impl.CallLink.AArch64.viaReg .x12 "vg_mldsa_rej_bounded_setup" (.block samplerSetup)) σ (Ready σ) :=
  CallLink.viaReg_wp setup_leaf (by decide) (samplerSetup_ok (leafEntry_pre hp)) fun _ h=>leafEntry_ready h

structure Sampled (κ : BitVec 64) (σ s : State) (L : Nat→List Zq) : Prop where
 env : ResidentRej.EnvAt κ 4 σ s
 bound : ∀i<4,(L i).length≤256
 words : ∀i<4,∀j<256,coeffAt s.mem (outputAt (samplerOut σ) i) j=resultWord (L i) j
 flag : s.gpr .x27=countFlag L

/-- What the call of the shared masking does. -/
structure MaskedRows (σ s : State) (b p : Addr) : Prop where
 keep : VG.Proof.MlKem.AArch64.Keep [.x3,.x4,.x5,.x6,.x12,.x16,.x17] σ s
 frame : Frame [⟨p,4096⟩] σ.mem s.mem
 words : ∀i<4,∀j<256,coeffAt s.mem (outputAt p i) j=maskedWord σ.mem b p i j

theorem MaskRows.relink {s t : State} {b p : Addr} (h : MaskRows (leafEntry s) t b p 4) :
    MaskedRows s (relink s t) b p := by
  refine ⟨⟨fun r hr=>?_,h.keep.rd,h.keep.wr,h.keep.sp,h.keep.vcs⟩,h.frame,fun i hi j hj=>?_⟩
  · by_cases h30 : r=.x30
    · rw [h30]; exact (RegUpd.gpr_write_self _ _ _ _).trans (BitVec.setWidth_eq _)
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
      rw [relink_gpr _ _ h30,h.keep.get r (by simp [hr]),leafEntry_gpr s (by simp [hr,h30])]
  · exact (h.words i hi j hj).trans (ite_eq_left hi)

theorem maskCall_ok {s : State} {b p : Addr} (hb : s.gpr .x19=b) (hp : s.gpr .x21=p)
    (hbound : ∀i<4,(s.mem.readW (countAt b i) 64).toNat≤256)
    (hrc : ∀i<4,InRegions (s.rd++s.wr) (countAt b i) 8)
    (hr : ∀i<4,∀j<64,InRegions (s.rd++s.wr) (outputAt p i+BitVec.ofNat 64 (16*j)) 16)
    (hw : ∀i<4,∀j<64,InRegions s.wr (outputAt p i+BitVec.ofNat 64 (16*j)) 16)
    (hsep : ∀i<4,∀j<4,(⟨countAt b i,8⟩ : Region).Disjoint (Proof.MlDsa.Sample.polyR (outputAt p j))) :
    WP isa (Impl.CallLink.AArch64.viaReg .x12 "vg_mldsa_rej_bounded_mask" maskFour) s
      (fun t=>MaskedRows s t b p) :=
  CallLink.viaReg_wp mask_leaf (by decide)
    (maskFour_ok (s := leafEntry s) ((leafEntry_gpr s (by decide)).trans hb)
      ((leafEntry_gpr s (by decide)).trans hp) hbound hrc hr hw hsep) fun _ h=>h.relink

theorem maskStage_ok {κ : BitVec 64} {σ s : State} (hp : SamplerPre σ) {A : Nat→Spec.Sha3.State}
    {L : Nat→List Zq} (hs : SamplerRun κ σ s A L) (hf : s.gpr .x27=countFlag L) :
    WP isa (Impl.CallLink.AArch64.viaReg .x12 "vg_mldsa_rej_bounded_mask" maskFour) s (fun t=>Sampled κ σ t L) := by
  have hout (i j : Nat) (hi : i<4) (hj : j<64) :
      InRegions s.wr (outputAt (samplerOut σ) i+BitVec.ofNat 64 (16*j)) 16 := by
    rw [hs.env.wr,hp.wr]
    refine ⟨samplerOutput σ,by simp,?_⟩
    unfold outputAt
    rw [Offset.add_add]
    exact Offset.contains_base _ (by omega_using [hi, hj]) (by omega_using [hi, hj])
  refine WP.mono (maskCall_ok hs.env.x19 hs.env.x21
    (fun i hi=>by rw [hs.fields.count i hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega_using [])]; omega_using [])
    (fun i hi=>sampler_work_read hp hs.env.wr (by omega_using [hi]))
    (fun i hi j hj=>by obtain ⟨r,hr,hc⟩:=hout i j hi hj; exact ⟨r,List.mem_append_right _ hr,hc⟩)
    (fun i hi j hj=>hout i j hi hj)
    (fun i hi j hj=>(hp.output_work.symm.sub_left
      (Offset.sub_base _ (d := 7904+8*i) (n := 8) (k := 8192) (by omega_using [hi]))).sub_right (outputAt_sub _ hj)))
    fun t ht=>?_
  refine ⟨?_,hs.fields.bound,?_,(ht.keep.get .x27).trans hf⟩
  · exact hs.env.frameStep ht.frame (fun r hr=>by
      rw [List.mem_singleton.mp hr]
      exact ⟨ResidentRej.aR 4 σ,by simp,fun _ h=>h⟩)
      (fun r hr=>by rw [List.mem_singleton.mp hr]; exact
        (hp.output_work.sub_right (Offset.sub_base _ (d := 7968) (n := 144) (k := 8192) (by decide))).symm)
      ht.keep.rd ht.keep.wr ht.keep.sp (fun r hr=>ht.keep.get r (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl <;> decide))
  · intro i hi j hj
    rw [ht.words i hi j hj]
    unfold maskedWord resultWord
    rw [hs.fields.count i hi]
    by_cases hfull : (L i).length=256
    · rw [hfull,ite_eq_left rfl,ite_eq_left rfl]
      exact hs.fields.stored i hi j (by omega_using [hj, hfull])
    · have hn : BitVec.ofNat 64 (256-(L i).length)≠0#64 := by
        intro he
        have hh:=congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega_using [])] at hh
        change 256-(L i).length=0 at hh
        have:=hs.fields.bound i hi
        omega_using [hfull, hh, this]
      rw [ite_eq_right hn,ite_eq_right hfull]

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourFinish.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlKem.AArch64

local instance (L : Nat→List Zq) : Decidable (∀i<4,(L i).length=256) :=
 Nat.decidableBallLT 4 (fun i _=>(L i).length=256)

structure Result (σ t : State) (L : Nat→List Zq) : Prop where
 abi : abiPreserved σ t
 frame : Frame [samplerOutput σ,samplerWorkspace σ] σ.mem t.mem
 rd : t.rd=σ.rd
 wr : t.wr=σ.wr
 words : ∀i<4,∀j<256,coeffAt t.mem (outputAt (samplerOut σ) i) j=resultWord (L i) j
 status : t.gpr .x0=if (∀i<4,(L i).length=256) then 1#64 else 0#64

theorem finish_ok {κ : BitVec 64} {σ s : State} (hp : SamplerPre σ) {L : Nat→List Zq} (h : Sampled κ σ s L) :
    WP isa (.block (([.subImm .x .x27 .x27 1,.lsr .x .x27 .x27 63] : List Instr)++
      Impl.MlDsa.AArch64.Sample.Rej4.epi)) s (fun t=>Result σ t L) := by
  refine wp_subImm (by decide) fun a ha ea=>wp_lsr (by decide) fun b hb eb=>?_
  have he : ResidentRej.EnvAt κ 4 σ b := h.env.lowStep (rs := [])
    (by rw [hb.mem,ha.mem]; exact Frame.refl _ _) (by simp)
    (hb.rd.trans ha.rd) (hb.wr.trans ha.wr) (hb.sp.trans ha.sp)
    (fun r hr=>by
      have hn : r∉[Reg.x27] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl <;> decide
      rw [hb.get r hn,ha.get r hn])
  have hbound : (countFlag L).toNat<512 := ResidentRej.foldedFlags_bound _ _ (fun i hi=>by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega_using [])]
    omega_using [])
  have eflag : b.gpr .x27=if (∀i<4,(L i).length=256) then 1#64 else 0#64 := by
    rw [eb,ea,h.flag,ResidentRej.smallFlag_status _ hbound]
    by_cases hz : countFlag L=0#64
    · rw [ite_eq_left hz,ite_eq_left ((countFlag_zero h.bound).mp hz)]
    · rw [ite_eq_right hz,ite_eq_right (fun hh=>hz ((countFlag_zero h.bound).mpr hh))]
  refine WP.mono (ResidentRej.epi_with he (fun d n hn=>sampler_work_read hp he.wr hn)) fun t ht=>?_
  exact ⟨ht.1,by rw [ht.2.1]; exact he.frame,ht.2.2.2.1.trans he.rd,
    ht.2.2.2.2.trans he.wr,by simpa only [ht.2.1,hb.mem,ha.mem] using h.words,
    ht.2.2.1.trans eflag⟩

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end
end

end

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sample

def sampledRows (σ : State) (η : Nat) (i : Nat) : List Zq :=
 rbFold η (rbFold η [] (chunkBytes (samplerA σ i)))
  (chunkBytes (Resident.permuted (samplerA σ i) 2))

/-- The count of the passes takes the seeds' register. -/
theorem countInit_ok {σ s : State} (h : Ready σ s) :
    WP isa (.block [.movz .x .x20 2 0]) s (SamplerRun 2#64 σ · (samplerA σ) (fun _=>[])) := by
  refine VG.Proof.MlKem.AArch64.wp_movz fun t ht et=>VG.Proof.MlKem.AArch64.wp_nil ?_
  have hs := h.running
  have hm := ht.mem
  exact ⟨⟨by rw [ht.rd]; exact hs.env.rd,by rw [ht.wr]; exact hs.env.wr,
    by rw [ht.sp]; exact hs.env.sp,by rw [ht.get .x19]; exact hs.env.x19,et,
    by rw [ht.get .x21]; exact hs.env.x21,
    by rw [ht.get .x30]; exact hs.env.x30,by rw [hm]; exact hs.env.savedG,
    by rw [hm]; exact hs.env.savedV,by rw [hm]; exact hs.env.frame⟩,by rw [hm]; exact hs.pair0,
    by rw [hm]; exact hs.pair1,by rw [hm]; exact hs.table,by rw [hm]; exact hs.fields⟩

theorem sampler_machine_ok (sha3 : Bool) {η : Nat} (hη : η=2∨η=4) {σ : State}
    (hp : SamplerPre σ) :
    WP isa (Impl.MlDsa.AArch64.Optimized.BoundedFour.sampler sha3 true η) σ
      (fun t=>Result σ t (sampledRows σ η)) := by
  unfold Impl.MlDsa.AArch64.Optimized.BoundedFour.sampler
  refine WP.seq (WP.mono (setupCall_ok hp) fun a ha=>?_)
  refine WP.seq (WP.mono (countInit_ok ha) fun c hc=>?_)
  refine WP.seq (WP.mono (passes_ok sha3 hη hp hc) fun d ⟨_,A,hd,hdf⟩=>?_)
  simp only [ite_true]
  refine WP.seq (WP.mono (maskStage_ok hp hd hdf) fun e he=>?_)
  exact finish_ok hp he

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

/-! ## From `BoundedFourShake.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64
open VG.Proof.MlDsa.Sample

theorem permuted_add (A : Spec.Sha3.State) (i j : Nat) :
    Resident.permuted (Resident.permuted A i) j=Resident.permuted A (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Resident.permuted,ih]; rfl

theorem chunks_squeeze (A : Spec.Sha3.State) :
    chunkBytes A++chunkBytes (Resident.permuted A 2)=
      Spec.Sha3.squeezeBlocks 136 (Spec.Sha3.keccakF A) 4 := by
  apply List.ext_getElem
  · rw [List.length_append,chunkBytes_length,chunkBytes_length,
      VG.Proof.Sha3.length_squeezeBlocks (by decide)]
  · intro j hj hj'
    have hj544 : j<544:=by simpa only [List.length_append,chunkBytes_length] using hj
    rw [VG.Proof.Sha3.getElem_squeezeBlocks (by decide) (by decide),
      VG.Proof.Sha3.iterF_keccakF,←Resident.permuted_eq_iterF]
    by_cases h : j<272
    · rw [List.getElem_append_left (by simpa only [chunkBytes_length] using h)]
      simpa only [getElem!_pos (chunkBytes A) j (by rw [chunkBytes_length]; exact h)] using chunkBytes_get A h
    · rw [List.getElem_append_right (by simpa only [chunkBytes_length] using (by omega_using [h] : 272≤j))]
      simp only [chunkBytes_length]
      rw [←getElem!_pos (chunkBytes (Resident.permuted A 2)) (j-272) (by rw [chunkBytes_length]; omega_using [hj544]),
        chunkBytes_get _ (by omega_using [hj544]),permuted_add]
      have hd : 2+((j-272)/136+1)=j/136+1:=by omega_using [h]
      have hm : (j-272)%136=j%136:=by omega_using [h]
      rw [hd,hm]

theorem chunks_H (m : Mem) (p : Addr) :
    chunkBytes (ResidentMask.seedState m p)++
      chunkBytes (Resident.permuted (ResidentMask.seedState m p) 2)=
      Spec.MlDsa.H (Spec.Sha3.bytesAt m p 66) 544 := by
  rw [chunks_squeeze,ResidentMask.seedState_eq]
  change _=Spec.Sha3.squeeze 136
    (VG.Proof.MlKem.padded 136 Spec.Sha3.shakeSuffix (Spec.Sha3.bytesAt m p 66)) 544
  rw [ResidentSeed66.padded_A0 (VG.Proof.Sha3.bytesAt_length _ _ _),Spec.Sha3.squeeze]
  change _=(Spec.Sha3.squeezeBlocks 136
    (Spec.Sha3.keccakF (ResidentSeed66.A0 (Spec.Sha3.bytesAt m p 66))) 4).take 544
  rw [List.take_of_length_le (by rw [VG.Proof.Sha3.length_squeezeBlocks (by decide)])]

theorem sampledRows_H (σ : State) (η i : Nat) :
    sampledRows σ η i=rbFold η []
      (Spec.MlDsa.H (Spec.Sha3.bytesAt σ.mem (samplerSeedAt σ i) 66) 544) := by
  unfold sampledRows samplerA
  rw [←rbFold_append,chunks_H]

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sample

private theorem mapM_map {α β γ : Type} (f : α→Option β) (g : β→γ) (l : List α) :
    (l.mapM f).map (List.map g)=l.mapM (fun x=>(f x).map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons,List.mapM_cons]
    cases f x <;> simp only [Option.bind_eq_bind,Option.bind_none,Option.bind_some,
      Option.map_none,Option.map_some]
    case some a =>
      rw [←ih]
      cases l.mapM f <;> rfl

private theorem mapM_some {α β : Type} {f : α→Option β} {g : α→β} :
    ∀ {l : List α}, (∀x∈l,f x=some (g x))→l.mapM f=some (l.map g)
  | [],_ => rfl
  | x::l,h => by
    rw [List.mapM_cons,h x (by simp),mapM_some (fun y hy=>h y (by simp [hy]))]
    rfl

private theorem mapM_none {α β : Type} {f : α→Option β} :
    ∀ {l : List α}, (∃x∈l,f x=none)→l.mapM f=none
  | [],⟨_,h,_⟩ => False.elim (List.not_mem_nil h)
  | x::l,⟨y,hy,hn⟩ => by
    rw [List.mapM_cons]
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [hn]; rfl
    · cases f x with
      | none => rfl
      | some _ =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [mapM_none ⟨y,hy,hn⟩]; rfl

theorem Result.reduced {σ t : State} {L : Nat→List Zq} (h : Result σ t L)
    {i : Nat} (hi : i<4) : Reduced t.mem (outputAt (samplerOut σ) i) := by
  intro j hj
  rw [h.words i hi j hj,resultWord]
  split
  · rw [zw_toNat]; exact (L i |>.getD j 0).isLt
  · decide

theorem Result.full {σ t : State} {L : Nat→List Zq} (h : Result σ t L)
    {i : Nat} (hi : i<4) (hlen : (L i).length=256) :
    polyAt t.mem (outputAt (samplerOut σ) i)=toPoly (L i) :=
  (stored_polyIs (fun j hj=>by rw [h.words i hi j (by omega_using [hlen, hj]),resultWord,ite_eq_left hlen]) hlen).2

/-- Success is exactly the four standard samplers at the measured 544-byte bound;
failure implies failure at the standard's minimum allowed bound. -/
theorem Result.outcome {σ t : State} {η : Nat} (h : Result σ t (sampledRows σ η)) :
    Outcome (fun b=>(rejBoundedFour η b.rejBounded σ.mem (samplerSeed σ)).map (List.map toRq))
      ((t.gpr .x0).setWidth 32)
      ((List.range 4).map fun i=>polyAt t.mem (outputAt (samplerOut σ) i)) := by
  classical
  by_cases hf : ∀i<4,(sampledRows σ η i).length=256
  · refine Or.inl ⟨?_,{minBounds with rejBounded:=544},?_⟩
    · rw [h.status,ite_eq_left hf]; rfl
    · unfold rejBoundedFour
      dsimp only
      rw [mapM_map]
      apply mapM_some
      intro i hi
      have hi4:=List.mem_range.mp hi
      rw [h.full hi4 (hf i hi4)]
      have hlen:=hf i hi4
      rw [sampledRows_H σ η i] at hlen
      have hh:=rejBounded_some η (ρ := Spec.Sha3.bytesAt σ.mem (samplerSeedAt σ i) 66) (B := 544) hlen
      rw [←sampledRows_H σ η i] at hh
      exact hh
  · refine Or.inr ⟨?_,?_⟩
    · rw [h.status,ite_eq_right hf]; rfl
    · unfold rejBoundedFour
      dsimp only
      rw [mapM_map]
      apply mapM_none
      obtain ⟨i,hi,hlen⟩ : ∃i,i<4 ∧ (sampledRows σ η i).length≠256 := by
        by_contra hn
        apply hf
        intro i hi
        by_contra hh
        exact hn ⟨i,hi,hh⟩
      refine ⟨i,List.mem_range.mpr hi,?_⟩
      rw [rejBounded_none η (B := 544) (by decide)
        (by
          change (rbFold η [] (H (Spec.Sha3.bytesAt σ.mem (samplerSeedAt σ i) 66) 544)).length≠256
          rw [←sampledRows_H σ η i]
          exact hlen)]
      rfl

end VG.Proof.MlDsa.AArch64.Optimized.BoundedFour
