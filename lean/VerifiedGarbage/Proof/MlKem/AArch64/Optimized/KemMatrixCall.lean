module

public import VerifiedGarbage.Proof.MlKem.AArch64.KemB
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Begin
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.FastFinish
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Finish
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.LastStart
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Resume
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Result
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.Compress
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.Pair
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Boundary


/-! # Complete singleton matrix sampling and restoration of its caller -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Proof.MlKem VG.Spec.MlKem VG.Impl.MlKem.AArch64

def lastCode (sha3 : Impl.Sha3.AArch64.PairKernel) (sb ss a k off : Nat) : Prog isa :=
 .seq (.block (Impl.MlKem.AArch64.Paired.init sb ss a a k))
  (.seq (Impl.MlKem.AArch64.Paired.squeeze sha3)
   (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts)
    (.seq (Impl.MlKem.AArch64.Paired.reject 400 off .x22)
     (.seq (.ite (.zero .x .x22) (fullSampleCode sha3 sb ss off a k) (.block []))
      (.block (Impl.MlKem.AArch64.Paired.saved.zipIdx.reverse.map fun (r,i)=>.ldr .x r .x19 (1800+8*i)))))))

theorem lastSample_eq (L : KemLay) (kg : Bool) :
    Impl.MlKem.AArch64.Paired.lastSample sha3 L kg =
      lastCode sha3 (if kg then KG.SB else KEM.SB) (if kg then KG.SS else KEM.SS)
        (L.k*L.k-1) L.k ((if kg then KG.AH else KEM.AH)+544*(L.k*L.k-1)) := by
  simp only [Impl.MlKem.AArch64.Paired.lastSample,fullSample_eq,lastCode,seqs]

structure LastPostW (B : List Byte) (p out : Addr) (s t : State) : Prop where
 keep : Keep pairRegs s t
 frame : Frame (fullWrites p out s.sp) s.mem t.mem
 coeffs : CoeffsUpToW true t.mem out (sampleAfter [] (xofByte B) 280).length (Sample.cvW (sampleAfter [] (xofByte B) 280)) (fun _=>0)
 reduced : ReducedW (cw true) t.mem out
 result : ((sampleAfter [] (xofByte B) 280).length=256 ∧ sampleNTT 280 B=some (polyAtW (cw true) t.mem out)) ∨
   ((sampleAfter [] (xofByte B) 280).length≠256 ∧ sampleNTT 280 B=none)
 status : t.gpr .x24=s.gpr .x24 &&& BitVec.ofNat 64 (if (sampleAfter [] (xofByte B) 280).length=256 then 1 else 0)

structure LastReadyW (B : List Byte) (p out : Addr) (s t : State) : Prop where
 keep : Keep pairWorkingRegs s t
 frame : Frame (fullWrites p out s.sp) s.mem t.mem
 saved : Noise.Saved p s t.mem
 ptr : t.gpr .x19=p
 coeffs : CoeffsUpToW true t.mem out (sampleAfter [] (xofByte B) 280).length (Sample.cvW (sampleAfter [] (xofByte B) 280)) (fun _=>0)
 reduced : ReducedW (cw true) t.mem out
 status : t.gpr .x24=s.gpr .x24 &&& BitVec.ofNat 64 (if (sampleAfter [] (xofByte B) 280).length=256 then 1 else 0)

/-- The singleton after its first rejection: the full stream where it lacked
candidates, and the caller's registers. -/
def lastTail (sha3 : Impl.Sha3.AArch64.PairKernel) (sb ss a k off : Nat) : Prog isa :=
 .seq (.ite (.zero .x .x22) (fullSampleCode sha3 sb ss off a k) (.block []))
  (.block (Impl.MlKem.AArch64.Paired.saved.zipIdx.reverse.map fun (r,i)=>.ldr .x r .x19 (1800+8*i)))

theorem lastTail_ok {s u : State} {p seed out table : Addr} {sb ss a k off : Nat}
    (hss : ss<4096) (hsb : sb+32≤32768) (h8 : sb%8=0) (hoff : off<65536)
    (hk : 0<k) (hk256 : k≤256)
    (hp : s.gpr .x27+BitVec.ofNat 64 ss=p) (hseed : s.gpr .x27+BitVec.ofNat 64 sb=seed)
    (hout : s.gpr .x27+BitVec.ofNat 64 off=out)
    (hin : ∀j<4,InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩)
    (hseedOut : (Region.mk seed 32).Disjoint (slotRegion out))
    (ctx : SingleContext p out table s) (ht : s.syms "VG_MLKEM_REJ_SHUFFLE"=table)
    (hstatus : s.gpr .x24=0 ∨ s.gpr .x24=1)
    (hu : LastStartPostW (xofByte (seedBytes s.mem seed a k)) p out table s u) (sy : u.syms=s.syms)
    (hseedK : (Region.mk seed 32).Disjoint ⟨s.sp - 48, 48⟩) :
    WP isa (lastTail sha3 sb ss a k off) u (LastPostW (seedBytes s.mem seed a k) p out s) := by
  have seedEq : seedBytes u.mem seed a k=seedBytes s.mem seed a k := by
    unfold seedBytes
    rw [bytesAt_frame hu.frame (by
      intro r hr; simp only [fullWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl; exact hsep; exact hseedOut; exact hseedK) (by decide : 32≤2^64)]
  have branch : WP isa (.ite (.zero .x .x22) (fullSampleCode sha3 sb ss off a k) (.block [])) u
      (LastReadyW (seedBytes s.mem seed a k) p out s) := by
    refine WP.ite (u.gpr .x22 == 0) (eval_zero _ _) (fun _ => ?_) (fun hz => ?_)
    · refine WP.mono (fullSampleCode_ok (sha3 := sha3) hss hsb h8 hoff hk hk256 hu.ptr
        (by rw [hu.keep.get .x27]; exact hp) (by rw [hu.keep.get .x27]; exact hseed)
        (by rw [hu.keep.get .x27]; exact hout)
        (by rw [hu.keep.rd,hu.keep.wr]; exact hin) hu.context.scratch hu.context.output
        hsep ctx.apart hu.saved (by rw [sy,ht]; exact hu.context.artifact)
        (by rw [sy,ht]; exact hu.context.readable) (by rw [sy,ht]; exact ctx.tableScratch)
        (by rw [sy,ht]; exact ctx.tableOut) hu.context.sp48 hu.context.stkP
        (by rw [sy,ht]; exact hu.context.stkT)) fun t h => ?_
      have hf := h.frame
      rw [hu.keep.sp] at hf
      refine ⟨(hu.keep.trans h.keep).mono (by decide),hu.frame.trans hf,h.saved,h.ptr,?_,h.reduced,?_⟩
      · rw [←seedEq]; exact h.coeffs
      · rw [h.status,hu.keep.get .x24,seedEq]
    · have full : (sampleAfter [] (xofByte (seedBytes s.mem seed a k)) 168).length=256 := by
        by_contra hh
        have he : u.gpr .x22=0 := BitVec.eq_of_toNat_eq (by rw [hu.flag,ite_eq_right hh]; rfl)
        rw [he] at hz; contradiction
      have eqFull := sampleAfter_full full 280 (by decide : 168≤280)
      have cc := full_coeffs hu.coeffs full
      apply wp_nil
      refine ⟨hu.keep.mono (by decide),hu.frame,hu.saved,hu.ptr,?_,Sample.reduced_of_coeffs cc,?_⟩
      · rw [eqFull]; exact cc
      · rw [eqFull,ite_eq_left full,hu.keep.get .x24]
        rcases hstatus with h | h <;> rw [h] <;> rfl
  refine WP.seq (WP.mono branch fun t h => ?_)
  refine WP.mono (restore_ok h.keep h.ptr h.saved (by rw [h.keep.wr]; exact ctx.scratch)) fun v ⟨kv,mv,v24⟩ => ?_
  have coeffs : CoeffsUpToW true v.mem out (sampleAfter [] (xofByte (seedBytes s.mem seed a k)) 280).length
      (Sample.cvW (sampleAfter [] (xofByte (seedBytes s.mem seed a k)) 280)) (fun _=>0) := by rw [mv]; exact h.coeffs
  exact ⟨kv,by rw [mv]; exact h.frame,coeffs,by rw [mv]; exact h.reduced,coeffs_sample_result coeffs,v24.trans h.status⟩

theorem lastCode_ok {s : State} {p seed out table : Addr} {sb ss a k off : Nat}
    (hss : ss<4096) (hsb : sb+32≤32768) (h8 : sb%8=0) (hoff : off<65536)
    (hk : 0<k) (hk256 : k≤256)
    (hp : s.gpr .x27+BitVec.ofNat 64 ss=p) (hseed : s.gpr .x27+BitVec.ofNat 64 sb=seed)
    (hout : s.gpr .x27+BitVec.ofNat 64 off=out)
    (hin : ∀j<4,InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩)
    (hseedOut : (Region.mk seed 32).Disjoint (slotRegion out))
    (ctx : SingleContext p out table s) (ht : s.syms "VG_MLKEM_REJ_SHUFFLE"=table)
    (hstatus : s.gpr .x24=0 ∨ s.gpr .x24=1)
    (hseedK : (Region.mk seed 32).Disjoint ⟨s.sp - 48, 48⟩) :
    WP isa (lastCode sha3 sb ss a k off) s (LastPostW (seedBytes s.mem seed a k) p out s) := by
  have combined := WP.mono_syms (lastStart_ok (sha3 := sha3) (a := a) (k := k) (by omega_using [hss]) hsb h8 hoff hk hk256 hp hseed hout hin hsep ctx ht)
    (R := fun u => WP isa (lastTail sha3 sb ss a k off) u (LastPostW (seedBytes s.mem seed a k) p out s))
    (fun u hu sy => lastTail_ok (sha3 := sha3) hss hsb h8 hoff hk hk256 hp hseed hout hin hsep hseedOut ctx ht hstatus hu sy hseedK)
  exact WP.seq (WP.mono (WP.seq_iff.mp combined) fun u hu =>
    WP.seq (WP.mono (WP.seq_iff.mp hu) fun v hv =>
      WP.seq (WP.mono (WP.seq_iff.mp hv) fun w hw => WP.seq hw)))

end VG.Proof.MlKem.AArch64.Paired

end

/-! ### `MlKem.AArch64.Paired.Pair`, which this module and modules that import it used -/

section

/-! # The complete paired matrix sampler -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64

theorem pair_iff (L : KemLay) (kg : Bool) (a : Nat) (s : State) (Q : State→Prop) :
    WP isa (Impl.MlKem.AArch64.Paired.pair sha3 L kg a) s Q ↔
    WP isa (.seq (beginCode sha3 (if kg then KG.SB else KEM.SB) (if kg then KG.SS else KEM.SS)
      a (a+1) L.k ((if kg then KG.AH else KEM.AH)+544*a)
      ((if kg then KG.AH else KEM.AH)+544*(a+1))) (finishCode sha3)) s Q := by
  simp only [Impl.MlKem.AArch64.Paired.pair,beginCode,finishCode,seqs]
  simp only [WP.seq_iff (M := isa)]

theorem pairCode_ok {s : State} {p seed outA outB table : Addr} {sb ss a b k oa ob : Nat}
    (hss : ss<65536) (hsb : sb+32≤32768) (h8 : sb%8=0)
    (hoa : oa<65536) (hob : ob<65536)
    (hp : s.gpr .x27+BitVec.ofNat 64 ss=p) (hseed : s.gpr .x27+BitVec.ofNat 64 sb=seed)
    (houtA : s.gpr .x27+BitVec.ofNat 64 oa=outA) (houtB : s.gpr .x27+BitVec.ofNat 64 ob=outB)
    (hin : ∀j<4,InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩)
    (ctx : Context p outA outB table s) (ht : s.syms "VG_MLKEM_REJ_SHUFFLE"=table)
    (hb : s.gpr .x24=0 ∨ s.gpr .x24=1) :
    WP isa (.seq (beginCode sha3 sb ss a b k oa ob) (finishCode sha3)) s
      (PairPostW (seedState s.mem seed a k) (seedState s.mem seed b k) p outA outB s) := by
  refine WP.seq (WP.mono_syms (begin_ok (sha3 := sha3) hss hsb h8 hoa hob hp hseed houtA houtB hin hsep ctx ht)
    fun t h sy=>?_)
  exact finish_ok (sha3 := sha3) (h.keep.mono (by decide)) h.frame h.saved h.progress (by rw [sy]; exact ht)
    h.flag (h.keep.get .x24 (by decide)) hb

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! ### `MlKem.AArch64.Paired.SpecPost`, which this module and modules that import it used -/

section

/-! # Paired sampler outcomes stated using the existing public specification -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
open VG VG.AArch64 VG.Spec.MlKem VG.Proof.MlKem

structure PairOutcomeW (A B : List Byte) (p a b : Addr) (s t : State) : Prop where
  keep : Keep pairRegs s t
  frame : Frame (stepWrites p a b s.sp) s.mem t.mem
  reducedLeft : ReducedW (cw true) t.mem a
  reducedRight : ReducedW (cw true) t.mem b
  left : sampleNTT 280 A=none ∨ sampleNTT 280 A=some (polyAtW (cw true) t.mem a)
  right : sampleNTT 280 B=none ∨ sampleNTT 280 B=some (polyAtW (cw true) t.mem b)
  status : t.gpr .x24=s.gpr .x24 &&& BitVec.ofNat 64
    (if (sampleNTT 280 A).isSome ∧ (sampleNTT 280 B).isSome then 1 else 0)

theorem PairPostW.outcome {s t : State} {p seed a b : Addr} {i j k : Nat}
    (hk : 0<k) (hk256 : k≤256)
    (h : PairPostW (seedState s.mem seed i k) (seedState s.mem seed j k) p a b s t) :
    PairOutcomeW (seedBytes s.mem seed i k) (seedBytes s.mem seed j k) p a b s t := by
  have ra := accepted_result hk hk256 h.left
  have rb := accepted_result hk hk256 h.right
  refine ⟨h.keep,h.frame,h.reducedLeft,h.reducedRight,?_,?_,?_⟩
  · rcases ra with ⟨_,ha⟩|⟨_,ha⟩
    · exact Or.inr ha
    · exact Or.inl ha
  · rcases rb with ⟨_,hb⟩|⟨_,hb⟩
    · exact Or.inr hb
    · exact Or.inl hb
  · rw [h.status]
    rcases ra with ⟨la,ha⟩|⟨la,ha⟩ <;> rcases rb with ⟨lb,hb⟩|⟨lb,hb⟩ <;>
      simp [ha,hb,la,lb]

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! ### `MlKem.AArch64.Paired.LastSpecPost`, which this module and modules that import it used -/

section

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
open VG VG.AArch64 VG.Spec.MlKem

structure LastOutcomeW (B : List Byte) (p out : Addr) (s t : State) : Prop where
 keep : Keep pairRegs s t
 frame : Frame (fullWrites p out s.sp) s.mem t.mem
 reduced : ReducedW (cw true) t.mem out
 result : sampleNTT 280 B=none ∨ sampleNTT 280 B=some (polyAtW (cw true) t.mem out)
 status : t.gpr .x24=s.gpr .x24 &&& BitVec.ofNat 64 (if (sampleNTT 280 B).isSome then 1 else 0)

theorem LastPostW.outcome {B : List Byte} {p out : Addr} {s t : State} (h : LastPostW B p out s t) :
    LastOutcomeW B p out s t := by
  refine ⟨h.keep,h.frame,h.reduced,?_,?_⟩
  · rcases h.result with ⟨_,hr⟩ | ⟨_,hr⟩; exact Or.inr hr; exact Or.inl hr
  · rw [h.status]
    rcases h.result with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> simp [hl,hr]

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! ### `MlKem.AArch64.Optimized.KemMatrixFrame`, which only this module used -/

section

/-! # Paired matrix writes preserve the encryption caller and prior entries -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Spec.MlKem
variable {P : KemLay} {L : Layout}

def pairWrites (L : Layout) (s₀ : State) (e : Nat) : List Region :=
  Paired.stepWrites (sA L s₀ SS) (aP L s₀ e) (aP L s₀ (e+1)) s₀.sp

def lastWrites (L : Layout) (s₀ : State) (e : Nat) : List Region :=
  Paired.fullWrites (sA L s₀ SS) (aP L s₀ e) s₀.sp

/-- The permutation's frame is in the stack the function may use. -/
theorem stk_sub (s₀ : State) : Region.Sub ⟨s₀.sp - 48, 48⟩ (below s₀.sp 64) :=
  below_sub (sp := s₀.sp) (a := 48) (b := 64) (by decide) (by decide)

theorem safe_stk {s₀ : State} (hp : Pre P L s₀) : Safe P L s₀ ⟨s₀.sp - 48, 48⟩ :=
  ⟨(safe_below hp).1.sub_right (stk_sub s₀), fun b hb => ((safe_below hp).2 b hb).sub_right (stk_sub s₀)⟩

theorem pair_far {s₀ : State} (hp : Pre P L s₀) {e : Nat} (he : e+1<P.k*P.k)
    {o l : Nat} (hf : o+l≤SV P+48)
    (hs : (o+l≤SS ∨ SS+2048≤o) ∧ (o+l≤AH+544*e ∨ AH+544*(e+2)≤o)) :
    ∀r∈pairWrites L s₀ e,(R (kA s₀) L.sc o l).Disjoint r := by
  have hw := hp.wf
  intro r hr
  simp only [pairWrites,Paired.stepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact sdisj hp hf (by lom) hs.1
  · exact sdisj hp hf (by lom) (by rcases hs.2 with h|h <;> omega_using [hs])
  · exact sdisj hp hf (by lom) (by rcases hs.2 with h|h <;> omega_using [hs])
  · exact (below_R hp hp.scb (hp.fs hf)).sub_right (stk_sub s₀)

theorem pair_kb {s₀ s t : State} (hp : Pre P L s₀) {e : Nat} (he : e+1<P.k*P.k)
    (h : KB P L s₀ s) (hk : Keep Paired.pairRegs s t) (hf : Frame (pairWrites L s₀ e) s.mem t.mem) :
    KB P L s₀ t := by
  have hw := hp.wf
  refine h.frame hk hf (by decide) ?_
  intro r hr
  simp only [pairWrites,Paired.stepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact safe_scr hp (by lom)
  · exact safe_scr hp (by lom)
  · exact safe_scr hp (by lom)
  · exact safe_stk hp

theorem pair_sub {s₀ : State} {e : Nat} (he : e+1<P.k*P.k) :
    ∀r∈pairWrites L s₀ e,∃r'∈bW P L s₀,Region.Sub r r' := by
  intro r hr
  simp only [pairWrites,Paired.stepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨_,by simp,fun _ h => h⟩
  · exact ⟨R (kA s₀) L.sc AH (544*(P.k*P.k)),by simp,R.sub2 (by omega_using []) (by omega_using [he])⟩
  · exact ⟨R (kA s₀) L.sc AH (544*(P.k*P.k)),by simp,R.sub2 (by omega_using []) (by omega_using [he])⟩
  · exact ⟨below s₀.sp 64,by simp,stk_sub s₀⟩

theorem last_far {s₀ : State} (hp : Pre P L s₀) {e : Nat} (he : e<P.k*P.k)
    {o l : Nat} (hf : o+l≤SV P+48)
    (hs : (o+l≤SS ∨ SS+2048≤o) ∧ (o+l≤AH+544*e ∨ AH+544*(e+1)≤o)) :
    ∀r∈lastWrites L s₀ e,(R (kA s₀) L.sc o l).Disjoint r := by
  have hw := hp.wf
  intro r hr
  simp only [lastWrites,Paired.fullWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact sdisj hp hf (by lom) hs.1
  · exact sdisj hp hf (by lom) (by rcases hs.2 with h|h <;> omega_using [hs])
  · exact (below_R hp hp.scb (hp.fs hf)).sub_right (stk_sub s₀)

theorem last_kb {s₀ s t : State} (hp : Pre P L s₀) {e : Nat} (he : e<P.k*P.k)
    (h : KB P L s₀ s) (hk : Keep Paired.pairRegs s t) (hf : Frame (lastWrites L s₀ e) s.mem t.mem) :
    KB P L s₀ t := by
  have hw := hp.wf
  refine h.frame hk hf (by decide) ?_
  intro r hr
  simp only [lastWrites,Paired.fullWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact safe_scr hp (by lom)
  · exact safe_scr hp (by lom)
  · exact safe_stk hp

theorem last_sub {s₀ : State} {e : Nat} (he : e<P.k*P.k) :
    ∀r∈lastWrites L s₀ e,∃r'∈bW P L s₀,Region.Sub r r' := by
  intro r hr
  simp only [lastWrites,Paired.fullWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact ⟨_,by simp,fun _ h => h⟩
  · exact ⟨R (kA s₀) L.sc AH (544*(P.k*P.k)),by simp,R.sub2 (by omega_using []) (by omega_using [he])⟩
  · exact ⟨below s₀.sp 64,by simp,stk_sub s₀⟩

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! ### `MlKem.AArch64.Optimized.KemMatrixPost`, which only this module used -/

section

/-! # Advance the encryption matrix invariant by pairs and the odd final entry -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
variable {P : KemLay} {L : Layout}

theorem BInvW.paired {s₀ s t : State} (hp : Pre P L s₀) {mA : Mem} {ρ : List Byte} {e : Nat}
    (he : e+1<P.k*P.k) (h : BInvW P L s₀ mA ρ e s)
    (ht : Paired.PairOutcomeW (matSeed ρ (e/P.k) (e%P.k)) (matSeed ρ ((e+1)/P.k) ((e+1)%P.k))
      (sA L s₀ SS) (aP L s₀ e) (aP L s₀ (e+1)) s t) :
    BInvW P L s₀ mA ρ (e+2) t := by
  have hw := hp.wf
  have fr : Frame (pairWrites L s₀ e) s.mem t.mem := by
    have := ht.frame; rw [h.kb.sp] at this; exact this
  have old {i : Nat} (hi : i<e) := pair_far hp he (o:=AH+544*i) (l:=544)
    (by lom) (by constructor <;> lom)
  refine ⟨pair_kb hp he h.kb ht.keep fr,h.fr.trans (fr.sub (pair_sub he)),?_,?_,?_,?_⟩
  · rw [bytesAt_frame fr (pair_far hp he (o := SB) (l := 32) (by lom) (by constructor <;> lom)) (by decide)]
    exact h.rho
  · have hall : okR P ρ (e+2) ↔ (okR P ρ e ∧ (sampleNTT 280 (matSeed ρ (e/P.k) (e%P.k))).isSome) ∧
        (sampleNTT 280 (matSeed ρ ((e+1)/P.k) ((e+1)%P.k))).isSome := by
      rw [show e+2=(e+1)+1 by omega_using [],okR_succ,okR_succ]
    rw [ht.status,h.acc]
    by_cases ha : okR P ρ e <;>
      by_cases hb : (sampleNTT 280 (matSeed ρ (e/P.k) (e%P.k))).isSome <;>
      by_cases hc : (sampleNTT 280 (matSeed ρ ((e+1)/P.k) ((e+1)%P.k))).isSome <;>
      simp [hall,ha,hb,hc]
  · intro i hi
    rcases (by omega_using [hi] : i<e ∨ i=e ∨ i=e+1) with hi|rfl|rfl
    · exact reducedW_frame fr (old hi) (h.red i hi)
    · exact ht.reducedLeft
    · exact ht.reducedRight
  · intro i hi
    rcases (by omega_using [hi] : i<e ∨ i=e ∨ i=e+1) with hi|rfl|rfl
    · rw [polyAtW_frame fr (old hi)]; exact h.res i hi
    · exact ht.left
    · exact ht.right

theorem BInvW.singleton {s₀ s t : State} (hp : Pre P L s₀) {mA : Mem} {ρ : List Byte} {e : Nat}
    (he : e<P.k*P.k) (h : BInvW P L s₀ mA ρ e s)
    (ht : Paired.LastOutcomeW (matSeed ρ (e/P.k) (e%P.k)) (sA L s₀ SS) (aP L s₀ e) s t) :
    BInvW P L s₀ mA ρ (e+1) t := by
  have hw := hp.wf
  have fr : Frame (lastWrites L s₀ e) s.mem t.mem := by
    have := ht.frame; rw [h.kb.sp] at this; exact this
  have old {i : Nat} (hi : i<e) := last_far hp he (o:=AH+544*i) (l:=544)
    (by lom) (by constructor <;> lom)
  refine ⟨last_kb hp he h.kb ht.keep fr,h.fr.trans (fr.sub (last_sub he)),?_,?_,?_,?_⟩
  · rw [bytesAt_frame fr (last_far hp he (o := SB) (l := 32) (by lom) (by constructor <;> lom)) (by decide)]
    exact h.rho
  · rw [ht.status,h.acc]
    by_cases ha : okR P ρ e <;>
      by_cases hb : (sampleNTT 280 (matSeed ρ (e/P.k) (e%P.k))).isSome <;>
      simp [okR_succ,ha,hb]
  · intro i hi
    rcases (by omega_using [hi] : i<e ∨ i=e) with hi|rfl
    · exact reducedW_frame fr (old hi) (h.red i hi)
    · exact ht.reduced
  · intro i hi
    rcases (by omega_using [hi] : i<e ∨ i=e) with hi|rfl
    · rw [polyAtW_frame fr (old hi)]; exact h.res i hi
    · exact ht.result

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! # Instantiate paired matrix calls at encryption scratch addresses -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Spec.MlKem
open VG.Proof.MlKem
variable {P : KemLay} {L : Layout}

structure MatrixTable (P : KemLay) (L : Layout) (s₀ s : State) : Prop where
 artifact : Rej8.TableArtifact s.mem (s.syms "VG_MLKEM_REJ_SHUFFLE")
 readable : Covers [⟨s.syms "VG_MLKEM_REJ_SHUFFLE",4096⟩] (s.rd++s.wr)
 apart : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ L.sc,P.scl⟩
 stk : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨s₀.sp - 48, 48⟩

theorem MatrixTable.frame {s₀ s t : State} {rs : List Region} (h : MatrixTable P L s₀ s)
    (hr : t.rd=s.rd) (hw : t.wr=s.wr) (hs : t.syms=s.syms) (hf : Frame rs s.mem t.mem)
    (sub : ∀r∈rs,Region.Sub r ⟨kA s₀ L.sc,P.scl⟩ ∨ Region.Sub r ⟨s₀.sp - 48, 48⟩) : MatrixTable P L s₀ t := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [hs]; exact h.artifact.frame hf (fun r hh => (sub r hh).elim (h.apart.sub_right ·) (h.stk.sub_right ·))
  · rw [hs,hr,hw]; exact h.readable
  · rw [hs]; exact h.apart
  · rw [hs]; exact h.stk

theorem scratch_sub {s₀ : State} (hp : Pre P L s₀) {o l : Nat} (hf : o+l≤SV P+48) :
    Region.Sub (R (kA s₀) L.sc o l) ⟨kA s₀ L.sc,P.scl⟩ := by
  have hh := hp.fs hf
  rw [hp.scl] at hh
  exact R.sub hh

theorem pair_scratch {s₀ : State} (hp : Pre P L s₀) {e : Nat} (he : e+1<P.k*P.k) :
    ∀r∈pairWrites L s₀ e,Region.Sub r ⟨kA s₀ L.sc,P.scl⟩ ∨ Region.Sub r ⟨s₀.sp - 48, 48⟩ := by
  have hw := hp.wf
  intro r hr; simp only [pairWrites,Paired.stepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl (scratch_sub hp (by lom))
  · exact .inl (scratch_sub hp (by lom))
  · exact .inl (scratch_sub hp (by lom))
  · exact .inr fun _ h => h

theorem last_scratch {s₀ : State} (hp : Pre P L s₀) {e : Nat} (he : e<P.k*P.k) :
    ∀r∈lastWrites L s₀ e,Region.Sub r ⟨kA s₀ L.sc,P.scl⟩ ∨ Region.Sub r ⟨s₀.sp - 48, 48⟩ := by
  have hw := hp.wf
  intro r hr; simp only [lastWrites,Paired.fullWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inl (scratch_sub hp (by lom))
  · exact .inl (scratch_sub hp (by lom))
  · exact .inr fun _ h => h

/-- A buffer of `scratch` is apart from the permutation's frame. -/
theorem scr_stk {s₀ s : State} (hp : Pre P L s₀) (h : KB P L s₀ s) {o l : Nat} (hf : o+l≤SV P+48) :
    (R (kA s₀) L.sc o l).Disjoint ⟨s.sp - 48, 48⟩ := by
  rw [h.sp]; exact (below_R hp hp.scb (hp.fs hf)).sub_right (stk_sub s₀)

theorem pair_context {s₀ s : State} (hp : Pre P L s₀) {e : Nat} (he : e+1<P.k*P.k)
    (h : KB P L s₀ s) (tb : MatrixTable P L s₀ s) :
    Paired.Context (sA L s₀ SS) (aP L s₀ e) (aP L s₀ (e+1)) (s.syms "VG_MLKEM_REJ_SHUFFLE") s := by
  have hw := hp.wf
  refine ⟨cov_s hp h (by lom),cov_s hp h (by lom),cov_s hp h (by lom),
    sdisj hp (by lom) (by lom) (by lom),sdisj hp (by lom) (by lom) (by lom),
    sdisj hp (by lom) (by lom) (by lom),tb.artifact,tb.readable,?_,?_,?_,
    by rw [h.sp]; have := hp.sp64; omega,scr_stk hp h (by lom),scr_stk hp h (by lom),scr_stk hp h (by lom),
    by rw [h.sp]; exact tb.stk⟩ <;>
    exact tb.apart.sub_right (scratch_sub hp (by lom))

theorem singleton_context {s₀ s : State} (hp : Pre P L s₀) {e : Nat} (he : e<P.k*P.k)
    (h : KB P L s₀ s) (tb : MatrixTable P L s₀ s) :
    Paired.SingleContext (sA L s₀ SS) (aP L s₀ e) (s.syms "VG_MLKEM_REJ_SHUFFLE") s := by
  have hw := hp.wf
  refine ⟨cov_s hp h (by lom),cov_s hp h (by lom),sdisj hp (by lom) (by lom) (by lom),
    tb.artifact,tb.readable,?_,?_,by rw [h.sp]; have := hp.sp64; omega,scr_stk hp h (by lom),scr_stk hp h (by lom),
    by rw [h.sp]; exact tb.stk⟩ <;> exact tb.apart.sub_right (scratch_sub hp (by lom))

theorem paired_step {s₀ s : State} (hp : Pre P L s₀) {mA : Mem} {ρ : List Byte} {e : Nat}
    (he : e+1<P.k*P.k) (h : BInvW P L s₀ mA ρ e s) (tb : MatrixTable P L s₀ s) :
    WP isa (Impl.MlKem.AArch64.Paired.pair sha3 P false e) s fun t =>
      BInvW P L s₀ mA ρ (e+2) t ∧ MatrixTable P L s₀ t ∧ t.gpr .x30 = s.gpr .x30 := by
  have hw := hp.wf
  rw [Paired.pair_iff]
  refine WP.mono_syms (Paired.pairCode_ok (sha3 := sha3) (by decide) (by decide) (by decide)
    (by change AH+544*e<65536; lom) (by change AH+544*(e+1)<65536; lom) (e28 h.kb SS) (e28 h.kb SB) (e28 h.kb (AH+544*e)) (e28 h.kb (AH+544*(e+1)))
    (fun j hj => ?_) (sdisj hp (by lom) (by lom) (by decide)) (pair_context hp he h.kb tb) rfl
    (by
      rw [h.acc]
      by_cases hh : okR P ρ e
      · rw [ite_eq_left hh]; exact Or.inr rfl
      · rw [ite_eq_right hh]; exact Or.inl rfl)) fun t ht sy => ?_
  · rw [ptr_add]
    exact in_R (cov_sr hp h.kb (o := SB) (l := 32) (by lom)) (k := 8*j) (by omega_using [hj]) (by omega_using [])
  · have post := ht.outcome (by lom) (by lom)
    have seed {i : Nat} : Paired.seedBytes s.mem (sA L s₀ SB) i P.k=matSeed ρ (i/P.k) (i%P.k) := by
      simp only [Paired.seedBytes,h.rho,matSeed]
    rw [seed,seed] at post
    have pf := post.frame
    rw [h.kb.sp] at pf
    exact ⟨h.paired hp he post,tb.frame post.keep.rd post.keep.wr sy pf (pair_scratch hp he),post.keep.get .x30⟩

theorem singleton_step {s₀ s : State} (hp : Pre P L s₀) {mA : Mem} {ρ : List Byte} {e : Nat}
    (he : e<P.k*P.k) (h : BInvW P L s₀ mA ρ e s) (tb : MatrixTable P L s₀ s) :
    WP isa (Paired.lastCode sha3 SB SS e P.k (AH+544*e)) s fun t =>
      BInvW P L s₀ mA ρ (e+1) t ∧ MatrixTable P L s₀ t := by
  have hw := hp.wf
  refine WP.mono_syms (Paired.lastCode_ok (sha3 := sha3) (by decide) (by decide) (by decide) (by lom) (by lom) (by lom)
    (e28 h.kb SS) (e28 h.kb SB) (e28 h.kb (AH+544*e)) (fun j hj => ?_)
    (sdisj hp (by lom) (by lom) (by decide)) (sdisj hp (by lom) (by lom) (by lom))
    (singleton_context hp he h.kb tb) rfl (by
      rw [h.acc]
      by_cases hh : okR P ρ e
      · rw [ite_eq_left hh]; exact Or.inr rfl
      · rw [ite_eq_right hh]; exact Or.inl rfl) (scr_stk hp h.kb (by lom))) fun t ht sy => ?_
  · rw [ptr_add]
    exact in_R (cov_sr hp h.kb (o := SB) (l := 32) (by lom)) (k := 8*j) (by omega_using [hj]) (by omega_using [])
  · have post := ht.outcome
    have seed : Paired.seedBytes s.mem (sA L s₀ SB) e P.k=matSeed ρ (e/P.k) (e%P.k) := by
      simp only [Paired.seedBytes,h.rho,matSeed]
    rw [seed] at post
    have pf := post.frame
    rw [h.kb.sp] at pf
    exact ⟨h.singleton hp he post,tb.frame post.keep.rd post.keep.wr sy pf (last_scratch hp he)⟩

end VG.Proof.MlKem.AArch64.Kem
