module

public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Start
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Env
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Reject
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
import VerifiedGarbage.Proof.MlKem.Compress
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.Pair
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Boundary
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.SeedSpec
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Segment
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Zero
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.FullInit
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Readonly
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Squeeze
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub

/-! ### `MlKem.AArch64.Paired.FullSample`, which this module and modules that import it used -/

section

/-! ### `MlKem.AArch64.Paired.FullReject`, which only this module used -/

section

/-! # Reject the first three paired SHAKE128 blocks -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Impl.MlKem.AArch64

def fullEntry (buf out : Nat) : List Instr := ptrTo .x3 .x27 out ++
  [.addImm .x .x2 .x19 buf,.movz .x .x4 256 0,.movz .x .x5 280 0]

theorem fullEntry_ok (s : State) {buf out : Nat} (hb : buf<4096) (ho : out<65536)
    {B : Nat → Byte} (hp : Rej8.EnvW 280 B (s.gpr .x19+BitVec.ofNat 64 buf)
      (s.gpr .x27+BitVec.ofNat 64 out) s) (hc : Rej8.Constants s) :
    WP isa (.block (fullEntry buf out)) s fun u =>
      Only [.x2,.x3,.x4,.x5] s u ∧
      Rej8.EntryW [] 280 B (s.gpr .x19+BitVec.ofNat 64 buf) (s.gpr .x27+BitVec.ofNat 64 out) u := by
  have hw : WP isa (.block (fullEntry buf out)) s fun u =>
      Only [.x2,.x3,.x4,.x5] s u ∧
      u.gpr .x2=s.gpr .x19+BitVec.ofNat 64 buf ∧
      u.gpr .x3=s.gpr .x27+BitVec.ofNat 64 out ∧
      (u.gpr .x4).toNat=256 ∧ (u.gpr .x5).toNat=280 := by
    refine wp_ptrTo (by decide) ho fun a ha ea => wp_addImm hb fun b hb eb =>
      wp_movz fun c hc ec => wp_movz fun u hu eu => wp_nil ?_
    refine ⟨(((ha.trans hb).trans hc).trans hu).mono (by decide),?_,?_,?_,?_⟩
    · rw [hu.get .x2,hc.get .x2,eb,ha.get .x19]
    · rw [hu.get .x3,hc.get .x3,hb.get .x3,ea]
    · rw [hu.get .x4,ec]; rfl
    · rw [eu]; rfl
  have hnov : (fullEntry buf out).all (fun i => !writesV i)=true := by
    unfold fullEntry ptrTo
    split <;> rfl
  refine WP.mono (WP.keepV hnov hw) fun u ⟨⟨hk,x2,x3,x4,x5⟩,hv⟩ => ⟨hk,?_⟩
  refine ⟨hp.transfer hk.mem hk.rd hk.wr (hk.get .x16),?_,by simp,
    fun _ h => False.elim (Nat.not_lt_zero _ h),x2,?_,x4,x5⟩
  · exact ⟨by rw [hv]; exact hc.index,by rw [hv]; exact hc.mask,
      by simpa only [hv] using hc.q,by simpa only [hv] using hc.weights⟩
  · simpa only [List.length_nil,cAddr,Nat.mul_zero,ptr_zero] using x3

def fullFinish : Prog isa := seqs [Impl.MlKem.AArch64.Rej8.rejLoop,
  .block [.logic .and .x .x24 .x24 .x0],Rej8.zeroSuffix,
  .block [.ldr .x .x22 .x19 1848,.ldr .x .x23 .x19 1856]]

def fullFinishRegs : List Reg := [.x0,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x22,.x23,.x24]

structure FullFinishPostW (B : Nat → Byte) (out : Addr) (flags s u : State) : Prop where
  keep : Keep fullFinishRegs s u
  frame : Frame [slotRegion out] s.mem u.mem
  coeffs : CoeffsUpToW true u.mem out (sampleAfter [] B 280).length (Sample.cvW (sampleAfter [] B 280))
    (fun _ => 0)
  reduced : ReducedW (cw true) u.mem out
  status : u.gpr .x24=s.gpr .x24 &&& BitVec.ofNat 64 (if (sampleAfter [] B 280).length=256 then 1 else 0)
  flag22 : u.gpr .x22=flags.gpr .x22
  flag23 : u.gpr .x23=flags.gpr .x23

theorem fullFinish_ok {s flags : State} {p out : Addr} {B : Nat → Byte}
    (he : Rej8.EntryW [] 280 B (p+400) out s)
    (hp : s.gpr .x19=p) (hf : Flags p flags s.mem)
    (hd : (flagR p).Disjoint (slotRegion out))
    (hr0 : InRegions (s.rd++s.wr) (p+1848) 8)
    (hr1 : InRegions (s.rd++s.wr) (p+1856) 8) :
    WP isa fullFinish s (FullFinishPostW B out flags s) := by
  refine WP.seq (WP.mono (Rej8.segment_ok he (by decide) (by decide)) fun a ha => ?_)
  refine WP.seq (wp_and fun b hb eb => wp_nil ?_)
  refine WP.seq (WP.mono (Rej8.zeroSuffix_prefix (aP := out) (L := sampleAfter [] B 280)
    (by intro i hi; rw [hb.wr,ha.keep.wr]; exact he.env.ina i hi)
    ha.acc.len (by rw [hb.mem]; exact ha.acc.coeffs)
    (by rw [hb.get .x3]; exact ha.acc.x3)
    (by rw [hb.get .x4]; exact ha.acc.x4)) fun c ⟨kc,fc,cc⟩ => ?_)
  have frame : Frame [slotRegion out] s.mem c.mem := by
    exact ha.acc.frame.trans (by rw [←hb.mem]; exact fc)
  have flagsC := hf.frame frame (by simpa using hd)
  have h19 : c.gpr .x19=p := by rw [kc.get .x19,hb.get .x19,ha.keep.get .x19,hp]
  refine wp_ldrx (by decide) (by rw [h19])
    (by rw [kc.rd,kc.wr,hb.rd,hb.wr,ha.keep.rd,ha.keep.wr]; exact hr0) fun d kd ed =>
    wp_ldrx (by decide) (by rw [kd.get .x19,h19])
    (by rw [kd.rd,kd.wr,kc.rd,kc.wr,hb.rd,hb.wr,ha.keep.rd,ha.keep.wr]; exact hr1) fun u ku eu => wp_nil ?_
  refine ⟨((((ha.keep.trans hb.keep).trans kc).trans kd.keep).trans ku.keep).mono (by decide),
    ?_,?_,?_,?_,?_,?_⟩
  · rw [ku.mem,kd.mem]; exact frame
  · rw [ku.mem,kd.mem]; exact cc
  · rw [ku.mem,kd.mem]; exact Sample.reduced_of_coeffs cc
  · rw [ku.get .x24,kd.get .x24,kc.get .x24,eb,ha.keep.get .x24]
    apply congrArg (fun w : BitVec 64 => s.gpr .x24 &&& w)
    apply BitVec.eq_of_toNat_eq
    rw [ha.status]
    split <;> rfl
  · rw [ku.get .x22,ed]; exact flagsC.1
  · rw [eu,kd.mem]; exact flagsC.2

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! ### `MlKem.AArch64.Paired.Single`, which only this module used -/

section

/-! # Five complete SHAKE128 blocks in the singleton fallback -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3 (iterF iterF_succ)

def fullR (a : Addr) : Region := ⟨a,840⟩
def singleWrites (p a sp : Addr) : List Region := [pairR p,fullR a,X2.callR (p+1536),⟨sp - 48, 48⟩]
structure SingleInv (initial : State) (p a : Addr) (A B : Spec.Sha3.State) (k : Nat) (s : State) : Prop where
  keep : Keep singleRegs initial s
  pair : PairAt s.mem p (iterF k A) (iterF k B)
  ptr : s.gpr .x19=p
  pa : s.gpr .x20=blockAt a k
  count : (s.gpr .x22).toNat=5-k
  frame : Frame (singleWrites p a initial.sp) initial.mem s.mem
  out : Blocks s.mem a k A

theorem single_block_sub (a : Addr) {j : Nat} (hj : j<5) :
    Region.Sub (rateR21 (blockAt a j)) (fullR a) := Offset.sub_base a (by omega_using [hj])

theorem single_ok {s : State} {p a : Addr} {A B : Spec.Sha3.State}
    (hp : s.gpr .x19=p) (ha : s.gpr .x20=a) (hcount : (s.gpr .x22).toNat=5)
    (pair : PairAt s.mem p A B)
    (hin : ∀i<21,InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 (16*i)) 8)
    (hout : ∀j<5,∀i<21,InRegions s.wr (outAddr (blockAt a j) i) 8)
    (hpa : (pairR p).Disjoint (fullR a))
    (hwa : (X2.callR (p+1536)).Disjoint (fullR a))
    (hpw : (pairR p).Disjoint (X2.callR (p+1536)))
    (hcov : Covers [pairR p,X2.callR (p+1536)] s.wr)
    (hsp : 48 ≤ s.sp.toNat) (hpk : (pairR p).Disjoint ⟨s.sp - 48, 48⟩)
    (hck : (X2.callR (p+1536)).Disjoint ⟨s.sp - 48, 48⟩) (hak : (fullR a).Disjoint ⟨s.sp - 48, 48⟩) :
    WP isa (.loop (singleBody sha3) (.nonzero .x .x22)) s (SingleInv s p a A B 5) := by
  apply count_loop (by decide : 0<5) (SingleInv s p a A B)
  · intro k hk t h
    refine WP.mono (singleStep_ok (sha3 := sha3) h.ptr h.pa h.pair
      (fun i hi => by rw [h.keep.rd,h.keep.wr]; exact hin i hi)
      (fun i hi => by rw [h.keep.wr]; exact hout k hk i hi)
      (hpa.sub_right (single_block_sub a hk)) hpw
      (by rw [h.keep.wr]; exact hcov) (by rw [h.keep.sp]; exact hsp) (by rw [h.keep.sp]; exact hpk)
      (by rw [h.keep.sp]; exact hck)) fun u ⟨ku,pu,au,fu,ua,uc⟩ => ?_
    rw [h.keep.sp] at fu
    have count : (u.gpr .x22).toNat=5-(k+1) := by
      rw [uc,toNat_sub_n (by rw [h.count]; change 1≤5-k; omega_using [hk]),h.count]
      change 5-k-1=5-(k+1); omega_using []
    refine ⟨⟨(h.keep.trans ku).mono (by simp),?_,?_,?_,count,?_,?_⟩,by rw [count]; omega_using [hk]⟩
    · simpa only [iterF_succ] using pu
    · rw [ku.gpr .x19 (by decide),h.ptr]
    · rw [ua]; change a+BitVec.ofNat 64 (168*k)+BitVec.ofNat 64 168 = _
      rw [BitVec.add_assoc,← BitVec.ofNat_add]; congr 2
    · exact h.frame.trans (fu.sub (by
        intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨pairR p,by simp [singleWrites],fun _ h => h⟩
        · exact ⟨fullR a,by simp [singleWrites],single_block_sub a hk⟩
        · exact ⟨X2.callR (p+1536),by simp [singleWrites],fun _ h => h⟩
        · exact ⟨_,by simp [singleWrites],fun _ h => h⟩))
    · intro j hj
      by_cases he : j=k
      · subst j; simpa only [iterF_succ] using au
      · have hjk : j<k := by omega_using [hj, he]
        intro i hi
        have hc : (rateR21 (blockAt a j)).Contains (outAddr (blockAt a j) i) 8 :=
          Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
        rw [fu.readW hc (by
          intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact (hpa.sub_right (single_block_sub a (by omega_using [hk, hj]))).symm
          · exact Offset.disjoint a (Or.inl (by omega_using [hj, he])) (by omega_using [hk, hj]) (by omega_using [hk])
          · exact (hwa.sub_right (single_block_sub a (by omega_using [hk, hj]))).symm
          · exact hak.sub_left (single_block_sub a (by omega_using [hk, hj]))) (by decide)]
        exact h.out j hjk i hi
  · exact ⟨⟨fun _ _ => rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,pair,hp,
      by simpa [blockAt] using ha,hcount,Frame.refl _ _,fun j hj => by omega⟩

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! # The complete singleton fallback, including parser failure and saved flags -/

-- Formerly `VerifiedGarbage/Proof/MlKem/AArch64/Paired/FullPrepare.lean`, which only this module imported.
section

/-! # Constants and complete-stream rejection entry for the singleton fallback -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64

def fullPrep (out : Nat) : List Instr := Rej8.rejConsts ++
  [.movz .x .x9 0 0,.str .x .x9 .x19 1240] ++ fullEntry 400 out

def prepWrites (p : Addr) : List Region := [⟨p+1408,8⟩,⟨p+1240,8⟩]
def prepRegs : List Reg := [.x2,.x3,.x4,.x5,.x9,.x16]

theorem fullPrep_ok {s : State} {p out : Addr} {off : Nat} {B : Nat → Byte}
    (hoff : off<65536) (hp : s.gpr .x19=p) (hout : s.gpr .x27+BitVec.ofNat 64 off=out)
    (hc : Covers [⟨p,2048⟩] s.wr) (ho : Covers [⟨out,544⟩] s.wr)
    (hd : (Region.mk p 2048).Disjoint ⟨out,544⟩)
    (bytes : ∀i<840,s.mem ((p+400)+BitVec.ofNat 64 i)=B i)
    (tab : Rej8.TableArtifact s.mem (s.syms "VG_MLKEM_REJ_SHUFFLE"))
    (tr : Covers [⟨s.syms "VG_MLKEM_REJ_SHUFFLE",4096⟩] (s.rd++s.wr))
    (ts : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨p,2048⟩)
    (to : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨out,544⟩) :
    WP isa (.block (fullPrep off)) s fun u =>
      Keep prepRegs s u ∧ Frame (prepWrites p) s.mem u.mem ∧ Rej8.EntryW [] 280 B (p+400) out u ∧ u.gpr .x16=s.syms "VG_MLKEM_REJ_SHUFFLE" := by
  have iw {o l : Nat} (h : o+l≤2048) := Noise.inScratch hc h (by decide)
  rw [fullPrep,List.append_assoc,WP.block_append_iff]
  refine WP.mono_syms (Rej8.constants_ok s (by rw [hp]; exact iw (by decide))) fun a ⟨ka,ca,ma,ta⟩ sa => ?_
  have fa : Frame (prepWrites p) s.mem a.mem := by
    rw [ma,hp]
    exact (Frame.refl _ _).writeW (r := ⟨p+1408,8⟩) (by simp [prepWrites]) _ (Region.contains_self _ 8)
  have zero : WP isa (.block [.movz .x .x9 0 0,.str .x .x9 .x19 1240]) a fun c =>
      Keep [.x9] a c ∧ c.mem=a.mem.writeW (p+1240) (0 : BitVec 64) := by
    refine wp_movz fun b kb eb => wp_strx (a := p+1240) (by decide)
      (by rw [kb.get .x19,ka.get .x19,hp]; rfl)
      (by rw [kb.wr,ka.wr]; exact iw (by decide)) fun c kc => wp_nil ?_
    exact ⟨(kb.keep.trans kc.keep).mono (by decide),by rw [kc.mem,eb,kb.mem]; rfl⟩
  rw [WP.block_append_iff]
  refine WP.mono (WP.keepV (by decide) zero) fun c ⟨⟨kc,mc⟩,vc⟩ => ?_
  have pc : Keep [.x9,.x16] s c := (ka.trans kc).mono (by decide)
  have fc : Frame (prepWrites p) s.mem c.mem := by
    rw [mc]; exact fa.writeW (r := ⟨p+1240,8⟩) (by simp [prepWrites]) _ (Region.contains_self _ 8)
  have subs : ∀r∈prepWrites p,Region.Sub r ⟨p,2048⟩ := by
    intro r hr; simp only [prepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> exact Offset.sub_base p (by decide)
  have cc : Rej8.Constants c := by
    have v : c.v=a.v := vc
    exact ⟨by rw [v]; exact ca.index,by rw [v]; exact ca.mask,
      by simpa only [v] using ca.q,by simpa only [v] using ca.weights⟩
  have c16 : c.gpr .x16=s.syms "VG_MLKEM_REJ_SHUFFLE" := by rw [kc.get .x16,ta,sa]
  have ready : Rej8.TableReady c out := by
    refine ⟨?_,?_,?_⟩
    · rw [c16]; exact tab.frame fc (fun r hr => ts.sub_right (subs r hr))
    · rw [c16,pc.rd,pc.wr]; exact tr
    · rw [c16]; exact to
  have env : Rej8.EnvW 280 B (p+400) out c := rejection_envW (by decide) (by decide)
    (by rw [pc.wr]; exact hc) (by rw [pc.wr]; exact ho) hd
    (by
      intro i hi
      have hsep : ∀r∈prepWrites p,(Region.mk (p+400) 840).Disjoint r := by
        intro r hr; simp only [prepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> exact Offset.disjoint p (by decide) (by decide) (by decide)
      exact (fc.bytes hsep (by change 840≤2^64; decide) hi).trans (bytes i hi))
    (fun _ hm => ready.read hm) (fun _ hm => ready.artifact.vector hm) (fun _ hm => ready.disjoint hm)
  have env' : Rej8.EnvW 280 B (c.gpr .x19+400) (c.gpr .x27+BitVec.ofNat 64 off) c := by
    rw [pc.get .x19,pc.get .x27,hp,hout]; exact env
  refine WP.mono (fullEntry_ok c (by decide) hoff env' cc) fun u ⟨ku,eu⟩ => ?_
  refine ⟨(pc.trans ku.keep).mono (by decide),?_,?_,(ku.get .x16).trans c16⟩
  · rw [ku.mem]; exact fc
  · rw [pc.get .x19,pc.get .x27,hp,hout] at eu
    exact eu

end VG.Proof.MlKem.AArch64.Paired
end

end

-- Formerly `VerifiedGarbage/Proof/MlKem/AArch64/Paired/FullStart.lean`, which only this module imported.
section

/-! # Singleton fallback through all five SHAKE128 blocks -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3 (iterF)

def fullStartRegs : List Reg := initRegs++singleRegs

theorem fullStart_ok {s initial : State} {p seed : Addr} {sb ss a k : Nat}
    (hss : ss<4096) (hsb : sb+32≤32768) (h8 : sb%8=0)
    (hp : s.gpr .x19=p) (hbase : s.gpr .x27+BitVec.ofNat 64 ss=p)
    (hseed : s.gpr .x27+BitVec.ofNat 64 sb=seed)
    (hin : ∀j<4, InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hc : Covers [⟨p,2048⟩] s.wr) (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩)
    (sv : Noise.Saved p initial s.mem)
    (hsp : 48 ≤ s.sp.toNat) (hk : (Region.mk p 2048).Disjoint ⟨s.sp - 48, 48⟩) :
    WP isa (.seq (.block (Impl.MlKem.AArch64.Paired.fullInit sb ss a k))
      (.loop (singleBody sha3) (.nonzero .x .x22))) s fun t =>
      Keep fullStartRegs s t ∧ Frame [⟨p,2048⟩, ⟨s.sp - 48, 48⟩] s.mem t.mem ∧ Noise.Saved p initial t.mem ∧ Flags p s t.mem ∧
      t.gpr .x19=p ∧ t.gpr .x22=0 ∧
      PairAt t.mem p (iterF 5 (seedState s.mem seed a k)) (iterF 5 (seedState s.mem seed a k)) ∧
      Blocks t.mem (p+400) 5 (seedState s.mem seed a k) := by
  have iw {o l : Nat} (h : o+l≤2048) := Noise.inScratch hc h (by decide)
  refine WP.seq (WP.mono (fullInit_ok hss hsb h8 hp hbase hseed hin hc hsep)
    fun u ⟨ku,fu,flags,h19,h20,_,h22,pair⟩ => ?_)
  have svu : Noise.Saved p initial u.mem := sv.frame fu (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint_base p (by decide) (by decide))
  refine WP.mono (single_ok (sha3 := sha3) h19 h20 (by rw [h22]; rfl) pair
    (fun i hi => by
      rw [ku.rd,ku.wr]; obtain ⟨r,hr,hh⟩ := iw (by omega_using [hi] : 16*i+8≤2048)
      exact ⟨r,List.mem_append_right _ hr,hh⟩)
    (fun j hj i hi => by
      rw [ku.wr]; change InRegions s.wr ((p+BitVec.ofNat 64 400+BitVec.ofNat 64 (168*j))+BitVec.ofNat 64 (8*i)) 8
      rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
      exact iw (by omega_using [hj, hi]))
    (Offset.base_disjoint p (by decide) (by decide))
    (Offset.disjoint p (by decide) (by decide) (by decide))
    (Offset.base_disjoint p (by decide) (by decide))
    (by
      rw [ku.wr]
      have ha : Covers [pairR p] s.wr := by
        simpa only [BitVec.add_zero,pairR] using (Noise.coversScratch (off := 0) (len := 400) hc (by decide))
      exact Noise.coversTwo ha (Noise.coversScratch (off := 1536) (len := 136) hc (by decide)))
    (by rw [ku.sp]; exact hsp) (by rw [ku.sp]; exact hk.sub_left (Region.sub_prefix (by decide : 400≤2048)))
    (by rw [ku.sp]; exact hk.sub_left (Offset.sub_base p (by decide)))
    (by rw [ku.sp]; exact hk.sub_left (Offset.sub_base p (by decide)))) fun t ht => ?_
  have hf := ht.frame
  rw [ku.sp] at hf
  refine ⟨ku.trans ht.keep,?_,?_,?_,ht.ptr,?_,ht.pair,ht.out⟩
  · have fi : Frame [⟨p,2048⟩] s.mem u.mem := fu.sub (by
      intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨⟨p,2048⟩,by simp,Offset.sub_base p (by decide)⟩
      · exact ⟨⟨p,2048⟩,by simp,Region.sub_prefix (by decide : 400≤2048)⟩)
    exact (fi.mono (by simp)).trans (hf.sub (by
      intro r hr; simp only [singleWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨⟨p,2048⟩,by simp,Region.sub_prefix (by decide : 400≤2048)⟩
      · exact ⟨⟨p,2048⟩,by simp,Offset.sub_base p (by decide)⟩
      · exact ⟨⟨p,2048⟩,by simp,Offset.sub_base p (by decide)⟩
      · exact ⟨_,by simp,fun _ h => h⟩))
  · apply svu.frame hf
    intro r hr; simp only [singleWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Offset.disjoint_base p (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact hk.sub_left (Offset.sub_base p (by decide))
  · apply flags.frame hf
    intro r hr; simp only [singleWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Offset.disjoint_base p (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact hk.sub_left (Offset.sub_base p (by decide))
  · apply BitVec.eq_of_toNat_eq; exact ht.count

end VG.Proof.MlKem.AArch64.Paired
end

end

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.MlKem VG.Spec.MlKem

def fullSampleCode (sha3 : Impl.Sha3.AArch64.PairKernel) (sb ss off a k : Nat) : Prog isa :=
  .seq (.block (Impl.MlKem.AArch64.Paired.fullInit sb ss a k))
    (.seq (.loop (singleBody sha3) (.nonzero .x .x22)) (.seq (.block (fullPrep off)) fullFinish))

theorem fullSample_eq (L : KemLay) (kg : Bool) (a : Nat) :
    Impl.MlKem.AArch64.Paired.fullSample sha3 L kg a =
      fullSampleCode sha3 (if kg then KG.SB else KEM.SB) (if kg then KG.SS else KEM.SS)
        ((if kg then KG.AH else KEM.AH)+544*a) a L.k := by
  simp only [Impl.MlKem.AArch64.Paired.fullSample,fullSampleCode,fullPrep,fullEntry,
    fullFinish,singleBody,singleWords,Rej8.zeroSuffix,Rej8.zeroBody,seqs,List.append_assoc]

def fullRegs : List Reg := fullStartRegs++prepRegs++fullFinishRegs

/-- What a singleton sample writes, with the stack pointer at `sp`: the permutation's frame too. -/
def fullWrites (p out sp : Addr) : List Region := [⟨p,2048⟩,slotRegion out,⟨sp - 48, 48⟩]

structure FullPostW (B : Nat → Byte) (p out : Addr) (initial s u : State) : Prop where
  keep : Keep fullRegs s u
  frame : Frame (fullWrites p out s.sp) s.mem u.mem
  saved : Noise.Saved p initial u.mem
  coeffs : CoeffsUpToW true u.mem out (sampleAfter [] B 280).length (Sample.cvW (sampleAfter [] B 280)) (fun _ => 0)
  reduced : ReducedW (cw true) u.mem out
  status : u.gpr .x24=s.gpr .x24 &&& BitVec.ofNat 64 (if (sampleAfter [] B 280).length=256 then 1 else 0)
  flag22 : u.gpr .x22=s.gpr .x22
  flag23 : u.gpr .x23=s.gpr .x23
  ptr : u.gpr .x19=p

theorem fullSampleCode_ok {s initial : State} {p seed out : Addr} {sb ss off a k : Nat}
    (hss : ss<4096) (hsb : sb+32≤32768) (h8 : sb%8=0) (hoff : off<65536)
    (hk : 0<k) (hk256 : k≤256)
    (hp : s.gpr .x19=p) (hbase : s.gpr .x27+BitVec.ofNat 64 ss=p)
    (hseed : s.gpr .x27+BitVec.ofNat 64 sb=seed) (hout : s.gpr .x27+BitVec.ofNat 64 off=out)
    (hin : ∀j<4,InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hc : Covers [⟨p,2048⟩] s.wr) (ho : Covers [⟨out,544⟩] s.wr)
    (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩)
    (hd : (Region.mk p 2048).Disjoint ⟨out,544⟩)
    (sv : Noise.Saved p initial s.mem)
    (tab : Rej8.TableArtifact s.mem (s.syms "VG_MLKEM_REJ_SHUFFLE"))
    (tr : Covers [⟨s.syms "VG_MLKEM_REJ_SHUFFLE",4096⟩] (s.rd++s.wr))
    (ts : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨p,2048⟩)
    (to : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨out,544⟩)
    (hsp : 48 ≤ s.sp.toNat) (hpk : (Region.mk p 2048).Disjoint ⟨s.sp - 48, 48⟩)
    (tk : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨s.sp - 48, 48⟩) :
    WP isa (fullSampleCode sha3 sb ss off a k) s
      (FullPostW (xofByte (seedBytes s.mem seed a k)) p out initial s) := by
  have combined := WP.mono_syms (fullStart_ok (sha3 := sha3) (a := a) (k := k) hss hsb h8 hp hbase hseed hin hc hsep sv hsp hpk)
    (R := fun b => WP isa (.seq (.block (fullPrep off)) fullFinish) b
      (FullPostW (xofByte (seedBytes s.mem seed a k)) p out initial s))
    (fun b ⟨kb,fb,svb,flagsb,b19,_,_,blocks⟩ sy => by
      refine WP.seq (WP.mono (fullPrep_ok hoff b19
        (by rw [kb.get .x27]; exact hout) (by rw [kb.wr]; exact hc) (by rw [kb.wr]; exact ho) hd
        (fun i hi => blocks.xof hk hk256 hi)
        (by rw [sy]; exact tab.frame fb (by simpa using ⟨ts, tk⟩))
        (by rw [sy,kb.rd,kb.wr]; exact tr) (by rw [sy]; exact ts) (by rw [sy]; exact to)) fun c ⟨kc,fc,entry,_⟩ => ?_)
      have prepSub : ∀r∈prepWrites p,Region.Sub r ⟨p,2048⟩ := by
        intro r hr; simp only [prepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> exact Offset.sub_base p (by decide)
      have prepFlag : ∀r∈prepWrites p,(flagR p).Disjoint r := by
        intro r hr; simp only [prepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> exact Offset.disjoint p (by decide) (by decide) (by decide)
      have prepSaved : ∀r∈prepWrites p,(Noise.savedR p).Disjoint r := by
        intro r hr; simp only [prepWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> exact Offset.disjoint p (by decide) (by decide) (by decide)
      have cf := flagsb.frame fc prepFlag
      have cs := svb.frame fc prepSaved
      have flagOut : (flagR p).Disjoint (slotRegion out) :=
        hd.sub_left (Offset.sub_base p (by decide))
      have savedOut : (Noise.savedR p).Disjoint (slotRegion out) :=
        hd.sub_left (Offset.sub_base p (by decide))
      have read {off : Nat} (fit : off+8≤2048) : InRegions (c.rd++c.wr) (p+BitVec.ofNat 64 off) 8 := by
        rw [kc.rd,kc.wr,kb.rd,kb.wr]
        obtain ⟨r,hr,hh⟩ := Noise.inScratch hc fit (by decide)
        exact ⟨r,List.mem_append_right _ hr,hh⟩
      refine WP.mono (fullFinish_ok entry (by rw [kc.get .x19,b19]) cf flagOut
        (read (by decide)) (read (by decide))) fun u hu => ?_
      refine ⟨?_,?_,cs.frame hu.frame (by simpa using savedOut),hu.coeffs,hu.reduced,?_,hu.flag22,hu.flag23,?_⟩
      · exact ((kb.trans kc).trans hu.keep).mono (by simp [fullRegs,List.append_assoc])
      · have first : Frame (fullWrites p out s.sp) s.mem b.mem := fb.mono (by simp [fullWrites])
        have second : Frame (fullWrites p out s.sp) b.mem c.mem := fc.sub (fun r hr =>
          ⟨⟨p,2048⟩,by simp [fullWrites],prepSub r hr⟩)
        exact (first.trans second).trans (hu.frame.mono (by simp [fullWrites]))
      · rw [hu.status,kc.get .x24,kb.get .x24]
      · rw [hu.keep.get .x19,kc.get .x19,b19])
  exact WP.seq (WP.mono (WP.seq_iff.mp combined) fun b hb => WP.seq hb)

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! # The initial three-block singleton sample -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Proof.MlKem VG.Spec.MlKem

structure SingleContext (p out table : Addr) (s : State) : Prop where
 scratch : Covers [⟨p,2048⟩] s.wr
 output : Covers [slotRegion out] s.wr
 apart : (Region.mk p 2048).Disjoint (slotRegion out)
 artifact : Rej8.TableArtifact s.mem table
 readable : Covers [⟨table,4096⟩] (s.rd++s.wr)
 tableScratch : (Region.mk table 4096).Disjoint ⟨p,2048⟩
 tableOut : (Region.mk table 4096).Disjoint (slotRegion out)
 /-- The permutation's frame, below the stack pointer, apart from the rest. -/
 sp48 : 48 ≤ s.sp.toNat
 stkP : (Region.mk p 2048).Disjoint ⟨s.sp - 48, 48⟩
 stkO : (slotRegion out).Disjoint ⟨s.sp - 48, 48⟩
 stkT : (Region.mk table 4096).Disjoint ⟨s.sp - 48, 48⟩

theorem SingleContext.frame {s t : State} {p out table : Addr} (h : SingleContext p out table s)
    (hr : t.rd=s.rd) (hw : t.wr=s.wr) (hs : t.sp=s.sp) (hf : Frame (fullWrites p out s.sp) s.mem t.mem) :
    SingleContext p out table t := by
  refine ⟨by rw [hw]; exact h.scratch,by rw [hw]; exact h.output,h.apart,?_,
    by rw [hr,hw]; exact h.readable,h.tableScratch,h.tableOut,by rw [hs]; exact h.sp48,
    by rw [hs]; exact h.stkP,by rw [hs]; exact h.stkO,by rw [hs]; exact h.stkT⟩
  exact h.artifact.frame hf (by
    intro r hr; simp only [fullWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl; exact h.tableScratch; exact h.tableOut; exact h.stkT)

def lastStartCode (sha3 : Impl.Sha3.AArch64.PairKernel) (sb ss a k off : Nat) : Prog isa :=
 .seq (.block (Impl.MlKem.AArch64.Paired.init sb ss a a k))
  (.seq (Impl.MlKem.AArch64.Paired.squeeze sha3)
   (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts) (Impl.MlKem.AArch64.Paired.reject 400 off .x22)))

def lastStartRegs : List Reg := startRegs++[.x9,.x16]++
 [.x22,.x0,.x2,.x3,.x4,.x5,.x6,.x7,.x15]

structure LastStartPostW (B : Nat→Byte) (p out table : Addr) (s t : State) : Prop where
 keep : Keep lastStartRegs s t
 frame : Frame (fullWrites p out s.sp) s.mem t.mem
 saved : Noise.Saved p s t.mem
 context : SingleContext p out table t
 coeffs : Rej8.CoeffsW t.mem out (sampleAfter [] B 168)
 flag : (t.gpr .x22).toNat=if (sampleAfter [] B 168).length=256 then 1 else 0
 ptr : t.gpr .x19=p

/-- The three blocks of the stream `B` at `p + 400` and the caller's registers
saved: where the singleton's first rejection starts. -/
structure LoadedW (B : Nat→Byte) (p table : Addr) (s u : State) : Prop where
 keep : Keep startRegs s u
 frame : Frame [⟨p,2048⟩,⟨s.sp - 48,48⟩] s.mem u.mem
 saved : Noise.Saved p s u.mem
 ptr : u.gpr .x19=p
 stream : ∀i<504,u.mem ((p+400)+BitVec.ofNat 64 i)=B i
 table : u.syms "VG_MLKEM_REJ_SHUFFLE"=table

/-- The rejection's constants, after `LoadedW`. -/
structure LastConstsW (B : Nat→Byte) (p out table : Addr) (u v : State) : Prop where
 keep : Keep [.x9,.x16] u v
 frame : Frame [⟨p+1408,8⟩] u.mem v.mem
 context : SingleContext p out table v
 env : Rej8.EnvW 168 B (p+400) out v
 constants : Rej8.Constants v
 pointer : v.gpr .x19=p
 tablePtr : v.gpr .x16=table

theorem LoadedW.consts {B : Nat→Byte} {p out table : Addr} {s u : State} (h : LoadedW B p table s u)
    (ctx : SingleContext p out table s) :
    WP isa (.block Impl.MlKem.AArch64.Rej8.rejConsts) u (LastConstsW B p out table u) := by
  have cu := ctx.frame h.keep.rd h.keep.wr h.keep.sp (h.frame.mono (by simp [fullWrites]))
  refine WP.mono_syms (Rej8.constants_ok u (by
    rw [h.ptr]; exact Noise.inScratch cu.scratch (by decide) (by decide)))
    fun v ⟨kv,cv,mv,tv⟩ syv => ?_
  have fv : Frame [⟨p+1408,8⟩] u.mem v.mem := by
    rw [mv,h.ptr]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ 8)
  have fvBig : Frame (fullWrites p out u.sp) u.mem v.mem := fv.sub (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact ⟨⟨p,2048⟩,by simp [fullWrites],Offset.sub_base p (by decide)⟩)
  have ctv := cu.frame kv.rd kv.wr kv.sp fvBig
  have v16 : v.gpr .x16=table := by rw [tv,syv,h.table]
  have stream : ∀i<504,v.mem ((p+400)+BitVec.ofNat 64 i)=B i := by
    intro i hi
    have hd : ∀r∈[Region.mk (p+1408) 8],(Region.mk (p+400) 504).Disjoint r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst r
      exact Offset.disjoint p (d := 400) (e := 1408) (n := 504) (k := 8) (by decide) (by decide) (by decide)
    exact (fv.bytes hd (by change 504≤2^64; decide) hi).trans (h.stream i hi)
  have ready : Rej8.TableReady v out :=
    ⟨by rw [v16]; exact ctv.artifact,by rw [v16]; exact ctv.readable,by rw [v16]; exact ctv.tableOut⟩
  have env := rejection_envW (off := 400) (N := 168) (by decide) (by decide)
    ctv.scratch ctv.output ctv.apart stream (fun _ hm => ready.read hm)
    (fun _ hm => ready.artifact.vector hm) (fun _ hm => ready.disjoint hm)
  exact ⟨kv,fv,ctv,env,cv,(kv.get .x19).trans h.ptr,v16⟩

/-- The singleton's first rejection, over three blocks. -/
theorem LoadedW.reject {B : Nat→Byte} {p out table : Addr} {off : Nat} {s u : State} (h : LoadedW B p table s u)
    (hoff : off<65536) (hout : s.gpr .x27+BitVec.ofNat 64 off=out) (ctx : SingleContext p out table s) :
    WP isa (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts) (Impl.MlKem.AArch64.Paired.reject 400 off .x22)) u
      (LastStartPostW B p out table s) := by
  refine WP.seq (WP.mono (h.consts ctx) fun v hv => ?_)
  have v28 : v.gpr .x27=s.gpr .x27 := (hv.keep.get .x27).trans (h.keep.get .x27)
  have us : u.sp = s.sp := h.keep.sp
  have vs : v.sp = s.sp := hv.keep.sp.trans us
  have fvBig : Frame (fullWrites p out s.sp) u.mem v.mem := hv.frame.sub (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact ⟨⟨p,2048⟩,by simp [fullWrites],Offset.sub_base p (by decide)⟩)
  have svv := h.saved.frame hv.frame (by
    simp only [List.mem_singleton,forall_eq]
    exact Offset.disjoint p (by decide) (by decide) (by decide))
  refine WP.mono (reject_ok v (by decide) hoff (by decide)
    (by rw [hv.pointer,v28,hout]; exact hv.env) hv.constants) fun t ht => ?_
  have ft : Frame [slotRegion out] v.mem t.mem := by rw [v28,hout] at ht; exact ht.frame
  have ftBig := ft.mono (rs' := fullWrites p out v.sp) (by simp [fullWrites])
  have svt := svv.frame ft (by simp only [List.mem_singleton,forall_eq]; exact ctx.apart.sub_left (Offset.sub_base p (by decide)))
  refine ⟨((h.keep.trans hv.keep).trans ht.keep).mono (by simp [lastStartRegs,List.append_assoc]),
    ((h.frame.mono (by simp [fullWrites])).trans fvBig).trans (by rw [← vs]; exact ftBig),svt,
    hv.context.frame ht.keep.rd ht.keep.wr ht.keep.sp ftBig,?_,ht.flagValue,(ht.keep.get .x19).trans hv.pointer⟩
  simpa only [v28,hout] using ht.coeffs

theorem lastStart_ok {s : State} {p seed out table : Addr} {sb ss a k off : Nat}
    (hss : ss<65536) (hsb : sb+32≤32768) (h8 : sb%8=0) (hoff : off<65536)
    (hk : 0<k) (hk256 : k≤256)
    (hp : s.gpr .x27+BitVec.ofNat 64 ss=p) (hseed : s.gpr .x27+BitVec.ofNat 64 sb=seed)
    (hout : s.gpr .x27+BitVec.ofNat 64 off=out)
    (hin : ∀j<4,InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩)
    (ctx : SingleContext p out table s) (ht : s.syms "VG_MLKEM_REJ_SHUFFLE"=table) :
    WP isa (lastStartCode sha3 sb ss a k off) s
      (LastStartPostW (xofByte (seedBytes s.mem seed a k)) p out table s) := by
  have combined := WP.mono_syms (start_ok (sha3 := sha3) (a := a) (b := a) (k := k) hss hsb h8 hp hseed hin ctx.scratch hsep ctx.sp48 ctx.stkP)
    (R := fun u => WP isa (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts)
      (Impl.MlKem.AArch64.Paired.reject 400 off .x22)) u
      (LastStartPostW (xofByte (seedBytes s.mem seed a k)) p out table s))
    (fun u ⟨ku,fu,svu,u19,_,_,bu,_⟩ sy =>
      LoadedW.reject ⟨ku,fu,svu,u19,fun _ hi => bu.xof hk hk256 hi,by rw [sy]; exact ht⟩ hoff hout ctx)
  exact WP.seq (WP.mono (WP.seq_iff.mp combined) fun u hu => WP.seq hu)

end VG.Proof.MlKem.AArch64.Paired
