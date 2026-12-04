module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Three
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MaskThree
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMaskBytes
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsExec
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Proof.Framework.TaintSumGeneric
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Three
meta import VerifiedGarbage.Proof.Sha3.AArch64.Variant
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.RegSet

/-! # ML-DSA signing on AArch64, three SHAKE256 states at a time, is correct and constant time -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign.Three
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign hiding masks
open VG.Impl.MlDsa.AArch64.Sign.Three
open VG.Impl.MlDsa.AArch64.Call (Ptr sc callAt seqR)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlKem.AArch64 (Keep wp_movz wp_strx wp_strb wp_nil wp_strq wp_vop)
open VG.Spec.Sha3 (bytesAt stateAt keccakF)

/-! ## A seed and blocks of zeros -/

/-- The message of the third state when it expands a mask. -/
abbrev seedMessage (Bs : List Byte) : List Byte := Spec.Sha3.pad 136 Spec.Sha3.shakeSuffix Bs ++ List.replicate 544 0

theorem pad_length {Bs : List Byte} (h : Bs.length=66) : (Spec.Sha3.pad 136 Spec.Sha3.shakeSuffix Bs).length=136 := by
  simp [Spec.Sha3.pad,Spec.Sha3.padding,h]

theorem zero_block {Bs : List Byte} (h : Bs.length=66) {b : Nat} (hb : b+1<5) :
    Spec.Sha3.block 136 (seedMessage Bs) (b+1)=List.replicate 136 0 := by
  have hl := pad_length h
  rw [Spec.Sha3.block,seedMessage,List.drop_append,List.drop_of_length_le (by omega_using [hl]),List.nil_append,hl,
    List.drop_replicate,List.take_replicate,Nat.min_eq_left (by omega_using [hb])]

theorem permuted_one (A : Spec.Sha3.State) : Resident.permuted A (0+1)=keccakF A := rfl

/-- Absorbing a seed, then zeros, gives the states SHAKE256 squeezes. -/
theorem absorb_seed {Bs : List Byte} (h : Bs.length=66) : ∀{b : Nat},b<5 →
    VG.Proof.Sha3.absorbN 136 (seedMessage Bs) (b+1)=Resident.permuted (ResidentSeed66.A0 Bs) (b+1)
  | 0,_ => by
    have hl := pad_length h
    have e := ResidentSeed66.padded_A0 h
    unfold VG.Proof.MlKem.padded at e
    rw [VG.Proof.Sha3.absorb_eq,hl] at e
    rw [VG.Proof.Sha3.absorbN_append _ (by omega_using [hl]),permuted_one]
    exact e
  | b+1,hb => by
    rw [VG.Proof.Sha3.absorbN_succ,zero_block h hb,absorb_seed h (by omega_using [hb])]
    exact congrArg keccakF (by simpa only [List.nil_append,VG.Proof.Sha3.xorBytes_nil] using
      VG.Proof.Sha3.xorBytes_append_replicate (Resident.permuted (ResidentSeed66.A0 Bs) (b+1)) [] 136)

/-! ## Zeros in memory -/

def Zeros (m : Mem) (a : Addr) (n : Nat) : Prop := ∀i<n,m (a+BitVec.ofNat 64 i)=0

theorem Zeros.write {m : Mem} {a : Addr} {n k : Nat} (h : Zeros m a n) (hk : n+k≤2^64) :
    Zeros (m.write (a+BitVec.ofNat 64 n) k 0) a (n+k) := by
  intro i hi
  simp only [Mem.write]
  split
  · exact BitVec.extractLsb'_zero ..
  · rename_i hn
    refine h i (Classical.byContradiction fun hc => hn ?_)
    rw [show i=n+(i-n) by omega_using [hc],BitVec.ofNat_add,← BitVec.add_assoc,Mem.sub_ofNat_toNat _ (by omega_using [hi, hk])]
    omega_using [hi, hc]

theorem Zeros.bytes {m : Mem} {a : Addr} {n : Nat} (h : Zeros m a n) {d k : Nat} (hd : d+k≤n) :
    bytesAt m (a+BitVec.ofNat 64 d) k=List.replicate k 0 := by
  refine List.eq_replicate_iff.mpr ⟨VG.Proof.Sha3.bytesAt_length _ _ _,fun x hx => ?_⟩
  simp only [bytesAt,List.mem_map,List.mem_range] at hx
  obtain ⟨i,hi,rfl⟩ := hx
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h _ (by omega_using [hd, hi])

theorem zeroMessage_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s)
    (hc : inB wbs (sc oMG) 680=true) : WP isa (.block zeroMessage) s fun t =>
      PPostB S s t [(sc oMG,680)] ∧ Zeros t.mem (pa s (sc oMG)) 680 := by
  have hw := L.inW hc
  have hin {d k : Nat} (hd : d+k≤680) : InRegions s.wr (pa s (sc oMG)+BitVec.ofNat 64 d) k :=
    inRegions_sub hw hd (by omega_using [hd])
  have hf {m m' : Mem} {d k : Nat} {v : BitVec (8*k)} (hd : d+k≤680) (hf : Frame [⟨pa s (sc oMG),680⟩] m m') :
      Frame [⟨pa s (sc oMG),680⟩] m (m'.write (pa s (sc oMG)+BitVec.ofNat 64 d) k v) :=
    hf.write (List.mem_singleton_self _) _ (Offset.contains_base _ hd (by omega_using [hd]))
  unfold zeroMessage
  rw [WP.block_append_iff,List.map_eq_flatMap]
  refine wp_vop (d:=.v0) (x:=0) rfl fun a ha => ?_
  refine WP.mono (wp_range_flatMap (M:=isa) (fun k t => t.v .v0=0 ∧ Keep [] s t ∧
    Frame [⟨pa s (sc oMG),680⟩] s.mem t.mem ∧ Zeros t.mem (pa s (sc oMG)) (16*k))
    (fun k t hk ⟨hv,ht,hm,hz⟩ => ?_) 42 (Nat.le_refl _) a
    ⟨ha.v,ha.keep,by rw [ha.mem]; exact Frame.refl _ _,fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨_,ht,hm,hz⟩ => ?_
  · refine wp_strq (a:=pa s (sc oMG)+BitVec.ofNat 64 (16*k)) ⟨by simp only [oMG]; omega,by simp only [oMG]; omega⟩
      (by rw [ht.gpr .x28 (by simp),pa_sc_add]) (by rw [ht.wr]; exact hin (by omega_using [hk])) fun u hu => wp_nil ?_
    refine ⟨by rw [hu.v,hv],(ht.trans hu.keep).mono (by simp),?_,?_⟩
    · rw [hu.mem]; exact hf (by omega_using [hk]) hm
    · rw [hu.mem,hv,Nat.mul_succ]; exact hz.write (by omega_using [hk])
  · refine wp_movz fun b hb e9 => wp_strx (a:=pa s (sc oMG)+BitVec.ofNat 64 672) (by decide)
      (by rw [hb.get .x28,ht.gpr .x28 (by simp),pa_sc_add]) (by rw [hb.wr,ht.wr]; exact hin (by decide)) fun u hu => wp_nil ?_
    have k := ((ht.trans hb.keep).trans hu.keep)
    refine ⟨postB_of_keep (k.mono (rs':=[.x9]) (by simp)) (by decide) ?_,?_⟩
    · rw [hu.mem,hb.mem]; exact hf (k:=8) (by decide) hm
    · rw [hu.mem,hb.mem,e9]; exact hz.write (k:=8) (by decide)

/-! ## The third seed -/

/-- What the seed of the third state needs of the layout. -/
def thirdChk (rbs wbs : List (Reg × Nat)) : Bool :=
  inB wbs (sc oMG) 680 && seedChk rbs wbs oMG && keepB rbs wbs [(sc oMG,680)] (sc oMS) 64 &&
  keepB rbs wbs [(sc oMG,680)] (sc oKAP) 8 && keepB rbs wbs (seedWrites oMG) (sc (oMG+66)) 614

def thirdWrites : List (Ptr × Nat) := (sc oMG,680) :: seedWrites oMG

theorem seedWrites_kept (d : Nat) : ∀w∈seedWrites d,w.1.1∈keptRegs := by simp [seedWrites,sc,keptRegs]

theorem seedMessage_eq {Bs : List Byte} (h : Bs.length=66) :
    ((Bs++List.replicate 614 0).set 66 0x1f).set 135 0x80=seedMessage Bs := by
  have e : ((List.replicate 614 (0 : Byte)).set 0 0x1f).set 69 0x80=
      Spec.Sha3.padding 136 Spec.Sha3.shakeSuffix 66++List.replicate 544 0 := by decide +kernel
  rw [List.set_append_right _ _ (by omega_using [h]),List.set_append_right _ _ (by omega_using [h]),h,e,← List.append_assoc]
  rw [seedMessage,Spec.Sha3.pad,h]

theorem thirdSeed_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {r x : Nat}
    (hc : thirdChk rbs wbs=true) (hr : r<4096) (hx : x+r<2^16) {R : List Byte}
    (hR : bytesAt s.mem (pa s (sc oMS)) 64=R) (hk : s.mem.readW (pa s (sc oKAP)) 64=BitVec.ofNat 64 x) :
    WP isa (thirdSeed r) s fun u => PPostB S s u thirdWrites ∧
      bytesAt u.mem (pa u (sc oMG)) 680=seedMessage (R++integerToBytes (x+r) 2) := by
  simp only [thirdChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨cw,cs,k0,k1,k2⟩ := hc
  unfold thirdSeed
  refine WP.seq (WP.mono (zeroMessage_ok L cw) fun a ⟨ha,hz⟩ => ?_)
  have La := L.post ha
  refine WP.seq (WP.mono (maskSeedAt_ok La cs hr hx ((L.keepBytes ha k0).trans hR) ((L.keepW ha k1).trans hk))
    fun b ⟨hb,hs⟩ => ?_)
  have hab := PPostB.trans ha hb (ws := thirdWrites) (seedWrites_kept _) (by simp [thirdWrites]) fun _ h => List.mem_cons_of_mem _ h
  have h66 : (R++integerToBytes (x+r) 2).length=66 := by
    rw [← hs]; exact VG.Proof.Sha3.bytesAt_length _ _ _
  have h680 : bytesAt b.mem (pa b (sc oMG)) 680=(R++integerToBytes (x+r) 2)++List.replicate 614 0 := by
    rw [VG.Proof.MlKem.bytesAt_add _ _ 66 614,hs,pa_sc_add,La.keepBytes hb k2,← pa_sc_add,ha.pa (by simp [keptRegs]),
      hz.bytes (by decide)]
  have hin {d : Nat} (hd : d+1≤680) : InRegions b.wr (pa b (sc oMG)+BitVec.ofNat 64 d) 1 :=
    inRegions_sub ((L.post hab).inW cw) hd (by omega_using [hd])
  have hf {m m' : Mem} {d : Nat} {v : Byte} (hd : d+1≤680) (hf : Frame [⟨pa b (sc oMG),680⟩] m m') :
      Frame [⟨pa b (sc oMG),680⟩] m (m'.writeW (pa b (sc oMG)+BitVec.ofNat 64 d) v) :=
    hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hd (by omega_using [hd]))
  have hp : WP isa (.block padSeed) b fun u => PPostB S b u [(sc oMG,680)] ∧
      u.mem=(b.mem.writeW (pa b (sc oMG)+BitVec.ofNat 64 66) (0x1f : Byte)).writeW
        (pa b (sc oMG)+BitVec.ofNat 64 135) (0x80 : Byte) := by
    unfold padSeed
    refine wp_movz fun c hc e => wp_strb (a:=pa b (sc oMG)+BitVec.ofNat 64 66) (by decide)
      (by rw [hc.get .x28,pa_sc_add]) (by rw [hc.wr]; exact hin (by decide)) fun d hd => ?_
    refine wp_movz fun c' hc' e' => wp_strb (a:=pa b (sc oMG)+BitVec.ofNat 64 135) (by decide)
      (by rw [hc'.get .x28,hd.gpr,hc.get .x28,pa_sc_add]) (by rw [hc'.wr,hd.wr,hc.wr]; exact hin (by decide)) fun u hu => wp_nil ?_
    have hm : u.mem=(b.mem.writeW (pa b (sc oMG)+BitVec.ofNat 64 66) (0x1f : Byte)).writeW
        (pa b (sc oMG)+BitVec.ofNat 64 135) (0x80 : Byte) := by
      rw [hu.mem,e',hc'.mem,hd.mem,e,hc.mem]; rfl
    refine ⟨postB_of_keep ((((hc.keep.trans hd.keep).trans hc'.keep).trans hu.keep).mono (rs':=[.x9]) (by simp))
      (by decide) ?_,hm⟩
    rw [hm]; exact hf (by decide) (hf (by decide) (Frame.refl _ _))
  refine WP.mono hp fun u ⟨hu,hm⟩ => ⟨PPostB.trans hab hu (by simp [sc,keptRegs]) (fun _ h => h) (by simp [thirdWrites]),?_⟩
  rw [hu.pa (by simp [keptRegs]),hm,VG.Proof.MlKem.bytesAt_writeW8 _ _ (by decide) (by decide),
    VG.Proof.MlKem.bytesAt_writeW8 _ _ (by decide) (by decide),h680,seedMessage_eq h66]

/-! ## The three states -/

def permuteChk (p : Params) : Bool :=
  inB (sgB p) (sc oMP) 132 && inB (sgB p) (sc oMG) 680 && inB (sgW p) (sc (oR4 p)) 2040 && inB (sgW p) (sc oPS) 776 &&
  sepB (sgR p) (sgW p) (sc oMP) 132 (sc (oR4 p)) 2040 && sepB (sgR p) (sgW p) (sc oMP) 132 (sc oPS) 776 &&
  sepB (sgR p) (sgW p) (sc oMG) 680 (sc (oR4 p)) 2040 && sepB (sgR p) (sgW p) (sc oMG) 680 (sc oPS) 776 &&
  sepB (sgR p) (sgW p) (sc (oR4 p)) 2040 (sc oPS) 776

theorem permuteChk_ok {p : Params} (hp : Ok3 p) : permuteChk p=true := by
  rcases hp with rfl|rfl|rfl <;> decide

abbrev permuteWrites (p : Params) : List (Ptr × Nat) := [(sc (oR4 p),2040),(sc oPS,776)]

abbrev permuteArgs (p : Params) : List (Reg × Impl.MlDsa.AArch64.Call.Arg) :=
  [(.x0,.ptr (sc oMP)),(.x1,.ptr (sc oMG)),(.x2,.ptr (sc (oR4 p))),(.x3,.ptr (sc oPS))]

theorem permuteArgs_ok (p : Params) : ∀a∈permuteArgs p,a.2.Ok ∧ a.1∈argRegs := by
  simp only [permuteArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨ptr_ok (sc_bases _),by decide⟩,⟨ptr_ok (sc_bases _),by decide⟩,⟨ptr_ok (sc_bases _),by decide⟩,
    ptr_ok (sc_bases _),by decide⟩

theorem permuteArgs_val {p : Params} {s s1 : State} (h : Args (permuteArgs p) s s1) (r : Reg) (q : Ptr)
    (hm : (r,Impl.MlDsa.AArch64.Call.Arg.ptr q)∈permuteArgs p) : s1.gpr r=pa s q := h.1.1 _ hm

abbrev permuteReads (s : State) : List Region := [⟨pa s (sc oMP),132⟩,⟨pa s (sc oMG),680⟩]
abbrev permuteOuts (p : Params) (s : State) : List Region := [⟨pa s (sc (oR4 p)),2040⟩,⟨pa s (sc oPS),776⟩]

section
variable {p : Params} {S : Nat} {s s1 : State} (hp : Ok3 p) (L : Lay S (sgR p) (sgW p) s)
include hp L

theorem permute_pre (h1 : Args (permuteArgs p) s s1) :
    MaskThree.K.pre (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s)) := by
  have hc := permuteChk_ok hp
  simp only [permuteChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,_,_,d1,d2,d3,d4,d5⟩ := hc
  have e0 : MaskThree.sd (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s))=pa s (sc oMP) := permuteArgs_val h1 .x0 _ (by simp)
  have e1 : MaskThree.mg (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s))=pa s (sc oMG) := permuteArgs_val h1 .x1 _ (by simp)
  have e2 : MaskThree.ou (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s))=pa s (sc (oR4 p)) := permuteArgs_val h1 .x2 _ (by simp)
  have e3 : MaskThree.sr (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s))=pa s (sc oPS) := permuteArgs_val h1 .x3 _ (by simp)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e0,e1]; rfl
  · rw [e2,e3]; rfl
  · rw [e0,e2]; exact L.disj d1
  · rw [e0,e3]; exact L.disj d2
  · rw [e1,e2]; exact L.disj d3
  · rw [e1,e3]; exact L.disj d4
  · rw [e2,e3]; exact L.disj d5

theorem permute_cov : Covers (permuteReads s++permuteOuts p s) (s.rd++s.wr) ∧ Covers (permuteOuts p s) s.wr := by
  have hc := permuteChk_ok hp
  simp only [permuteChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨i1,i2,w1,w2,_⟩ := hc
  have hW : Covers (permuteOuts p s) s.wr := Covers.cons (L.cW w1) (L.cW w2)
  exact ⟨Covers.append_left (Covers.cons (L.cR i1) (L.cR i2)) (Covers.right hW),hW⟩
end

/-- What the streams of the two seeds and of the message give. -/
theorem permute_ok {p : Params} {S : Nat} {s : State} (hp : Ok3 p) (L : Lay S (sgR p) (sgW p) s) :
    WP isa (permute p) s fun u => PPostB S s u (permuteWrites p) ∧
      (∀j<2,bytesAt u.mem (pa u (sc (oR4 p+680*j))) (zLen p)=H (bytesAt s.mem (pa s (sc (oMP+66*j))) 66) (zLen p)) ∧
      MaskThree.Blocks u.mem (pa u (sc (oR4 p+1360))) 5 (VG.Proof.Sha3.absorbN 136 (bytesAt s.mem (pa s (sc oMG)) 680)) ∧
      stateAt u.mem (pa u (sc (oPS+400)))=Spec.Sha3.absorb 136 (bytesAt s.mem (pa s (sc oMG)) 680) := by
  have cv := permute_cov hp L
  refine WP.mono (callAt_ok L.s64 (MaskThree.callee S) (permuteArgs_ok p) (by simp [permuteArgs])
    (fun s1 h1 => permute_pre hp L h1) cv.1 cv.2) fun u ⟨hP,s1,h1,hq⟩ => ?_
  have hu : PPostB S s u (permuteWrites p) := hP.b
  have e0 : MaskThree.sd (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s))=pa s (sc oMP) := permuteArgs_val h1 .x0 _ (by simp)
  have e1 : MaskThree.mg (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s))=pa s (sc oMG) := permuteArgs_val h1 .x1 _ (by simp)
  have e2 : MaskThree.ou (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s))=pa s (sc (oR4 p)) := permuteArgs_val h1 .x2 _ (by simp)
  have e3 : MaskThree.sr (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s))=pa s (sc oPS) := permuteArgs_val h1 .x3 _ (by simp)
  have em : (s1.callEntry.withRegions (permuteReads s) (permuteOuts p s)).mem=s.mem := show s1.mem=s.mem from Args.mem h1
  obtain ⟨o0,o1,o2,o3⟩ := hq
  rw [e2,e0,em,ResidentMask.seedState_eq] at o0
  rw [e2,e0,em,ResidentMask.seedState_eq] at o1
  rw [e2,MaskThree.msg,e1,em] at o2
  rw [MaskThree.th,e3,MaskThree.msg,e1,em] at o3
  have hz : ∃d,(d=18∨d=20) ∧ zLen p=32*d := by
    rcases hp with rfl|rfl|rfl
    exacts [⟨18,.inl rfl,by decide⟩,⟨20,.inr rfl,by decide⟩,⟨20,.inr rfl,by decide⟩]
  obtain ⟨d,hd,ez⟩ := hz
  refine ⟨hu,fun j hj => ?_,?_,?_⟩
  · rw [ez,← pa_sc_add,← pa_sc_add,hu.pa (by simp [keptRegs])]
    rcases (by omega_using [hj] : j=0∨j=1) with rfl|rfl
    · rw [BitVec.add_zero,BitVec.add_zero]
      exact ResidentMask.stream_mask_bytes hd (VG.Proof.Sha3.bytesAt_length _ _ _) o0
    · exact ResidentMask.stream_mask_bytes hd (VG.Proof.Sha3.bytesAt_length _ _ _) o1
  · rw [← pa_sc_add,hu.pa (by simp [keptRegs])]; exact o2
  · rw [← pa_sc_add,hu.pa (by simp [keptRegs])]; exact o3

theorem permute_tr {p : Params} {S : Nat} (hp : Ok3 p) :
    RelCT isa (LRel S (sgR p) (sgW p)) (permute p) fun _ _ => True := by
  refine callAt_tr (MaskThree.callee S) (permuteArgs_ok p) (by simp [permuteArgs]) fun x y x1 y1 R h1 h2 => ?_
  have a0 : pa x (sc oMP)=pa y (sc oMP) := R.pa (by change Reg.x28∈bases; decide)
  have a1 : pa x (sc oMG)=pa y (sc oMG) := R.pa (by change Reg.x28∈bases; decide)
  have a2 : pa x (sc (oR4 p))=pa y (sc (oR4 p)) := R.pa (by change Reg.x28∈bases; decide)
  have a3 : pa x (sc oPS)=pa y (sc oPS) := R.pa (by change Reg.x28∈bases; decide)
  have er : permuteReads x=permuteReads y := by simp only [permuteReads,a0,a1]
  have ew : permuteOuts p x=permuteOuts p y := by simp only [permuteOuts,a2,a3]
  refine ⟨permuteReads x,permuteOuts p x,permute_pre hp R.lx h1,by rw [er,ew]; exact permute_pre hp R.ly h2,?_,
    (permute_cov hp R.lx).1,(permute_cov hp R.lx).2,by rw [er,ew]; exact (permute_cov hp R.ly).1,
    by rw [ew]; exact (permute_cov hp R.ly).2⟩
  exact ⟨(Args.r0 h1).trans (a0.trans (Args.r0 h2).symm),(Args.r1 h1).trans (a1.trans (Args.r1 h2).symm),(Args.r2 h1).trans (a2.trans (Args.r2 h2).symm),
    (Args.r3 h1).trans (a3.trans (Args.r3 h2).symm),(Args.sp h1).trans (R.sp.trans (Args.sp h2).symm)⟩

/-! ## Two seeds -/

def seedsWrites : List (Ptr × Nat) := seedWrites oMP++seedWrites (oMP+66)

def seedsChk (rbs wbs : List (Reg × Nat)) : Bool :=
  seedChk rbs wbs oMP && seedChk rbs wbs (oMP+66) && keepB rbs wbs (seedWrites oMP) (sc oMS) 64 &&
  keepB rbs wbs (seedWrites oMP) (sc oKAP) 8 && keepB rbs wbs (seedWrites (oMP+66)) (sc oMP) 66

/-- The seeds of `n` masks from `x`. -/
def Seeds (R : List Byte) (x n : Nat) (s : State) : Prop :=
  ∀j<n,bytesAt s.mem (pa s (sc (oMP+66*j))) 66=R++integerToBytes (x+j) 2

theorem seeds_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {r x : Nat}
    (hc : seedsChk rbs wbs=true) (hr : r+1<4096) (hx : x+(r+1)<2^16) {R : List Byte}
    (hR : bytesAt s.mem (pa s (sc oMS)) 64=R) (hk : s.mem.readW (pa s (sc oKAP)) 64=BitVec.ofNat 64 x) :
    WP isa (seeds r) s fun u => PPostB S s u seedsWrites ∧ Seeds R (x+r) 2 u := by
  simp only [seedsChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨c0,c1,k0,k1,k2⟩ := hc
  unfold seeds
  refine WP.seq (WP.mono (maskSeedAt_ok L c0 (by omega_using [hr]) (by omega_using [hx]) hR hk) fun a ⟨ha,h0⟩ => ?_)
  have La := L.post ha
  refine WP.mono (maskSeedAt_ok La c1 hr hx ((L.keepBytes ha k0).trans hR) ((L.keepW ha k1).trans hk)) fun u ⟨hu,h1⟩ =>
    ⟨PPostB.trans ha hu (seedWrites_kept _) (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
      fun j hj => ?_⟩
  rcases (by omega_using [hj] : j=0∨j=1) with rfl|rfl
  · exact (La.keepBytes hu k2).trans h0
  · exact h1

end VG.Proof.MlDsa.AArch64.Sign.Three

/-! ## The masks -/

namespace VG.Proof.MlDsa.AArch64.Sign.Three
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign hiding masks
open VG.Impl.MlDsa.AArch64.Sign.Three
open VG.Impl.MlDsa.AArch64.Call (Ptr sc seqR)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.Sha3 (bytesAt)

/-- The bytes of `n` masks from `x`, as SHAKE256 gives them. -/
def Raw (p : Params) (R : List Byte) (x n : Nat) (s : State) : Prop :=
  ∀j<n,bytesAt s.mem (pa s (sc (oR4 p+680*j))) (zLen p)=H (R++integerToBytes (x+j) 2) (zLen p)

def rawChk (p : Params) (ws : List (Ptr × Nat)) (n : Nat) : Bool :=
  (List.range n).all fun j => keepB (sgR p) (sgW p) ws (sc (oR4 p+680*j)) (zLen p)

theorem Raw.keep {p : Params} {R : List Byte} {x n S : Nat} {s u : State} {ws : List (Ptr × Nat)} (h : Raw p R x n s)
    (L : Lay S (sgR p) (sgW p) s) (hP : PPostB S s u ws) (hc : rawChk p ws n=true) : Raw p R x n u := fun j hj =>
  (L.keepBytes hP (List.all_eq_true.mp hc j (List.mem_range.mpr hj))).trans (h j hj)

theorem rawChk_le {p : Params} {ws : List (Ptr × Nat)} {m n : Nat} (hn : n≤m) (h : rawChk p ws m=true) :
    rawChk p ws n=true :=
  List.all_eq_true.mpr fun j hj => List.all_eq_true.mp h j
    (List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hn))

/-- What the masks of the streams need of the layout: mask `r` from stream `j` of `n`. -/
def unpackChk (p : Params) (j r : Nat) : Bool :=
  rwChk (sgR p) (sgW p) (sc (oR4 p+680*j)) (zLen p) (yP p r) 1024 && positiveIcmChk p [(yP p r,1024)] r &&
  positiveFinishChk p (r+1) r && rawChk p [(yP p r,1024)] 3 && rawChk p [(yhP p r,1024)] 3

theorem unpackChk_ok {p : Params} (hp : Ok3 p) : ∀r<p.ℓ,∀j<3,unpackChk p j r=true := by
  rcases hp with rfl|rfl|rfl <;> decide +kernel

/-- Mask `r` from the bytes of stream `j`, which keeps the bytes of all. -/
theorem unpack_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {σ s : State} {t j r x n : Nat}
    (hr : r<p.ℓ) (hj : j<n) (hn : n≤3) (e : x+j=p.ℓ*t+r) (h : PositiveICm p S σ t r s) (raw : Raw p (rppOf p σ) x n s) :
    WP isa (bitUnpackAt P (sc (oR4 p+680*j)) (zLen p) (p.γ₁-1) p.γ₁ (yP p r)) s fun u =>
      (PositiveICm p S σ t r u ∧ Fam u (yBase p) (r+1) (Yv p σ (p.ℓ*t))) ∧ Raw p (rppOf p σ) x n u := by
  have hc := unpackChk_ok hp r hr j (by omega_using [hj, hn])
  simp only [unpackChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨c1,c2,_,c4,_⟩ := hc
  have hb : (p.γ₁-1,p.γ₁)∈bitPackParams ∧ zLen p=32*bitlen (p.γ₁-1+p.γ₁) ∧ zLen p=32*(1+bitlen (p.γ₁-1)) := by
    rcases hp with rfl|rfl|rfl <;> decide
  refine WP.mono_syms (bupAt_ok hP h.l.st.lay hb.1 hb.2.1 c1) fun u ⟨hu,_,hq⟩ hy => ?_
  have H := h.step hu hy c2
  refine ⟨⟨H,H.y.snoc ?_⟩,raw.keep h.l.st.lay hu (rawChk_le hn c4)⟩
  show PolyIs _ _ _
  rw [hu.pa (pS_bases _)]
  rw [raw j hj,e,hb.2.2] at hq
  exact hq

theorem finish_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} {t r x n : Nat} (hr : r<p.ℓ) (hn : n≤3)
    (h : PositiveICm p S σ t r s) (hy : Fam s (yBase p) (r+1) (Yv p σ (p.ℓ*t))) (raw : Raw p (rppOf p σ) x n s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.maskFinish p r) s fun u =>
      PositiveICm p S σ t (r+1) u ∧ Raw p (rppOf p σ) x n u := by
  have hc := unpackChk_ok hp r hr 0 (by decide)
  simp only [unpackChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,c3,_,c5⟩ := hc
  refine CachedChecks.both (WP.mono (positiveFinish_ok (Nat.lt_succ_self r) c3 h hy) fun _ h => h.1) ?_
  simp only [positiveFinishChk,optimizedMaskChk,Bool.and_eq_true] at c3
  obtain ⟨⟨⟨⟨⟨⟨⟨ho,hi⟩,hw⟩,hd⟩,_⟩,_⟩,_⟩,_⟩ := c3
  exact WP.mono (positiveNttOutAt_layout h.l.st.lay ho hi hw hd
    ⟨h.l.k.d.roots.nttTableAt (h.l.st.lay.inW hw),h.l.k.d.roots.forward.readable⟩ (hy r (Nat.lt_succ_self r)).1)
    fun u ⟨hu,_⟩ => raw.keep h.l.st.lay hu (rawChk_le hn c5)

/-- The bytes SHAKE256 gives of `Bs`, from the states of the padded seed and zeros. -/
theorem third_bytes {m : Mem} {a : Addr} {Bs : List Byte} {d : Nat} (hd : d=18∨d=20) (h : Bs.length=66)
    (hb : MaskThree.Blocks m a 5 (VG.Proof.Sha3.absorbN 136 (seedMessage Bs))) : bytesAt m a (32*d)=H Bs (32*d) :=
  ResidentMask.stream_mask_bytes hd h fun i hi => by
    have := hb i hi
    rw [absorb_seed h hi] at this
    exact this

/-- What preparing seeds and permuting the states needs, when `r` masks are ready. -/
def tripleChk (p : Params) (r : Nat) : Bool :=
  seedsChk (sgR p) (sgW p) && positiveIcmChk p seedsWrites r && thirdChk (sgR p) (sgW p) &&
  positiveIcmChk p [(sc oMG,680)] r && positiveIcmChk p thirdWrites r &&
  keepB (sgR p) (sgW p) thirdWrites (sc (oMP+66*0)) 66 && keepB (sgR p) (sgW p) thirdWrites (sc (oMP+66*1)) 66 &&
  positiveIcmChk p (permuteWrites p) r && positiveSeedChk p r oMP r && positiveSeedChk p r (oMP+66) (r+1)

theorem tripleChk_ok {p : Params} (hp : Ok3 p) : ∀r≤p.ℓ,tripleChk p r=true := by
  intro r hr
  revert r
  have h : ∀r<p.ℓ+1,tripleChk p r=true := by rcases hp with rfl|rfl|rfl <;> decide +kernel
  exact fun r hr => h r (Nat.lt_succ_of_le hr)

theorem x_lt {p : Params} (hp : Ok3 p) {t x : Nat} (ht : t<814) (hx : x≤10) : p.ℓ*t+x<2^16 := by
  have hl : p.ℓ≤7 := by rcases hp with rfl|rfl|rfl <;> decide
  have := Nat.mul_le_mul hl (show t≤813 by omega_using [ht])
  omega_using [this, hx]

/-- The seeds of masks `r` and `r+1`. -/
theorem seedsR_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} {t r : Nat} (hr : r≤p.ℓ) (h : PositiveICm p S σ t r s) :
    WP isa (seeds r) s fun u => PositiveICm p S σ t r u ∧ Seeds (rppOf p σ) (p.ℓ*t+r) 2 u ∧ PPostB S s u seedsWrites := by
  have hc := tripleChk_ok hp r hr
  simp only [tripleChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨c1,c2,_⟩ := hc
  have hl : p.ℓ≤7 := by rcases hp with rfl|rfl|rfl <;> decide
  exact WP.mono_syms (seeds_ok h.l.st.lay c1 (by omega_using [hl, hr]) (x_lt hp h.l.t_lt (by omega_using [hl, hr])) h.l.k.rpp h.l.kap)
    fun u ⟨hu,hs⟩ hy => ⟨h.step hu hy c2,hs,hu⟩

theorem thirdSeedR_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} {t r x : Nat} (hr : r+2≤p.ℓ)
    (h : PositiveICm p S σ t r s) (hs : Seeds (rppOf p σ) x 2 s) :
    WP isa (thirdSeed (r+2)) s fun u => PositiveICm p S σ t r u ∧ Seeds (rppOf p σ) x 2 u ∧
      bytesAt u.mem (pa u (sc oMG)) 680=seedMessage (rppOf p σ++integerToBytes (p.ℓ*t+(r+2)) 2) := by
  have hc := tripleChk_ok hp r (by omega_using [hr])
  simp only [tripleChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,c3,_,c4,k0,k1,_⟩ := hc
  have hl : p.ℓ≤7 := by rcases hp with rfl|rfl|rfl <;> decide
  refine WP.mono_syms (thirdSeed_ok h.l.st.lay c3 (by omega_using [hl, hr]) (x_lt hp h.l.t_lt (by omega_using [hl, hr]))
    h.l.k.rpp h.l.kap) fun u ⟨hu,hm⟩ hy => ⟨h.step hu hy c4,fun j hj => ?_,hm⟩
  rcases (by omega_using [hj] : j=0∨j=1) with rfl|rfl
  · exact (h.l.st.lay.keepBytes hu k0).trans (hs 0 hj)
  · exact (h.l.st.lay.keepBytes hu k1).trans (hs 1 hj)

theorem permute3_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} {t r : Nat} (hr : r+2≤p.ℓ)
    (h : PositiveICm p S σ t r s) (hs : Seeds (rppOf p σ) (p.ℓ*t+r) 2 s)
    (hm : bytesAt s.mem (pa s (sc oMG)) 680=seedMessage (rppOf p σ++integerToBytes (p.ℓ*t+(r+2)) 2)) :
    WP isa (permute p) s fun u => PositiveICm p S σ t r u ∧ Raw p (rppOf p σ) (p.ℓ*t+r) 3 u := by
  have hc := tripleChk_ok hp r (by omega_using [hr])
  simp only [tripleChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,_,_,_,_,_,c,_⟩ := hc
  refine WP.mono_syms (permute_ok hp h.l.st.lay) fun u ⟨hu,h2,hb,_⟩ hy => ⟨h.step hu hy c,fun j hj => ?_⟩
  by_cases h3 : j<2
  · exact (h2 j h3).trans (congrArg (H · (zLen p)) (hs j h3))
  · have e : j=2 := by omega_using [hj, h3]
    subst e
    rw [hm] at hb
    have hz : ∃d,(d=18∨d=20) ∧ zLen p=32*d := by
      rcases hp with rfl|rfl|rfl
      exacts [⟨18,.inl rfl,by decide⟩,⟨20,.inr rfl,by decide⟩,⟨20,.inr rfl,by decide⟩]
    obtain ⟨d,hd,ez⟩ := hz
    have h66 : (rppOf p σ++integerToBytes (p.ℓ*t+(r+2)) 2).length=66 := by
      have := hs 0 (by decide)
      have hl : (rppOf p σ).length=64 := by rw [← h.l.k.rpp]; exact VG.Proof.Sha3.bytesAt_length _ _ _
      rw [List.length_append,hl]; simp [integerToBytes]
    rw [ez]
    exact third_bytes hd h66 hb

/-- The masks of the streams. -/
theorem unpacks_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {σ s : State} {t r n : Nat}
    (hr : r+n≤p.ℓ) (hn : n≤3) (h : PositiveICm p S σ t r s) (raw : Raw p (rppOf p σ) (p.ℓ*t+r) n s) :
    WP isa (seqR (fun j => unpack P p j (r+j)) 0 n) s (PositiveICm p S σ t (r+n)) := by
  have hw := seqR_ok (f := fun j => unpack P p j (r+j))
    (I := fun j s => PositiveICm p S σ t (r+j) s ∧ Raw p (rppOf p σ) (p.ℓ*t+r) n s) n 0
    (fun j _ hj u ⟨hu,hraw⟩ => ?_) s ⟨h,raw⟩
  · rw [Nat.zero_add] at hw
    exact WP.mono hw fun _ h => h.1
  · unfold unpack
    exact WP.seq (WP.mono (unpack_ok hP hp (by omega_using [hr, hj]) (by omega_using [hj]) hn (by rw [Nat.add_assoc]) hu hraw)
      fun v ⟨hv,hr'⟩ => finish_ok hp (by omega_using [hr, hj]) hn hv.1 hv.2 hr')

theorem triple_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {σ s : State} {t r : Nat}
    (hr : r+3≤p.ℓ) (h : PositiveICm p S σ t r s) : WP isa (triple P p r) s (PositiveICm p S σ t (r+3)) := by
  unfold triple
  refine WP.seq (WP.mono (seedsR_ok hp (by omega_using [hr]) h) fun a ⟨ha,sa,_⟩ => ?_)
  refine WP.seq (WP.mono (thirdSeedR_ok hp (by omega_using [hr]) ha sa) fun b ⟨hb,sb,mb⟩ => ?_)
  refine WP.seq (WP.mono (permute3_ok hp (by omega_using [hr]) hb sb mb) fun c ⟨hc,rc⟩ => ?_)
  exact unpacks_ok hP hp hr (Nat.le_refl _) hc rc

theorem masks_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {σ s : State} {t : Nat}
    (h : PositiveIL p S σ t s) (raw : Raw p (rppOf p σ) (p.ℓ*t) (carried p) s) :
    WP isa (masks P p) s (PositiveICm p S σ t p.ℓ) := by
  have hl : carried p+3*(p.ℓ/3)=p.ℓ := by unfold carried; omega_using []
  have hn : carried p≤3 := by unfold carried; omega_using []
  unfold masks
  refine WP.seq (WP.mono (Q := PositiveICm p S σ t (carried p)) ?_ fun a ha => ?_)
  · have := unpacks_ok hP hp (r := 0) (by omega_using [hl]) hn
      (⟨h,fun _ h => absurd h (Nat.not_lt_zero _),fun _ h => absurd h (Nat.not_lt_zero _)⟩ : PositiveICm p S σ t 0 s) raw
    simpa only [Nat.zero_add] using this
  · have := seqR_ok (f := fun g => triple P p (carried p+3*g)) (I := fun g => PositiveICm p S σ t (carried p+3*g)) (p.ℓ/3) 0
      (fun g _ hg u hu => triple_ok hP hp (by omega_using [hg, hl]) hu) a ha
    rw [Nat.zero_add,hl] at this
    exact this

end VG.Proof.MlDsa.AArch64.Sign.Three

/-! ## The commitment hash -/

namespace VG.Proof.MlDsa.AArch64.Sign.Three
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign hiding masks
open VG.Impl.MlDsa.AArch64.Sign.Three
open VG.Impl.MlDsa.AArch64.Call (Ptr sc seqR)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.Sha3 (bytesAt stateAt)
open VG.Proof.MlDsa.Sign (ctF)
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

/-- The message of the commitment hash is `64 + w1Len * k` bytes at `oMG`. -/
abbrev msgLen (p : Params) : Nat := 64+w1Len p*p.k

def muWrites : List (Ptr × Nat) := [(sc oMG,32),(sc (oMG+32),32)]

abbrev restIn (p : Params) : List Impl.MlKem.AArch64.Piece := [⟨.x28,oW1+616,p.k*w1Len p-616⟩]

abbrev restWrites (p : Params) : List (Ptr × Nat) := [(sc (oPS+400),200),(sc 200,640),(sc oCT,cLen p)]

def muChk (p : Params) : Bool :=
  inB (sgB p) (.x26,0) 32 && inB (sgW p) (sc oMG) 32 && sepB (sgR p) (sgW p) (.x26,0) 32 (sc oMG) 32 &&
  inB (sgB p) (.x26,32) 32 && inB (sgW p) (sc (oMG+32)) 32 && sepB (sgR p) (sgW p) (.x26,32) 32 (sc (oMG+32)) 32 &&
  keepB (sgR p) (sgW p) [(sc oMG,32)] (.x26,32) 32 && keepB (sgR p) (sgW p) [(sc (oMG+32),32)] (sc oMG) 32 &&
  icwChk p muWrites p.k && muWrites.all (fun w => inB (sgW p) w.1 w.2) && keepB (sgR p) (sgW p) muWrites (sc oW1) (w1Len p*p.k)

def threeHashChk (p : Params) : Bool :=
  seedsChk (sgR p) (sgW p) && icwChk p seedsWrites p.k && seedsWrites.all (fun w => inB (sgW p) w.1 w.2) &&
  keepB (sgR p) (sgW p) seedsWrites (sc oMG) (msgLen p) &&
  icwChk p (permuteWrites p) p.k && (permuteWrites p).all (fun w => inB (sgW p) w.1 w.2) &&
  keepB (sgR p) (sgW p) (permuteWrites p) (sc (oW1+616)) (p.k*w1Len p-616) &&
  hashChkAt (oPS+400) 200 (sgR p) (sgW p) (restIn p) ⟨.x28,oCT,cLen p⟩ &&
  icwChk p (restWrites p) p.k && (restWrites p).all (fun w => inB (sgW p) w.1 w.2) && rawChk p (restWrites p) 2

theorem muChk_ok {p : Params} (hp : Ok3 p) : muChk p=true := by rcases hp with rfl|rfl|rfl <;> decide +kernel

theorem threeHashChk_ok {p : Params} (hp : Ok3 p) : threeHashChk p=true := by rcases hp with rfl|rfl|rfl <;> decide +kernel

/-- `μ` in front of `w₁`. -/
theorem muCopy_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} {t : Nat} (h : PositiveICh p S σ t p.k s) :
    WP isa muCopy s fun u => PositiveICw p S σ t p.k u ∧
      bytesAt u.mem (pa u (sc oMG)) (msgLen p)=muOf σ++w1Enc p σ (p.ℓ*t) p.k := by
  have hc := muChk_ok hp
  simp only [muChk,Bool.and_eq_true,and_assoc,List.all_eq_true] at hc
  obtain ⟨r0,w0,s0,r1,w1,s1,k0,k1,ci,cw,kw⟩ := hc
  have L := h.c.masks.l.st.lay
  unfold muCopy
  refine WP.seq (WP.mono_syms (copyTo_ok L (by decide) (by decide) (by decide) r0 w0 s0) fun a ⟨ha,_,b0⟩ hya => ?_)
  refine WP.mono_syms (copyTo_ok (L.post ha) (by decide) (by decide) (by decide) r1 w1 s1) fun u ⟨hu,_,b1⟩ hyu => ?_
  have hau := PPostB.trans ha hu (ws := muWrites) (by simp [sc,keptRegs]) (by simp [muWrites]) (by simp [muWrites])
  refine ⟨h.c.step hau (hyu.trans hya) ci cw,?_⟩
  have m1 : bytesAt a.mem (pa a (.x26,32)) 32=bytesAt s.mem (pa s (.x26,32)) 32 := L.keepBytes ha k0
  have e26 : pa s (.x26,32)=pa s (.x26,0)+BitVec.ofNat 64 32 := by simp only [pa,BitVec.add_zero]
  have ew : pa u (sc (oMG+64))=pa u (sc oW1) := rfl
  rw [VG.Proof.MlKem.bytesAt_add,pa_sc_add,ew,L.keepBytes hau kw,h.w1]
  refine congrArg (·++_) ?_
  rw [show 64=32+32 from rfl,VG.Proof.MlKem.bytesAt_add,pa_sc_add,(L.post ha).keepBytes hu k1,ha.pa (by simp [keptRegs]),b0,
    hu.pa (by simp [keptRegs]),b1,m1,e26,← VG.Proof.MlKem.bytesAt_add]
  exact h.c.masks.l.st.mu

/-- The message of the commitment hash. -/
abbrev muW1 (p : Params) (σ : State) (t : Nat) : List Byte := muOf σ++w1Enc p σ (p.ℓ*t) p.k

/-- The message, and the seeds of the next attempt's first masks. -/
structure Ready (p : Params) (S : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  c : PositiveICw p S σ t p.k s
  msg : bytesAt s.mem (pa s (sc oMG)) (msgLen p)=muW1 p σ t
  seeds : Seeds (rppOf p σ) (p.ℓ*t+p.ℓ) 2 s

theorem hashSeeds_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} {t : Nat} (h : PositiveICw p S σ t p.k s)
    (hm : bytesAt s.mem (pa s (sc oMG)) (msgLen p)=muW1 p σ t) : WP isa (seeds p.ℓ) s (Ready p S σ t) := by
  have hc := threeHashChk_ok hp
  simp only [threeHashChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨c1,c2,c3,c4,_⟩ := hc
  have hl : p.ℓ≤7 := by rcases hp with rfl|rfl|rfl <;> decide
  have l := h.masks.l
  exact WP.mono_syms (seeds_ok l.st.lay c1 (by omega_using [hl]) (x_lt hp l.t_lt (by omega_using [hl])) l.k.rpp l.kap)
    fun u ⟨hu,hs⟩ hy => ⟨h.step hu hy c2 (List.all_eq_true.mp c3),(l.st.lay.keepBytes hu c4).trans hm,hs⟩

/-- The state of the first 680 bytes of the message, the rest of it, and the next attempt's first masks. -/
structure Absorbed (p : Params) (S : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  c : PositiveICw p S σ t p.k s
  raw : Raw p (rppOf p σ) (p.ℓ*t+p.ℓ) 2 s
  state : stateAt s.mem (pa s (sc (oPS+400)))=Spec.Sha3.absorb 136 ((muW1 p σ t).take 680)
  rest : bytesAt s.mem (pa s (sc (oW1+616))) (p.k*w1Len p-616)=(muW1 p σ t).drop 680

theorem hashPermute_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} {t : Nat} (h : Ready p S σ t s) :
    WP isa (permute p) s (Absorbed p S σ t) := by
  have hc := threeHashChk_ok hp
  simp only [threeHashChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,_,_,c5,c6,c7,_⟩ := hc
  have L := h.c.masks.l.st.lay
  have hl : 680≤msgLen p := by rcases hp with rfl|rfl|rfl <;> decide
  have hd : msgLen p-680=p.k*w1Len p-616 := by rcases hp with rfl|rfl|rfl <;> decide
  refine WP.mono_syms (permute_ok hp L) fun u ⟨hu,h2,_,h3⟩ hy =>
    ⟨h.c.step hu hy c5 (List.all_eq_true.mp c6),fun j hj => (h2 j hj).trans (congrArg (H · (zLen p)) (h.seeds j hj)),h3.trans ?_,
      (L.keepBytes hu c7).trans ?_⟩
  · rw [← h.msg,VG.Proof.MlKem.bytesAt_take _ _ hl]
  · rw [← h.msg,VG.Proof.MlKem.bytesAt_drop _ _ hl,hd,pa_sc_add]; rfl

theorem rest_ok {S : Nat} (h16 : 16≤S) {p : Params} (hp : Ok3 p) {σ s : State} {t : Nat} (h : Absorbed p S σ t s) :
    WP isa (rest keccak.callee p) s fun u => PositiveIC p S σ t u ∧ Raw p (rppOf p σ) (p.ℓ*t+p.ℓ) 2 u := by
  have hc := threeHashChk_ok hp
  simp only [threeHashChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,_,_,_,_,_,c8,c9,c10,c11⟩ := hc
  have L := h.c.masks.l.st.lay
  have hm : ((muW1 p σ t).take 680).length%136=0 := by
    have hl : 680≤(muW1 p σ t).length := by
      have e := congrArg List.length h.rest
      rw [VG.Proof.Sha3.bytesAt_length,List.length_drop] at e
      have : 152≤p.k*w1Len p-616 := by rcases hp with rfl|rfl|rfl <;> decide
      omega_using [e, this]
    rw [List.length_take,Nat.min_eq_left hl]
  refine WP.mono_syms (shakeFrom_ok h16 L.s64 L (by decide) (by decide) (by simp) c8 h.state hm)
    fun u ⟨hu,_,hb⟩ hy => ⟨⟨h.c.step hu hy c9 (List.all_eq_true.mp c10),?_⟩,h.raw.keep L hu c11⟩
  rw [hu.pa (by simp [keptRegs]),hb]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  show H ((muW1 p σ t).take 680++bytesAt s.mem (pa s (sc (oW1+616))) (p.k*w1Len p-616)) (cLen p)=_
  rw [h.rest,List.take_append_drop]
  simp only [CTv,ctF,w1Encode,List.flatMap_map]

theorem hash_ok {S : Nat} (h16 : 16≤S) {p : Params} (hp : Ok3 p) {σ s : State} {t : Nat} (h : PositiveICh p S σ t p.k s) :
    WP isa (Three.hash keccak.callee p) s fun u => PositiveIC p S σ t u ∧ Raw p (rppOf p σ) (p.ℓ*t+p.ℓ) 2 u := by
  unfold Three.hash
  refine WP.seq (WP.mono (muCopy_ok hp h) fun a ⟨ha,ma⟩ => ?_)
  exact WP.seq (WP.mono (hashSeeds_ok hp ha ma) fun b hb =>
    WP.seq (WP.mono (hashPermute_ok hp hb) fun c hc => rest_ok h16 hp hc))

/-- The first masks of an attempt, which the one before leaves: their bytes. -/
def carry {p : Params} (hp : Ok3 p) : Cached.Carry p where
  held σ t := Raw p (rppOf p σ) (p.ℓ*t) (carried p)
  kept σ t := fun {S s u ws} hw L hP h j hj => by
    have hk : ∀j<carried p,(CachedChecks.checkWrites p).all
        (keepB (sgR p) (sgW p) · (sc (oR4 p+680*j)) (zLen p))=true := by rcases hp with rfl|rfl|rfl <;> decide +kernel
    exact (L.keepBytes hP (CachedChecks.kept_at (C:=(sc (oR4 p+680*j),zLen p)) (hk j hj) hw)).trans (h j hj)
  congr hr h := by rw [← hr]; exact h

theorem commit_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p)
    {σ s : State} {t : Nat} (h : PositiveIL p S σ t s) (held : (carry hp).held σ t s) :
    WP isa (commit keccak.callee P p) s fun u => PositiveIC p S σ t u ∧ (carry hp).held σ (t+1) u := by
  have hn : carried p≤2 := by unfold carried; omega_using []
  unfold commit
  refine WP.seq (WP.mono (masks_ok hP hp h held) fun a ha => ?_)
  refine WP.seq (WP.mono (positiveRows_ok hp ha) fun b hb => ?_)
  refine WP.seq (WP.mono (positivePackRows_ok hP hp hb) fun c hc => ?_)
  refine WP.mono (hash_ok hP.s16 hp hc) fun u ⟨hu,hr⟩ => ⟨hu,fun j hj => ?_⟩
  rw [Nat.mul_succ]
  exact hr j (by omega_using [hj, hn])

theorem commit_correct {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p)
    (hd : 16*(commit keccak.callee P p).aarch64Depth≤S) :
    Cached.CommitCorrect (commit keccak.callee P p) p S (carry hp) := fun _ _ _ h roots held =>
  WP.mono (WP.pairedRoots (commit_ok hP hp h held) roots hd hP.s64) fun _ ⟨⟨hu,hm⟩,ru⟩ => ⟨hu,ru,hm⟩

end VG.Proof.MlDsa.AArch64.Sign.Three

/-! ## Timing -/

namespace VG.Proof.MlDsa.AArch64.Sign.Three
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign hiding masks
open VG.Impl.MlDsa.AArch64.Sign.Three
open VG.Impl.MlDsa.AArch64.Call (Ptr sc seqR)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.Sha3 (bytesAt stateAt)
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

abbrev baseT : AArch64.Taint.T := AArch64.Taint.ofRegs bases

/-- Three blocks, each of which the bases alone address. -/
abbrev blocks2 : VG.Taint.Hint AArch64.Taint.T := .seq baseT (.block []) (.block [])
abbrev blocks3 : VG.Taint.Hint AArch64.Taint.T := .seq baseT (.block []) blocks2

theorem seeds_taint : ∀r<8,(taint.check baseT (seeds r) (.seq baseT blocks3 blocks3)).isSome=true := by decide +kernel

theorem thirdSeed_taint : ∀r<10,(taint.check baseT (thirdSeed r)
    (.seq baseT (.block []) (.seq baseT blocks3 (.block [])))).isSome=true := by decide +kernel

theorem muCopy_taint : (taint.check baseT muCopy blocks2).isSome=true := by decide +kernel

theorem rest_taint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (Proof.Sha3.AArch64.Callers.sums c)) :
    ∀p : Params,Ok3 p → ∃h,(VectorTaint.taint.check (VectorTaint.ofRegs [.x23,.x25,.x26,.x27,.x28]) (rest c p) h).isSome=true := by
  intro p hp
  rcases hp with rfl|rfl|rfl <;> taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

/-- Code whose trace depends on the layout alone. -/
theorem lift_tr {p : Params} {S : Nat} {E I J : State → State → Prop} {c : Prog isa}
    (hi : ∀σ s,I σ s → St p S σ s) (hw : ∀σ s,I σ s → WP isa c s (J σ))
    (ht : RelCT isa (LRel S (sgR p) (sgW p)) c fun _ _ => True) : RelCT isa (RootRS p S E I) c (RootRS p S E J) :=
  liftRootR (fun σ s _ h => hw σ s h) (RelCT.mono ht (fun _ _ h => h.1.lrel hi) (fun _ _ h => h))

theorem seeds_tr {p : Params} {S r : Nat} (hr : r<8) : RelCT isa (LRel S (sgR p) (sgW p)) (seeds r) fun _ _ => True :=
  lrel_tr (fun _ _ h => h) (seeds_taint r hr)

theorem unpack_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {E : State → State → Prop} {t j r x n : Nat}
    (hr : r<p.ℓ) (hj : j<n) (hn : n≤3) (e : x+j=p.ℓ*t+r) :
    RelCT isa (RootRS p S E fun σ s => PositiveICm p S σ t r s ∧ Raw p (rppOf p σ) x n s) (unpack P p j r)
      (RootRS p S E fun σ s => PositiveICm p S σ t (r+1) s ∧ Raw p (rppOf p σ) x n s) := by
  have hc := unpackChk_ok hp r hr j (by omega_using [hj, hn])
  simp only [unpackChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨c1,_,c3,_⟩ := hc
  have hb : (p.γ₁-1,p.γ₁)∈bitPackParams ∧ zLen p=32*bitlen (p.γ₁-1+p.γ₁) := by rcases hp with rfl|rfl|rfl <;> decide
  unfold unpack
  refine RelCT.seq (lift_tr (fun _ _ h => h.1.l.st) (fun _ _ h => unpack_ok hP hp hr hj hn e h.1 h.2)
    (bupAt_tr hP hb.1 hb.2 c1)) ?_
  refine liftRootR (fun _ _ _ h => finish_ok hp hr hn h.1.1 h.1.2 h.2) ?_
  apply optimizedMaskFinish_tr (S := S) (by simp only [positiveFinishChk,Bool.and_eq_true] at c3; exact c3.1.1)
  intro x y h
  have L := h.1.lrel (fun _ _ h => h.1.1.l.st)
  obtain ⟨σ,τ,_,_,_,_,ix,iy⟩ := h.1
  exact ⟨⟨σ,ix.1.1.l.st,ix.1.1.l.k.d.roots⟩,⟨τ,iy.1.1.l.st,iy.1.1.l.k.d.roots⟩,
    (ix.1.2 r (Nat.lt_succ_self r)).1,(iy.1.2 r (Nat.lt_succ_self r)).1,L.regs .x28 (by decide),L.sp,h.2.1⟩

theorem unpacks_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {E : State → State → Prop} {t r n : Nat}
    (hr : r+n≤p.ℓ) (hn : n≤3) :
    RelCT isa (RootRS p S E fun σ s => PositiveICm p S σ t r s ∧ Raw p (rppOf p σ) (p.ℓ*t+r) n s)
      (seqR (fun j => unpack P p j (r+j)) 0 n) (RootRS p S E (PositiveICm p S · t (r+n))) := by
  refine RelCT.mono (seqR_tr (f := fun j => unpack P p j (r+j)) (Q := fun j => RootRS p S E fun σ s =>
    PositiveICm p S σ t (r+j) s ∧ Raw p (rppOf p σ) (p.ℓ*t+r) n s) n 0 fun j _ hj => ?_)
    (fun _ _ h => h) (fun _ _ h => by rw [Nat.zero_add] at h; exact h.mono fun _ _ h => h.1)
  exact unpack_tr hP hp (by omega_using [hr, hj]) (by omega_using [hj]) hn (by rw [Nat.add_assoc])

theorem triple_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {E : State → State → Prop} {t r : Nat}
    (hr : r+3≤p.ℓ) : RelCT isa (RootRS p S E (PositiveICm p S · t r)) (triple P p r) (RootRS p S E (PositiveICm p S · t (r+3))) := by
  have hl : p.ℓ≤7 := by rcases hp with rfl|rfl|rfl <;> decide
  unfold triple
  refine RelCT.seq (lift_tr (J := fun σ s => PositiveICm p S σ t r s ∧ Seeds (rppOf p σ) (p.ℓ*t+r) 2 s) (fun _ _ h => h.l.st)
    (fun _ _ h => WP.mono (seedsR_ok hp (by omega_using [hr]) h) fun _ h => ⟨h.1,h.2.1⟩) (seeds_tr (by omega_using [hr, hl]))) ?_
  refine RelCT.seq (lift_tr (fun _ _ h => h.1.l.st) (fun _ _ h => thirdSeedR_ok hp (by omega_using [hr]) h.1 h.2)
    (lrel_tr (fun _ _ h => h) (thirdSeed_taint _ (by omega_using [hr, hl])))) ?_
  refine RelCT.seq (lift_tr (fun _ _ h => h.1.l.st) (fun _ _ h => permute3_ok hp (by omega_using [hr]) h.1 h.2.1 h.2.2) (permute_tr hp)) ?_
  exact unpacks_tr hP hp hr (Nat.le_refl _)

theorem masks_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {E : State → State → Prop} {t : Nat} :
    RelCT isa (RootRS p S E fun σ s => PositiveIL p S σ t s ∧ (carry hp).held σ t s) (masks P p)
      (RootRS p S E (PositiveICm p S · t p.ℓ)) := by
  have hl : carried p+3*(p.ℓ/3)=p.ℓ := by unfold carried; omega_using []
  have hn : carried p≤3 := by unfold carried; omega_using []
  unfold masks
  refine RelCT.seq (R := RootRS p S E (PositiveICm p S · t (carried p))) ?_ ?_
  · have := unpacks_tr hP hp (r := 0) (n := carried p) (t := t) (E := E) (by omega_using [hl]) hn
    simp only [Nat.zero_add] at this
    exact RelCT.mono this (fun _ _ h => h.mono fun _ _ h =>
      ⟨⟨h.1,fun _ h => absurd h (Nat.not_lt_zero _),fun _ h => absurd h (Nat.not_lt_zero _)⟩,h.2⟩) (fun _ _ h => h)
  · have := seqR_tr (f := fun g => triple P p (carried p+3*g)) (Q := fun g => RootRS p S E (PositiveICm p S · t (carried p+3*g)))
      (p.ℓ/3) 0 fun g _ hg => triple_tr hP hp (by omega_using [hg, hl])
    rw [Nat.zero_add,hl] at this
    exact this

theorem hash_tr {S : Nat} (h16 : 16≤S) {p : Params} (hp : Ok3 p) {E : State → State → Prop} {t : Nat} :
    RelCT isa (RootRS p S E (PositiveICh p S · t p.k)) (Three.hash keccak.callee p) (RootRS p S E (PositiveIC p S · t)) := by
  have hl : p.ℓ≤7 := by rcases hp with rfl|rfl|rfl <;> decide
  unfold Three.hash
  refine RelCT.seq (lift_tr (fun _ _ h => h.c.masks.l.st) (fun _ _ h => muCopy_ok hp h) (lrel_tr (fun _ _ h => h) muCopy_taint)) ?_
  refine RelCT.seq (lift_tr (fun _ _ h => h.1.masks.l.st) (fun _ _ h => hashSeeds_ok hp h.1 h.2) (seeds_tr (by omega_using [hl]))) ?_
  refine RelCT.seq (lift_tr (fun _ _ h => h.c.masks.l.st) (fun _ _ h => hashPermute_ok hp h) (permute_tr hp)) ?_
  obtain ⟨_,hh⟩ := rest_taint keccak.callee keccak.callerSums p hp
  exact lift_tr (fun _ _ h => h.c.masks.l.st) (fun _ _ h => WP.mono (rest_ok h16 hp h) fun _ h => h.1)
    (vector_lrel_tr (fun _ _ h => h) hh)

theorem commit_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {E : State → State → Prop} {t : Nat} :
    RelCT isa (RootRS p S E fun σ s => PositiveIL p S σ t s ∧ (carry hp).held σ t s) (commit keccak.callee P p)
      (RootRS p S E (PositiveIC p S · t)) := by
  unfold commit
  exact RelCT.seq (masks_tr hP hp) (RelCT.seq (positiveRows_tr hp) (RelCT.seq (positivePackRows_tr hP hp) (hash_tr hP.s16 hp)))

end VG.Proof.MlDsa.AArch64.Sign.Three

/-! ## The loop -/

namespace VG.Proof.MlDsa.AArch64.Sign.Three
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign hiding masks
open VG.Impl.MlDsa.AArch64.Sign.Three
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.AArch64.Message
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

/-- The seeds of the first attempt's first masks. -/
def First (p : Params) (S : Nat) (σ s : State) : Prop := PositiveIL p S σ 0 s ∧ Seeds (rppOf p σ) (p.ℓ*0) 2 s

theorem first_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} (h : PositiveIL p S σ 0 s) :
    WP isa (seeds 0) s (First p S σ) :=
  WP.mono (seedsR_ok hp (Nat.zero_le _)
    (⟨h,fun _ h => absurd h (Nat.not_lt_zero _),fun _ h => absurd h (Nat.not_lt_zero _)⟩ : PositiveICm p S σ 0 0 s))
    fun _ h => ⟨h.1.l,h.2.1⟩

theorem held_ok {S : Nat} {p : Params} (hp : Ok3 p) {σ s : State} (h : First p S σ s) :
    WP isa (permute p) s fun u => PositiveIL p S σ 0 u ∧ (carry hp).held σ 0 u := by
  have hc := tripleChk_ok hp 0 (Nat.zero_le _)
  simp only [tripleChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,_,_,_,_,_,c,_⟩ := hc
  have hm : PositiveICm p S σ 0 0 s := ⟨h.1,fun _ h => absurd h (Nat.not_lt_zero _),fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hn : carried p≤2 := by unfold carried; omega_using []
  exact WP.mono_syms (permute_ok hp h.1.st.lay) fun u ⟨hu,h2,_⟩ hy => ⟨(hm.step hu hy c).l,fun j hj =>
    (h2 j (by omega_using [hj, hn])).trans (congrArg (H · (zLen p)) (h.2 j (by omega_using [hj, hn])))⟩

theorem entry_dle (p : Params) (r : Nat) : DLe 1 (.seq (seeds r) (permute p)) := by
  have h := DLe.of_fd (MaskThree.callee 16).fd (MaskThree.callee 16).nd
  exact DLe.seq (by unfold seeds maskSeedAt; dle_tac) (by unfold permute; dle_tac)

theorem entry_depth {S : Nat} (h : 16≤S) (p : Params) : 16*(Code.seq (seeds 0) (permute p)).aarch64Depth≤S := by
  have := (entry_dle p 0).le
  omega_using [this, h]

theorem signLoop_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p)
    (hd : 16*(commit keccak.callee P p).aarch64Depth≤S) {σ s : State} (h : PositiveIK p S σ s) (roots : PairedRoots S s) :
    WP isa (Three.signLoop keccak.callee P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) s
      fun u => PositiveXS p S σ u ∧ PairedRoots S u := by
  unfold Three.signLoop
  refine WP.seq (WP.mono (WP.pairedRoots (positiveLoopInit_ok (lChk_ok hp) h) roots (Nat.zero_le _) hP.s64) fun a ⟨ha,ra⟩ => ?_)
  refine WP.seq (WP.mono (WP.pairedRoots (WP.seq (WP.mono (first_ok hp ha) fun _ h => held_ok hp h)) ra (entry_depth hP.s16 p) hP.s64)
    fun b ⟨hb,rb⟩ => ?_)
  exact Cached.loop_ok hP hp (commit_correct hP hp hd) hb.1 rb hb.2

theorem signLoop_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) (h16 : 16≤S)
    (hcommit : 16*(commit keccak.callee P p).aarch64Depth≤S) (hball : 16*(ballAt P (cLen p) p.τ cP).aarch64Depth≤S) :
    RelCT isa (PairedRS p S (LeakEq p 0) (PositiveIK p S))
      (Three.signLoop keccak.callee P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) (PositiveOX p S) := by
  unfold Three.signLoop
  refine RelCT.seq (Cached.loopInit_tr hP hp) (RelCT.seq ?_
    (Cached.loop_tr hP hp h16 hcommit hball (commit_correct hP hp hcommit) fun t => commit_tr hP hp))
  refine liftPairedR (fun _ _ _ h roots => WP.pairedRoots (WP.seq (WP.mono (first_ok hp h) fun _ h => held_ok hp h)) roots (entry_depth hP.s16 p) hP.s64) ?_
  refine RelCT.mono (RelCT.seq (lift_tr (fun _ _ h => h.st) (fun _ _ h => first_ok hp h) (seeds_tr (by decide)))
    (lift_tr (J := fun _ _ => True) (fun _ _ h => h.1.st) (fun _ _ h => WP.mono (held_ok hp h) fun _ _ => trivial) (permute_tr hp)))
    (fun _ _ h => h.root) (fun _ _ _ => trivial)

theorem commit_dle {p : Params} (hp : Ok3 p) : DLe 1 (commit keccak.callee (primsWith keccak.callee) p) := by
  have C := prims_okWith (keccak := keccak)
  obtain ⟨ha,hpad,hs⟩ := keccak_dle keccak
  have hm := DLe.of_fd (MaskThree.callee 16).fd (MaskThree.callee 16).nd
  have hu := DLe.of_fd C.bitUnpack.fd C.bitUnpack.nd
  have hn : DLe 1 Impl.MlDsa.AArch64.Optimized.Ntt.outNtt := ⟨by decide +kernel,by lit_decide⟩
  have hd : DLe 1 (Impl.MlDsa.AArch64.Optimized.DotInverse.staticCode p.ℓ) := by
    rcases hp with rfl|rfl|rfl <;> exact ⟨by decide +kernel,by lit_decide⟩
  have hh : DLe 1 ((primsWith keccak.callee).highPack p.γ₂) := by
    rcases hp with rfl|rfl|rfl <;> (dsimp only [primsWith,Impl.MlDsa.AArch64.Optimized.HighPack.code]; dle_tac)
  unfold commit Three.masks Three.hash
  dle_tac

theorem signLoop_dle {p : Params} (hp : Ok3 p) : DLe 1 (Three.signLoop keccak.callee (primsWith keccak.callee) p
    (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) := by
  have hc := commit_dle (keccak := keccak) hp
  have hb := pairedBall_dle keccak p
  have hk := pairedChecks_dle p
  have he := entry_dle p 0
  unfold Three.signLoop Impl.MlDsa.AArch64.Sign.Cached.iter
  dle_tac

end VG.Proof.MlDsa.AArch64.Sign.Three
