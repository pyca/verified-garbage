module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejSegmentLayout
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Rej4
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejState
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.X3
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentBytes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejPro

/-! # The matrix sampler's rows: a polynomial, its bytes and its count for each stream -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Resident (permuted)
open VG.Proof.MlDsa.AArch64.Sample.Rej4 (F)
open VG.Proof.MlDsa.Sample
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR wordAddr pair_contains)
open VG.Spec.MlDsa (Zq)
open VG.Spec.Sha3 (stateAt)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR stateAt_frame)

def segmentWrites (σ : State) (k : Nat) : List Region :=
  [polyR (polyP σ k),⟨countP σ k,8⟩]

theorem segmentWrites_sub {v k : Nat} {σ : State} (hk : k<v) (hv : v≤4) :
    ∀r∈segmentWrites σ k,∃R∈[aR v σ,scrR σ],Region.Sub r R := by
  intro r hr
  simp only [segmentWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨aR v σ,by simp,poly_sub hk⟩
  · exact ⟨scrR σ,by simp,Offset.sub_base (scr σ) (by
      unfold Impl.MlDsa.AArch64.Optimized.ResidentRej.counts; omega_arith)⟩

theorem segmentWrites_save {v k : Nat} {σ : State} (hp : Pre v σ) (hk : k<v) :
    ∀r∈segmentWrites σ k,(saveR σ).Disjoint r := by
  intro r hr
  simp only [segmentWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact ((hp.a_scr.sub_left (poly_sub hk)).symm).sub_left
      (Offset.sub_base (scr σ) (by decide))
  · exact Offset.disjoint (scr σ) (d := 7968) (e := 7904+8*k) (n := 144) (k := 8)
      (by have:=hp.streams; omega_arith) (by decide) (by have:=hp.streams; omega_arith)

/-- The segment loop's pointers at stream `k`: its input (at offset `off`),
output and count slot. -/
def Ptrs (σ : State) (off k : Nat) (s : State) : Prop :=
  s.gpr .x24=bufP σ k+BitVec.ofNat 64 off ∧ s.gpr .x25=polyP σ k ∧ s.gpr .x26=countP σ k

theorem Ptrs.next {σ t : State} {off k : Nat}
    (h24 : t.gpr .x24=(bufP σ k+BitVec.ofNat 64 off)+BitVec.ofNat 64 1008)
    (h25 : t.gpr .x25=polyP σ k+BitVec.ofNat 64 1024)
    (h26 : t.gpr .x26=countP σ k+BitVec.ofNat 64 8) : Ptrs σ off (k+1) t := by
  refine ⟨?_,?_,?_⟩
  · rw [h24]
    change ((scr σ+BitVec.ofNat 64 (840+1008*k))+BitVec.ofNat 64 off)+BitVec.ofNat 64 1008=
      (scr σ+BitVec.ofNat 64 (840+1008*(k+1)))+BitVec.ofNat 64 off
    rw [Offset.add_add,Offset.add_add,Offset.add_add]
    exact congrArg (fun d => scr σ+BitVec.ofNat 64 d) (by omega_arith)
  · rw [h25]
    change (aP σ+BitVec.ofNat 64 (1024*k))+BitVec.ofNat 64 1024=aP σ+BitVec.ofNat 64 (1024*(k+1))
    rw [Offset.add_add]
    exact congrArg (fun d => aP σ+BitVec.ofNat 64 d) (by omega_arith)
  · rw [h26]
    change (scr σ+BitVec.ofNat 64 (Impl.MlDsa.AArch64.Optimized.ResidentRej.counts+8*k))+
      BitVec.ofNat 64 8=
      scr σ+BitVec.ofNat 64 (Impl.MlDsa.AArch64.Optimized.ResidentRej.counts+8*(k+1))
    rw [Offset.add_add]
    exact congrArg (fun d => scr σ+BitVec.ofNat 64 d) (by omega_arith)

theorem segmentEnv_ok {streams k off n : Nat} {σ s : State} {L : List Zq}
    (hp : Pre streams σ) (he : Env streams σ s) (hk : k<streams) (hptr : Ptrs σ off k s)
    (hn : off+3*n≤1008) (hmod : n%4=0) (hL : L.length≤256)
    (hc : (s.mem.readW (countP σ k) 64).toNat=256-L.length)
    (hs : Stored s.mem (polyP σ k) L) (variant : Nat) :
    WP isa (Impl.MlDsa.AArch64.Optimized.ResidentRej.segment variant n) s fun t =>
      Env streams σ t ∧ Frame (segmentWrites σ k) s.mem t.mem ∧
      (t.mem.readW (countP σ k) 64).toNat=
        256-(segmentResult s (bufP σ k+BitVec.ofNat 64 off) n L).length ∧
      Stored t.mem (polyP σ k) (segmentResult s (bufP σ k+BitVec.ofNat 64 off) n L) ∧
      Ptrs σ off (k+1) t ∧ t.gpr .x27=s.gpr .x27-BitVec.ofNat 64 1 := by
  have hcount : InRegions s.wr (countP σ k) 8 :=
    in_scr hp he.wr (by unfold Impl.MlDsa.AArch64.Optimized.ResidentRej.counts; have:=hp.streams; omega_arith)
  have hread : InRegions (s.rd++s.wr) (countP σ k) 8 := by
    obtain ⟨r,hr,hc⟩ := hcount
    exact ⟨r,List.mem_append.mpr (Or.inr hr),hc⟩
  have hl := segment_layout hp he hk hn
  rw [segment_input_eq he,segment_output_eq he] at hl
  refine WP.mono (segment_ok variant n (by omega_arith) hL hmod hptr.1 hptr.2.1 hptr.2.2
    hl hread hcount hc hs (by
      exact (hp.a_scr.sub_left (poly_sub hk)).sub_right
        (Offset.sub_base (scr σ) (by
          unfold Impl.MlDsa.AArch64.Optimized.ResidentRej.counts; have:=hp.streams; omega_arith))))
    fun t ⟨ht,h24,h25,h26,h27,hf,hc,hs⟩ => ?_
  refine ⟨he.frameStep hf (segmentWrites_sub hk (by have:=hp.streams; omega_arith))
    (segmentWrites_save hp hk) ht.rd ht.wr ht.sp ?_,hf,hc,hs,Ptrs.next h24 h25 h26,h27⟩
  intro r hr
  exact ht.get r (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide)

theorem segmentWrites_scratch {v k : Nat} {σ : State} {r : Region}
    (hp : Pre v σ) (hk : k<v) (hr : Region.Sub r (scrR σ))
    (hc : r.Disjoint ⟨countP σ k,8⟩) :
    ∀w∈segmentWrites σ k,r.Disjoint w := by
  intro w hw
  simp only [segmentWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact ((hp.a_scr.sub_left (poly_sub hk)).symm).sub_left hr
  · exact hc

theorem segmentWrites_other_poly {v k j : Nat} {σ : State}
    (hp : Pre v σ) (hk : k<v) (hj : j<v) (hne : j≠k) :
    ∀w∈segmentWrites σ k,(polyR (polyP σ j)).Disjoint w := by
  intro w hw
  simp only [segmentWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact Offset.disjoint (aP σ) (d := 1024*j) (e := 1024*k) (n := 1024) (k := 1024)
      (by omega_arith) (by have:=hp.streams; omega_arith) (by have:=hp.streams; omega_arith)
  · exact (hp.a_scr.sub_left (poly_sub hj)).sub_right
      (Offset.sub_base (scr σ) (by unfold Impl.MlDsa.AArch64.Optimized.ResidentRej.counts; have:=hp.streams; omega_arith))

theorem segment_count_keep {v k j : Nat} {σ s t : State}
    (hp : Pre v σ) (hk : k<v) (hj : j<v) (hne : j≠k)
    (hf : Frame (segmentWrites σ k) s.mem t.mem) :
    t.mem.readW (countP σ j) 64=s.mem.readW (countP σ j) 64 := by
  apply hf.readW (r := ⟨countP σ j,8⟩) (Region.contains_self _ _) _ (by decide)
  apply segmentWrites_scratch hp hk
  · exact Offset.sub_base (scr σ) (by unfold Impl.MlDsa.AArch64.Optimized.ResidentRej.counts; have:=hp.streams; omega_arith)
  · exact Offset.disjoint (scr σ) (d := 7904+8*j) (e := 7904+8*k) (n := 8) (k := 8)
      (by omega_arith) (by have:=hp.streams; omega_arith) (by have:=hp.streams; omega_arith)

theorem segment_stored_keep {v k j : Nat} {σ s t : State} {L : List Zq}
    (hp : Pre v σ) (hk : k<v) (hj : j<v) (hne : j≠k)
    (hf : Frame (segmentWrites σ k) s.mem t.mem) (hL : L.length≤256)
    (hs : Stored s.mem (polyP σ j) L) : Stored t.mem (polyP σ j) L :=
  stored_frame hf (segmentWrites_other_poly hp hk hj hne) hs hL

theorem segment_buffer_keep {v k j d : Nat} {σ s t : State}
    (hp : Pre v σ) (hk : k<v) (hj : j<v) (hd : d<1008)
    (hf : Frame (segmentWrites σ k) s.mem t.mem) :
    t.mem (bufP σ j+BitVec.ofNat 64 d)=s.mem (bufP σ j+BitVec.ofNat 64 d) := by
  apply hf
  intro r hr
  apply (segmentWrites_scratch hp hk (r := ⟨bufP σ j,1008⟩)
    (Offset.sub_base (scr σ) (by
      unfold Impl.MlDsa.AArch64.Sample.Rej4.oBuf; have:=hp.streams; omega_arith))
    (Offset.disjoint (scr σ) (d := 840+1008*j) (e := 7904+8*k) (n := 1008) (k := 8)
      (by have:=hp.streams; omega_arith) (by have:=hp.streams; omega_arith) (by have:=hp.streams; omega_arith)) r hr)
  exact Offset.contains_base (bufP σ j) (by omega_arith) (by omega_arith)

/-- Per-stream rejection state after a fixed public number of SHAKE blocks. -/
structure Rows (v blocks : Nat) (σ : State) (L : Nat → List Zq) (s : State) : Prop where
  env : Env v σ s
  blockBound : blocks≤6
  pairs : ∀p,2*p+1<v → PairAt s.mem (stateP σ p)
    (permuted (A0 σ (2*p)) blocks) (permuted (A0 σ (2*p+1)) blocks)
  third : stateAt s.mem (stateP σ 1)=permuted (A0 σ 2) blocks
  bytes : ∀k<v,∀j<168*blocks,s.mem (bufP σ k+BitVec.ofNat 64 j)=F σ k j
  length : ∀k<v,(L k).length≤256
  counts : ∀k<v,(s.mem.readW (countP σ k) 64).toNat=256-(L k).length
  stored : ∀k<v,Stored s.mem (polyP σ k) (L k)

def streamBytes (σ : State) (k off n : Nat) : List Byte :=
  (List.range n).map fun j => F σ k (off+j)

def rowResult (σ : State) (k off n : Nat) (L : List Zq) : List Zq :=
  rnFold L (streamBytes σ k off (3*n))

theorem segmentResult_rows {v blocks k off n : Nat} {σ s : State} {L : Nat → List Zq}
    (h : Rows v blocks σ L s) (hk : k<v) (hn : off+3*n≤168*blocks) :
    segmentResult s (bufP σ k+BitVec.ofNat 64 off) n (L k)=rowResult σ k off n (L k) := by
  unfold segmentResult rowResult
  congr 1
  unfold Spec.Sha3.bytesAt streamBytes
  apply List.map_congr_left
  intro j hj
  have hjn : j<3*n := List.mem_range.mp hj
  rw [Offset.add_add]
  exact h.bytes k hk (off+j) (by omega_arith)

theorem segment_pair_keep {v k p : Nat} {σ s t : State} {A B : Spec.Sha3.State}
    (hp : Pre v σ) (hk : k<v) (hpv : 2*p+1<v)
    (hf : Frame (segmentWrites σ k) s.mem t.mem)
    (hs : PairAt s.mem (stateP σ p) A B) : PairAt t.mem (stateP σ p) A B := by
  intro i hi
  rw [hf.read (pair_contains (stateP σ p) hi) (segmentWrites_scratch hp hk
    (Offset.sub_base (scr σ) (by have:=hp.streams; omega_arith))
    (Offset.disjoint (scr σ) (d := 400*p) (e := 7904+8*k) (n := 400) (k := 8)
      (by have:=hp.streams; omega_arith) (by have:=hp.streams; omega_arith) (by have:=hp.streams; omega_arith))) (by decide)]
  exact hs i hi

theorem segment_third_keep {v k : Nat} {σ s t : State}
    (hp : Pre v σ) (hk : k<v) (hf : Frame (segmentWrites σ k) s.mem t.mem) :
    stateAt t.mem (stateP σ 1)=stateAt s.mem (stateP σ 1) :=
  stateAt_frame hf (segmentWrites_scratch hp hk (Offset.sub_base (scr σ) (by decide))
    (Offset.disjoint (scr σ) (d := 400*1) (e := 7904+8*k) (n := 200) (k := 8)
      (by omega_arith) (by decide) (by have:=hp.streams; omega_arith)))

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
