module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejLoopState
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Rej4
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejBytes
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParse
import VerifiedGarbage.Proof.Sha3.AArch64.Sums


/-! ## MlDsa.AArch64.Optimized.ResidentRejState -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (oSave saved)

abbrev seedP := VG.Proof.MlDsa.AArch64.Sample.Rej4.seedP
abbrev aP := VG.Proof.MlDsa.AArch64.Sample.Rej4.aP
abbrev scr := VG.Proof.MlDsa.AArch64.Sample.Rej4.scr
abbrev at' := VG.Proof.MlDsa.AArch64.Sample.Rej4.at'
abbrev scrR := VG.Proof.MlDsa.AArch64.Sample.Rej4.scrR
abbrev lowR := VG.Proof.MlDsa.AArch64.Sample.Rej4.lowR
abbrev saveR := VG.Proof.MlDsa.AArch64.Sample.Rej4.saveR
abbrev vSaveR := VG.Proof.MlDsa.AArch64.Sample.Rej4.vSaveR
abbrev B := VG.Proof.MlDsa.AArch64.Sample.Rej4.B
abbrev A0 := VG.Proof.MlDsa.AArch64.Sample.Rej4.A0
abbrev stateP := VG.Proof.MlDsa.AArch64.Sample.Rej4.stateP
abbrev bufP := VG.Proof.MlDsa.AArch64.Sample.Rej4.bufP

def seedsR (v : Nat) (s : State) : Region := ⟨seedP s,34*v⟩
def aR (v : Nat) (s : State) : Region := ⟨aP s,1024*v⟩
def polyP (s : State) (k : Nat) : Addr := aP s+BitVec.ofNat 64 (1024*k)
def countP (s : State) (k : Nat) : Addr := at' s (Impl.MlDsa.AArch64.Optimized.ResidentRej.counts+8*k)

/-- The buffers of a sampler of two or three matrix streams. -/
structure Pre (v : Nat) (s : State) : Prop where
 streams : 2≤v ∧ v≤3
 rd : seedsR v s∈s.rd
 wr : s.wr=[aR v s,scrR s]
 seed_a : (seedsR v s).Disjoint (aR v s)
 seed_scr : (seedsR v s).Disjoint (scrR s)
 a_scr : (aR v s).Disjoint (scrR s)
 /-- The permutation's frame, below the stack pointer, apart from the buffers. -/
 sp48 : 48 ≤ s.sp.toNat
 stk_seed : (seedsR v s).Disjoint ⟨s.sp - 48, 48⟩
 stk_a : (aR v s).Disjoint ⟨s.sp - 48, 48⟩
 stk_scr : (scrR s).Disjoint ⟨s.sp - 48, 48⟩

/-- What the matrix and bounded samplers keep, with `κ` in `x20`. -/
structure EnvAt (κ : BitVec 64) (v : Nat) (σ s : State) : Prop where
 rd : s.rd=σ.rd
 wr : s.wr=σ.wr
 sp : s.sp=σ.sp
 x19 : s.gpr .x19=scr σ
 x20 : s.gpr .x20=κ
 x21 : s.gpr .x21=aP σ
 x28 : s.gpr .x28=σ.gpr .x28
 x30 : s.gpr .x30=σ.gpr .x30
 savedG : ∀i<9,s.mem.readW (at' σ (oSave+8*i)) 64=σ.gpr saved[i]!
 savedV : ∀i<8,s.mem.readW (at' σ (oSave+80+8*i)) 64=
   vdword (σ.v (Impl.Sha3.AArch64.Sha3.Vector.vreg (8+i))) 0
 frame : Frame [aR v σ,scrR σ,⟨σ.sp - 48, 48⟩] σ.mem s.mem

abbrev Env (v : Nat) (σ s : State) : Prop := EnvAt (seedP σ) v σ s

theorem in_scr {v : Nat} {σ s : State} (hp : Pre v σ) (hw : s.wr=σ.wr)
    {d n : Nat} (hd : d+n≤8192) : InRegions s.wr (at' σ d) n := by
  rw [hw,hp.wr]
  exact ⟨scrR σ,by simp,Offset.contains_base (scr σ) hd (by omega_using [hd])⟩

theorem in_scr_rd {v : Nat} {σ s : State} (hp : Pre v σ) (hw : s.wr=σ.wr)
    {d n : Nat} (hd : d+n≤8192) : InRegions (s.rd++s.wr) (at' σ d) n := by
  obtain ⟨r,hr,hc⟩ := in_scr hp hw hd
  exact ⟨r,List.mem_append.mpr (.inr hr),hc⟩

theorem in_seed {v : Nat} {σ s : State} (hp : Pre v σ) (hr : s.rd=σ.rd)
    {d n : Nat} (hd : d+n≤34*v) : InRegions (s.rd++s.wr) (seedP σ+BitVec.ofNat 64 d) n := by
  rw [hr]
  exact ⟨seedsR v σ,List.mem_append_left _ hp.rd,Offset.contains_base (seedP σ) hd (by have:=hp.streams; omega_using [hd, this])⟩

theorem EnvAt.frameStepK {κ : BitVec 64} {v : Nat} {σ s t : State} (he : EnvAt κ v σ s) {rs : List Region}
    (hf : Frame rs s.mem t.mem)
    (hsub : ∀r∈rs,∃R∈[aR v σ,scrR σ,⟨σ.sp - 48, 48⟩],Region.Sub r R)
    (hsave : ∀r∈rs,(saveR σ).Disjoint r)
    (hr : t.rd=s.rd) (hw : t.wr=s.wr) (hsp : t.sp=s.sp)
    (hg : ∀r∈[Reg.x19,.x20,.x21,.x28,.x30],t.gpr r=s.gpr r) : EnvAt κ v σ t := by
  refine ⟨hr.trans he.rd,hw.trans he.wr,hsp.trans he.sp,
    (hg .x19 (by simp)).trans he.x19,(hg .x20 (by simp)).trans he.x20,
    (hg .x21 (by simp)).trans he.x21,(hg .x28 (by simp)).trans he.x28,(hg .x30 (by simp)).trans he.x30,
    ?_,?_,he.frame.trans (hf.sub hsub)⟩
  · intro i hi
    rw [hf.readW (Offset.contains (scr σ) (d := oSave+8*i) (e := oSave) (n := 8) (k := 144)
      (by omega_using []) (by omega_using [hi]) (by decide)) hsave (by decide)]
    exact he.savedG i hi
  · intro i hi
    rw [hf.readW (Offset.contains (scr σ) (d := oSave+80+8*i) (e := oSave) (n := 8) (k := 144)
      (by omega_using []) (by omega_using [hi]) (by decide)) hsave (by decide)]
    exact he.savedV i hi

theorem EnvAt.frameStep {κ : BitVec 64} {v : Nat} {σ s t : State} (he : EnvAt κ v σ s) {rs : List Region}
    (hf : Frame rs s.mem t.mem)
    (hsub : ∀r∈rs,∃R∈[aR v σ,scrR σ],Region.Sub r R)
    (hsave : ∀r∈rs,(saveR σ).Disjoint r)
    (hr : t.rd=s.rd) (hw : t.wr=s.wr) (hsp : t.sp=s.sp)
    (hg : ∀r∈[Reg.x19,.x20,.x21,.x28,.x30],t.gpr r=s.gpr r) : EnvAt κ v σ t :=
  he.frameStepK hf (fun r hm => by
    obtain ⟨R,hR,hs⟩ := hsub r hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
    refine ⟨R,?_,hs⟩
    rcases hR with rfl | rfl <;> simp) hsave hr hw hsp hg

theorem EnvAt.lowStep {κ : BitVec 64} {v : Nat} {σ s t : State} (he : EnvAt κ v σ s) {rs : List Region}
    (hf : Frame rs s.mem t.mem) (hsub : ∀r∈rs,Region.Sub r (lowR σ))
    (hr : t.rd=s.rd) (hw : t.wr=s.wr) (hsp : t.sp=s.sp)
    (hg : ∀r∈[Reg.x19,.x20,.x21,.x28,.x30],t.gpr r=s.gpr r) : EnvAt κ v σ t :=
  he.frameStep hf (fun r hm => ⟨scrR σ,by simp,fun x hx =>
    (Region.sub_prefix (by decide : oSave≤8192)) x (hsub r hm x hx)⟩)
    (fun r hm => (VG.Proof.MlDsa.AArch64.Sample.Rej4.low_save σ).sub_right (hsub r hm))
    hr hw hsp hg

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ### `MlDsa.AArch64.Optimized.ResidentRejSegment`, which this module and modules that import it used -/

section

/-! ## From `ResidentRejSetup.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (movQ_ok)
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def segmentInput (s : State) (k off : Nat) : Addr := s.gpr .x19+BitVec.ofNat 64 (840+1008*k+off)
def segmentOutput (s : State) (k : Nat) : Addr := s.gpr .x21+BitVec.ofNat 64 (1024*k)

/-- Segment setup recovers the existing accepted-prefix length from its
count slot and points to the next unfilled coefficient. -/
theorem setup_ok (n : Nat) (hn : n<65536) {s : State} {b p c : Addr} {L : List Zq}
    (hL : L.length≤256) (h24 : s.gpr .x24=b) (h25 : s.gpr .x25=p) (h26 : s.gpr .x26=c)
    (hr : InRegions (s.rd++s.wr) c 8) (hc : (s.mem.readW c 64).toNat=256-L.length) :
    WP isa (.block (setup n)) s fun t =>
      Only [.x2,.x3,.x4,.x5,.x6,.x9,.x10] s t ∧
      t.gpr .x2=b ∧ t.gpr .x3=coeffAddr p L.length ∧
      (t.gpr .x4).toNat=256-L.length ∧ (t.gpr .x5).toNat=n ∧
      (t.gpr .x9).toNat=q := by
  unfold setup
  refine wp_mov fun a ha ea => wp_mov fun b' hb eb =>
    wp_ldrx (a := c) (by decide)
      (by rw [hb.get .x26,ha.get .x26,h26]; exact BitVec.add_zero _)
      (by rw [hb.rd,ha.rd,hb.wr,ha.wr]; exact hr)
      fun d hd ed => wp_movz fun e he ee => wp_sub fun f hf ef =>
      wp_lsl (by decide) fun g hg eg => wp_add fun h hh eh =>
      wp_movz fun i hi ei => movQ_ok fun j hj ej => wp_movz fun t ht _ => wp_nil ?_
  have hcount : (d.gpr .x4).toNat=256-L.length := by
    rw [ed,hb.mem,ha.mem]
    exact hc
  have he6 : e.gpr .x6=256 := by rw [ee]; rfl
  have hf6 : (f.gpr .x6).toNat=L.length := by
    rw [ef,toNat_sub_n (by rw [he6,he.get .x4,hcount]; change 256-L.length≤256; omega_using []),he6,
      he.get .x4,hcount]
    change 256-(256-L.length)=L.length
    omega_using [hL]
  have hg6 : g.gpr .x6=BitVec.ofNat 64 (4*L.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [eg,toNat_lsl_n (by rw [hf6]; omega_using [hL]),hf6,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega_using [hL])]
    omega_using []
  refine ⟨(((((((((ha.trans hb).trans hd).trans he).trans hf).trans hg).trans hh).trans hi).trans hj).trans ht).mono (by decide),?_,?_,?_,?_,?_⟩
  · rw [ht.get .x2,hj.get .x2,hi.get .x2,hh.get .x2,hg.get .x2,hf.get .x2,
      he.get .x2,hd.get .x2,hb.get .x2,ea,h24]
  · rw [ht.get .x3,hj.get .x3,hi.get .x3,eh,hg.get .x3,hf.get .x3,he.get .x3,
      hd.get .x3,eb,ha.get .x25,h25,hg6]
  · rw [ht.get .x4,hj.get .x4,hi.get .x4,hh.get .x4,hg.get .x4,hf.get .x4,he.get .x4]
    exact hcount
  · rw [ht.get .x5,hj.get .x5,ei]
    simp only [BitVec.toNat_setWidth,BitVec.natCast_eq_ofNat,BitVec.toNat_ofNat]
    omega_using [hn]
  · rw [ht.get .x9]; exact ej

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejSegment.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def segmentResult (s : State) (b : Addr) (n : Nat) (L : List Zq) : List Zq :=
 rnFold L (bytesAt s.mem b (3*n))

/-- A complete segment updates only its coefficient array and remaining
count slot; its output is the shared rejection fold of exactly its bytes.
It leaves x24, x25 and x26 at the next stream's segment and counts x27 down. -/
theorem segment_ok (v n : Nat) (hn : n<65536) {s : State} {b p c : Addr} {L : List Zq}
    (hL : L.length≤256) (hmod : n%4=0)
    (h24 : s.gpr .x24=b) (h25 : s.gpr .x25=p) (h26 : s.gpr .x26=c)
    (hl : StreamLayout s b p n)
    (hr : InRegions (s.rd++s.wr) c 8) (hw : InRegions s.wr c 8)
    (hc : (s.mem.readW c 64).toNat=256-L.length)
    (hst : Stored s.mem p L) (hsep : (polyR p).Disjoint ⟨c,8⟩) :
    WP isa (segment v n) s fun t =>
      Keep (parseCallRegs++([.x24,.x25,.x26,.x27] : List Reg)) s t ∧
      t.gpr .x24=b+BitVec.ofNat 64 1008 ∧ t.gpr .x25=p+BitVec.ofNat 64 1024 ∧
      t.gpr .x26=c+BitVec.ofNat 64 8 ∧ t.gpr .x27=s.gpr .x27-BitVec.ofNat 64 1 ∧
      Frame [polyR p,⟨c,8⟩] s.mem t.mem ∧
      (t.mem.readW c 64).toNat=256-(segmentResult s b n L).length ∧
      Stored t.mem p (segmentResult s b n L) := by
  refine WP.seq (WP.mono (setup_ok n hn hL h24 h25 h26 hr hc) fun a ⟨ha,h2,h3,h4,h5,h9⟩ => ?_)
  have hla : StreamLayout a b p n := by
    refine ⟨hl.bound,?_,?_,?_,?_,hl.disjoint⟩
    · intro j hj; rw [ha.rd,ha.wr]; exact hl.read16 j hj
    · intro j hj; rw [ha.rd,ha.wr]; exact hl.read4 j hj
    · intro j hj; rw [ha.wr]; exact hl.write4 j hj
    · intro j hj; rw [ha.wr]; exact hl.write16 j hj
  refine WP.seq (WP.mono (parseCall_ok v hla hmod hL h2 h3 h4 h5 h9
    (by rw [ha.mem]; exact hst)) fun d ⟨hd,hf,_,hcount,hstored⟩ => ?_)
  rw [ha.mem,candidateBytes_eq_bytesAt] at hcount hstored
  change (d.gpr .x4).toNat=256-(segmentResult s b n L).length at hcount
  change Stored d.mem p (segmentResult s b n L) at hstored
  unfold segmentNext
  refine wp_strx (a := c) (by decide)
    (by rw [hd.get .x26,ha.get .x26,h26]; exact BitVec.add_zero _)
    (by rw [hd.wr,ha.wr]; exact hw) fun e he => wp_addImm (by decide) fun f hf2 ef =>
    wp_addImm (by decide) fun g hg eg => wp_addImm (by decide) fun h hh eh =>
    wp_subImm (by decide) fun t ht et => wp_nil ?_
  have hs : Frame [⟨c,8⟩] d.mem t.mem := by
    rw [ht.mem,hh.mem,hg.mem,hf2.mem,he.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Region.contains_self _ _)
  have hm : t.mem=d.mem.writeW c (d.gpr .x4) := by rw [ht.mem,hh.mem,hg.mem,hf2.mem,he.mem]
  refine ⟨((((((ha.keep.trans hd).trans he.keep).trans hf2.keep).trans hg.keep).trans
    hh.keep).trans ht.keep).mono (by decide),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ht.get .x24,hh.get .x24,hg.get .x24,ef,he.gpr,hd.get .x24,ha.get .x24,h24]
  · rw [ht.get .x25,hh.get .x25,eg,hf2.get .x25,he.gpr,hd.get .x25,ha.get .x25,h25]
  · rw [ht.get .x26,eh,hg.get .x26,hf2.get .x26,he.gpr,hd.get .x26,ha.get .x26,h26]
  · rw [et,hh.get .x27,hg.get .x27,hf2.get .x27,he.gpr,hd.get .x27,ha.get .x27]
  · have hfirst : Frame [polyR p,⟨c,8⟩] s.mem d.mem := by
      rw [←ha.mem]
      exact hf.mono (by simp)
    exact hfirst.trans (hs.mono (by simp))
  · rw [hm,Mem.readW_writeW_self64]
    exact hcount
  · exact stored_frame hs (by intro r hr; rw [List.mem_singleton.mp hr]; exact hsep)
      hstored (rnFold_length_le hL _)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample

/-- A stream's coefficient output occupies exactly its share of the public output array. -/
theorem poly_sub {v k : Nat} {σ : State} (hk : k<v) :
    Region.Sub (polyR (polyP σ k)) (aR v σ) :=
  Offset.sub_base (aP σ) (by omega_using [hk])

theorem segment_input_eq {v : Nat} {σ s : State} (he : Env v σ s) (k off : Nat) :
    segmentInput s k off=bufP σ k+BitVec.ofNat 64 off := by
  unfold segmentInput
  rw [he.x19]
  change scr σ+BitVec.ofNat 64 (840+1008*k+off)=
    (scr σ+BitVec.ofNat 64 (840+1008*k))+BitVec.ofNat 64 off
  rw [Offset.add_add]

theorem segment_output_eq {v : Nat} {σ s : State} (he : Env v σ s) (k : Nat) :
    segmentOutput s k=polyP σ k := by unfold segmentOutput; rw [he.x21]; rfl

theorem segment_layout {v k off n : Nat} {σ s : State} (hp : Pre v σ) (he : Env v σ s)
    (hk : k<v) (hn : off+3*n≤1008) :
    StreamLayout s (segmentInput s k off) (segmentOutput s k) n := by
  have hk4 : k<4 := by have:=hp.streams; omega_using [hk, this]
  rw [segment_input_eq he,segment_output_eq he]
  refine ⟨by omega_using [hn],?_,?_,?_,?_,?_⟩
  · intro j hj
    change InRegions (s.rd++s.wr)
      (((scr σ+BitVec.ofNat 64 (840+1008*k))+BitVec.ofNat 64 off)+BitVec.ofNat 64 j) 16
    rw [Offset.add_add,Offset.add_add]
    exact in_scr_rd hp he.wr (by omega_using [hn, hk4, hj])
  · intro j hj
    change InRegions (s.rd++s.wr)
      (((scr σ+BitVec.ofNat 64 (840+1008*k))+BitVec.ofNat 64 off)+BitVec.ofNat 64 (3*j)) 4
    rw [Offset.add_add,Offset.add_add]
    exact in_scr_rd hp he.wr (by omega_using [hn, hk4, hj])
  · intro i hi
    rw [he.wr,hp.wr]
    refine ⟨aR v σ,by simp,?_⟩
    change (aR v σ).Contains ((aP σ+BitVec.ofNat 64 (1024*k))+BitVec.ofNat 64 (4*i)) 4
    rw [Offset.add_add]
    exact Offset.contains_base (aP σ) (by omega_using [hk, hi]) (by have:=hp.streams; omega_using [hk4, hi])
  · intro i hi
    rw [he.wr,hp.wr]
    refine ⟨aR v σ,by simp,?_⟩
    change (aR v σ).Contains ((aP σ+BitVec.ofNat 64 (1024*k))+BitVec.ofNat 64 (4*i)) 16
    rw [Offset.add_add]
    exact Offset.contains_base (aP σ) (by omega_using [hk, hi]) (by have:=hp.streams; omega_using [hk4, hi])
  · apply (hp.a_scr.sub_left (poly_sub hk)).symm.sub_left
    change Region.Sub ⟨(scr σ+BitVec.ofNat 64 (840+1008*k))+BitVec.ofNat 64 off,3*n+4⟩ (scrR σ)
    rw [Offset.add_add]
    exact Offset.sub_base (scr σ) (by omega_using [hn, hk4])

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
