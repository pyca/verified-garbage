module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejFourStep
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejLoopState
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttLoop
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejAdvance
import VerifiedGarbage.Proof.Sha3.AArch64.Sums

/-! ## MlDsa.AArch64.Optimized.ResidentRejAccept -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Sample
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej
open VG.Proof.MlKem.AArch64

/-- The scalar tail uses a single unaligned word load; masking discards the
extra fourth byte. The input region explicitly grants that byte as well. -/
theorem scalarChunk_ok {s : State}
    (hr : InRegions (s.rd++s.wr) (s.gpr .x2) 4) :
    WP isa (.block scalarChunk) s fun t =>
      Only [.x11,.x2,.x5] s t ∧ t.gpr .x2=s.gpr .x2+3 ∧
      t.gpr .x5=s.gpr .x5-1 ∧
      t.gpr .x11=(s.mem.readW (s.gpr .x2) 32).setWidth 64 &&& s.gpr .x10 := by
  refine wp_ldrw (a := s.gpr .x2) (by decide) (ptr_zero _) hr fun a ha ea =>
    wp_and fun b hb eb => wp_addImm (by decide) fun c hc ec =>
    wp_subImm (by decide) fun t ht et => wp_nil ?_
  refine ⟨(((ha.trans hb).trans hc).trans ht).mono (by decide),?_,?_,?_⟩
  · rw [ht.get .x2,ec,hb.get .x2,ha.get .x2]; rfl
  · rw [et,hc.get .x5,hb.get .x5,ha.get .x5]; rfl
  · rw [ht.get .x11,hc.get .x11,eb,ea,ha.get .x10]

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## MlDsa.AArch64.Optimized.ResidentRejScalarStep -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (acc accept_ok)
open VG.Spec.MlDsa (Zq q)
open VG.Impl.MlDsa.AArch64.Sample
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

/-- One scalar tail iteration has the same accepted-prefix semantics as
one candidate of either vector path. -/
theorem scalarStep_ok {s : State} {p : Addr} {L : List Zq}
    (hr : InRegions (s.rd++s.wr) (s.gpr .x2) 4)
    (h10 : s.gpr .x10=0x7fffff)
    (h9 : (s.gpr .x9).toNat=q)
    (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length) (hL : L.length<256)
    (hst : Stored s.mem p L) (hw : InRegions s.wr (s.gpr .x3) 4) :
    WP isa (.block (scalarChunk++rnAccept++([.mul .x .x16 .x4 .x5] : List Instr))) s fun t =>
      Keep [.x11,.x2,.x5,.x3,.x4,.x13,.x14,.x15,.x16] s t ∧
      t.v=s.v ∧ Frame [polyR p] s.mem t.mem ∧
      t.gpr .x2=s.gpr .x2+3 ∧ t.gpr .x5=s.gpr .x5-1 ∧
      t.gpr .x3=coeffAddr p (acc L (candidate s.mem (s.gpr .x2))).length ∧
      (t.gpr .x4).toNat=256-(acc L (candidate s.mem (s.gpr .x2))).length ∧
      t.gpr .x16=t.gpr .x4*t.gpr .x5 ∧
      Stored t.mem p (acc L (candidate s.mem (s.gpr .x2))) := by
  refine WP.mono (WP.keepV (Q := fun t =>
    Keep [.x11,.x2,.x5,.x3,.x4,.x13,.x14,.x15,.x16] s t ∧
    Frame [polyR p] s.mem t.mem ∧
    t.gpr .x2=s.gpr .x2+3 ∧ t.gpr .x5=s.gpr .x5-1 ∧
    t.gpr .x3=coeffAddr p (acc L (candidate s.mem (s.gpr .x2))).length ∧
    (t.gpr .x4).toNat=256-(acc L (candidate s.mem (s.gpr .x2))).length ∧
    t.gpr .x16=t.gpr .x4*t.gpr .x5 ∧
    Stored t.mem p (acc L (candidate s.mem (s.gpr .x2)))) (by decide) ?_)
    (fun t ⟨⟨hk,hf,h2,h5,h3',h4',h16,hs⟩,hv⟩ => ⟨hk,hv,hf,h2,h5,h3',h4',h16,hs⟩)
  rw [WP.block_append_iff,WP.block_append_iff]
  refine WP.mono (scalarChunk_ok hr) fun a ⟨ha,h2,h5,h11⟩ => ?_
  have hz : (a.gpr .x11).toNat=candidate s.mem (s.gpr .x2) := by
    rw [h11,h10]
    exact scalar_candidate _ _
  refine WP.mono (accept_ok (aP := p) (L := L) hz (candidate_bound _ _)
    (by rw [ha.get .x9]; exact h9) (by rw [ha.get .x3]; exact h3)
    (by rw [ha.get .x4]; exact h4) hL (by rw [ha.mem]; exact hst)
    (by rw [ha.wr,←h3]; exact hw)) fun b ⟨hb,hf,hp,hc,hs⟩ => ?_
  refine wp_mul fun t ht et => wp_nil ?_
  refine ⟨((ha.keep.trans hb).trans ht.keep).mono (by decide),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ht.mem,←ha.mem]; exact hf
  · rw [ht.get .x2,hb.get .x2]; exact h2
  · rw [ht.get .x5,hb.get .x5]; exact h5
  · rw [ht.get .x3]; exact hp
  · rw [ht.get .x4]; exact hc
  · rw [et,ht.get .x4,ht.get .x5]
  · rw [ht.mem]; exact hs

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (acc)
open VG.Spec.MlDsa (Zq)
open VG.Impl.MlDsa.AArch64.Sample
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

theorem candidateFold_one (m : Mem) (p : Addr) (L : List Zq) :
    candidateFold m p 1 L=acc L (candidate m p) := by
  change acc L (candidate m (p+BitVec.ofNat 64 0))=_
  rw [show p+BitVec.ofNat 64 0=p by bv_omega]

theorem scalarLoopStep_ok {s₀ s : State} {b p : Addr} {n d : Nat} {L : List Zq}
    (hl : StreamLayout s₀ b p n) (h : ParseInv s₀ b p n L d s)
    (hd : d<n) (hc : (parsed s₀ b L d).length<256) :
    WP isa (.block (scalarChunk++rnAccept++([.mul .x .x16 .x4 .x5] : List Instr))) s fun t =>
      ParseInv s₀ b p n L (d+1) t ∧ t.gpr .x16=t.gpr .x4*t.gpr .x5 := by
  refine WP.mono (scalarStep_ok
    (by rw [h.keep.rd,h.keep.wr,h.x2]; exact hl.read4 d hd)
    h.mask h.constants.qreg h.x3 h.x4 hc h.stored
    (by rw [h.keep.wr,h.x3]; exact hl.write4 _ hc))
    fun t ⟨ht,hvec,hf,h2,h5,h3,h4,hguard,hst⟩ => ?_
  have he := h.batch hl (by omega_using [hd] : d+1≤n) (by omega_using [hc] : (parsed s₀ b L d).length+1≤256)
  rw [candidateFold_one] at he
  rw [he] at h3 h4 hst
  refine ⟨⟨(h.keep.trans ht).mono (by decide),h.frame.trans hf,
    h.constants.of_keep ht (by decide) (by decide) hvec,by omega_using [hd],?_,h3,h4,?_,?_,?_,hst⟩,hguard⟩
  · rw [h2,h.x2]
    change b+BitVec.ofNat 64 (3*d)+BitVec.ofNat 64 3=_
    rw [Offset.add_add,show 3*d+3=3*(d+1) by omega_using []]
  · rw [h5,toNat_sub_n (by rw [h.x5]; simp; omega_using [hd]),h.x5,show (1 : BitVec 64).toNat=1 from rfl]
    omega_using []
  · rw [ht.get .x10]; exact h.mask
  · rw [ht.get .x0]; exact h.zero

private theorem mulGuard_eval {s : State}
    (ha : (s.gpr .x4).toNat≤256) (hb : (s.gpr .x5).toNat≤336)
    (hg : s.gpr .x16=s.gpr .x4*s.gpr .x5) :
    isa.eval (.nonzero .x .x16) s=
      some (decide ((s.gpr .x4).toNat≠0 ∧ (s.gpr .x5).toNat≠0)) := by
  have ht : (s.gpr .x16).toNat=(s.gpr .x4).toNat*(s.gpr .x5).toNat := by
    rw [hg,BitVec.toNat_mul,Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)
  have hz : s.gpr .x16=0 ↔ (s.gpr .x4).toNat=0 ∨ (s.gpr .x5).toNat=0 := by
    constructor
    · intro h
      have he := congrArg BitVec.toNat h
      rw [ht] at he
      exact Nat.mul_eq_zero.mp he
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [ht]
      exact Nat.mul_eq_zero.mpr h
  rw [eval_nonzero]
  by_cases h : s.gpr .x16=0
  · rw [h,decide_eq_false (by have:=hz.mp h; omega_using [this])]
    rfl
  · rw [show (s.gpr .x16 != 0)=true from bne_iff_ne.mpr h,
      decide_eq_true (by by_contra hn; apply h; exact hz.mpr (by omega_using [hn]))]

/-- The scalar remainder stops on exactly the original completion or input
exhaustion conditions. -/
theorem scalarLoop_ok {s₀ s : State} {b p : Addr} {n d : Nat} {L : List Zq}
    (hl : StreamLayout s₀ b p n) (h : ParseInv s₀ b p n L d s)
    (hL : L.length≤256) (hd : d<n) (hc : (parsed s₀ b L d).length<256) :
    WP isa scalarLoop s fun t =>
      ∃d',ParseInv s₀ b p n L d' t ∧ d≤d' ∧
        (d'=n ∨ (parsed s₀ b L d').length=256) := by
  refine WP.loop (M := isa)
    (fun rank t => ∃j,rank=n-j ∧ ParseInv s₀ b p n L j t ∧ d≤j ∧
      j<n ∧ (parsed s₀ b L j).length<256) ?_
    (n-d) s ⟨d,rfl,h,Nat.le_refl _,hd,hc⟩
  rintro rank t ⟨j,rfl,ht,hdj,hj,hc⟩
  refine WP.mono (scalarLoopStep_ok hl ht hj hc) fun u ⟨hu,hflag⟩ => ?_
  have hb : (parsed s₀ b L (j+1)).length≤256 := rnFold_length_le hL _
  have he := mulGuard_eval (by rw [hu.x4]; omega_using []) (by rw [hu.x5]; have:=hl.bound; omega_using [this]) hflag
  rw [hu.x4,hu.x5] at he
  by_cases hp : j+1<n ∧ (parsed s₀ b L (j+1)).length<256
  · exact .inr ⟨by rw [he,decide_eq_true (by omega_using [hp])],n-(j+1),by omega_using [hj],j+1,rfl,hu,by omega_using [hdj],hp⟩
  · exact .inl ⟨by rw [he,decide_eq_false (by omega_using [hp])],j+1,hu,by omega_using [hdj],by omega_using [hj, hb, hp]⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
