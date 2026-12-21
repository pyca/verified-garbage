module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ball
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.Ball
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.RejNtt
public import VerifiedGarbage.Proof.MlDsa.Local
public import VerifiedGarbage.Proof.Sha3.AArch64.Link
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallInitial
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallLoop
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.BallLoop
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Sponge
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Backend
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttLoop
import VerifiedGarbage.Proof.MlDsa.Pack.Coeffs
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.AArch64.Sample
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.TCB.Axioms
meta import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ball
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallInitial
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallLoop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttCT
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Sponge
meta import VerifiedGarbage.Proof.MlDsa.Pack.Coeffs
meta import VerifiedGarbage.Proof.MlKem.AArch64.Common
meta import VerifiedGarbage.Proof.MlKem.AArch64.Sample
meta import VerifiedGarbage.Proof.MlKem.Bits
meta import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Backend
meta import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
meta import VerifiedGarbage.Proof.Sha3.Stream
meta import VerifiedGarbage.TCB.Axioms

/-! ### `MlDsa.AArch64.Optimized.BallSecondCall`, which this module and modules that import it used -/

section

/-! ## From `BallArgs.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Impl.MlKem.AArch64 (mov)
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (movQ_ok q_eq)
open VG.Impl.MlDsa.AArch64.Sample (movQ)

abbrev args : List Instr := [mov .x2 .x0,mov .x0 .x25,.movz .x .x1 136 0,.addImm .x .x3 .x25 840,
 .movz .x .x4 136 0,.addImm .x .x5 .x25 200]

structure SqueezeArgs (p : Addr) (pos : Nat) (s : State) : Prop where
  x0 : s.gpr .x0=p
  x1 : (s.gpr .x1).toNat=136
  x2 : (s.gpr .x2).toNat=pos
  x3 : s.gpr .x3=p+840
  x4 : (s.gpr .x4).toNat=136
  x5 : s.gpr .x5=p+200

theorem args_ok {p : Addr} {s : State} (h25 : s.gpr .x25=p) :
    WP isa (.block args) s fun u => Only [.x0,.x1,.x2,.x3,.x4,.x5] s u ∧
      SqueezeArgs p (s.gpr .x0).toNat u := by
  refine wp_mov fun s₁ h₁ e₁ => wp_mov fun s₂ h₂ e₂ => wp_movz fun s₃ h₃ e₃ =>
    wp_addImm (by decide) fun s₄ h₄ e₄ => wp_movz fun s₅ h₅ e₅ =>
    wp_addImm (by decide) fun u hu eu => wp_nil ?_
  refine ⟨(((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans hu).mono (by decide),?_,?_,?_,?_,?_,?_⟩
  · rw [hu.get .x0,h₅.get .x0,h₄.get .x0,h₃.get .x0,e₂,h₁.get .x25,h25]
  · rw [hu.get .x1,h₅.get .x1,h₄.get .x1,e₃]; rfl
  · rw [hu.get .x2,h₅.get .x2,h₄.get .x2,h₃.get .x2,h₂.get .x2,e₁]
  · rw [hu.get .x3,h₅.get .x3,e₄,h₃.get .x25,h₂.get .x25,h₁.get .x25,h25]; rfl
  · rw [hu.get .x4,e₅]; rfl
  · rw [eu,h₅.get .x25,h₄.get .x25,h₃.get .x25,h₂.get .x25,h₁.get .x25,h25]; rfl

abbrev restore : List Instr := [.ldr .x .x9 .x25 1800,.ldr .x .x10 .x25 1808,.ldr .x .x11 .x25 1816,
 .addImm .x .x2 .x25 840,.movz .x .x5 136 0] ++ movQ .x12 ++
 [.subImm .x .x12 .x12 2,.movz .x .x15 1 0]

structure Restored (p : Addr) (w9 w10 w11 : BitVec 64) (s : State) : Prop where
  x9 : s.gpr .x9=w9
  x10 : s.gpr .x10=w10
  x11 : s.gpr .x11=w11
  x2 : s.gpr .x2=p+840
  x5 : (s.gpr .x5).toNat=136
  x12 : (s.gpr .x12).toNat=Spec.MlDsa.q-2
  x15 : (s.gpr .x15).toNat=1

theorem restore_ok {p : Addr} {w9 w10 w11 : BitVec 64} {s : State} (h25 : s.gpr .x25=p)
    (hs : Saved p w9 w10 w11 s)
    (hin : ∀ d∈[1800,1808,1816],InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 d) 8) :
    WP isa (.block restore) s fun u => Only [.x9,.x10,.x11,.x2,.x5,.x12,.x15] s u ∧ Restored p w9 w10 w11 u := by
  unfold restore movQ
  simp only [List.cons_append,List.nil_append]
  refine wp_ldrx (a := p+1800) (by decide) (by rw [h25]; rfl) (hin _ (by simp)) fun s₁ h₁ e₁ =>
    wp_ldrx (a := p+1808) (by decide) (by rw [h₁.get .x25,h25]; rfl)
      (by rw [h₁.rd,h₁.wr]; exact hin _ (by simp)) fun s₂ h₂ e₂ =>
    wp_ldrx (a := p+1816) (by decide) (by rw [h₂.get .x25,h₁.get .x25,h25]; rfl)
      (by rw [h₂.rd,h₂.wr,h₁.rd,h₁.wr]; exact hin _ (by simp)) fun s₃ h₃ e₃ =>
    wp_addImm (by decide) fun s₄ h₄ e₄ => wp_movz fun s₅ h₅ e₅ =>
    movQ_ok fun s₆ h₆ e₆ => wp_subImm (by decide) fun s₇ h₇ e₇ => wp_movz fun u hu eu => wp_nil ?_
  refine ⟨(((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).trans hu).mono (by decide),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hu.get .x9,h₇.get .x9,h₆.get .x9,h₅.get .x9,h₄.get .x9,h₃.get .x9,h₂.get .x9,e₁,hs.r9]
  · rw [hu.get .x10,h₇.get .x10,h₆.get .x10,h₅.get .x10,h₄.get .x10,h₃.get .x10,e₂,h₁.mem,hs.r10]
  · rw [hu.get .x11,h₇.get .x11,h₆.get .x11,h₅.get .x11,h₄.get .x11,e₃,h₂.mem,h₁.mem,hs.r11]
  · rw [hu.get .x2,h₇.get .x2,h₆.get .x2,h₅.get .x2,e₄,h₃.get .x25,h₂.get .x25,h₁.get .x25,h25]; rfl
  · rw [hu.get .x5,h₇.get .x5,h₆.get .x5,e₅]; rfl
  · rw [hu.get .x12,e₇,toNat_sub_n (by rw [e₆,q_eq]; decide),e₆,q_eq]; rfl
  · rw [eu]; rfl
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallSecondCall.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.Sample (polyR)
open VG.Spec.Sha3 (bytesAt stateAt)
open VG.Proof.MlDsa.AArch64.Sample.Ball (CStored)

/-- The resumed squeeze keeps the parser's spilled registers and its polynomial. -/
theorem resume_call_ok (v : Proof.Sha3.AArch64.Permutation) {P : Sp} {σ s : State}
    {c : Spec.MlDsa.IPoly} {w9 w10 w11 : BitVec 64} {pos : Nat} {Y : List Byte}
    (hp : SpOk P σ) (he : Env P σ s) (ha : SqueezeArgs P.scr pos s) (hpos : pos≤136)
    (hn : Spec.Sha3.squeezeFrom 136 (stateAt s.mem P.scr) pos 136=Y)
    (hs : Saved P.scr w9 w10 w11 s) (hc : CStored s.mem P.a c) :
    WP isa (.call ("vg_keccak_squeeze_scratch"++v.callee.suffix)
      (Impl.Sha3.AArch64.Stream.squeezeWith v.callee)) s fun u =>
      Env P σ u ∧ Saved P.scr w9 w10 w11 u ∧ CStored u.mem P.a c ∧
      bytesAt u.mem (P.at' 840) 136=Y := by
  have cw : Covers [⟨P.scr,200⟩,⟨P.at' 840,136⟩,⟨P.at' 200,640⟩] s.wr :=
    cov_scr hp he.wr fun r hr => by
      rcases mem3 hr with rfl|rfl|rfl
      · exact ⟨0,(at_zero).symm,by simp⟩
      · exact ⟨840,rfl,by simp⟩
      · exact ⟨200,rfl,by simp⟩
  refine squeeze_callWith v (st := P.scr) (out := P.at' 840) (sc := P.at' 200)
    (rate := 136) (pos := pos) (len := 136) ha.x0 ha.x1 ha.x2 ha.x3 ha.x4 ha.x5 (by decide) hpos
    (by rw [← at_zero (P := P)]; exact disj_scr (.inl (by omega_using [])) (by omega_using []) (by omega_using []))
    (by rw [← at_zero (P := P)]; exact disj_scr (.inl (by omega_using [])) (by omega_using []) (by omega_using []))
    (disj_scr (.inr (by omega_using [])) (by omega_using []) (by omega_using []))
    (by rw [he.sp]; exact hp.sp48) (by rw [stk,he.sp]; exact hp.stk_scr.sub_right (sub_scr0 (by omega_using [])))
    (by rw [stk,he.sp]; exact stk_scr' hp (by omega_using [])) (by rw [stk,he.sp]; exact stk_scr' hp (by omega_using []))
    (cov_rd cw) cw fun u hk hout _ _ => ?_
  refine ⟨he.call hp hk ?_,hs.keep hk.frame ?_,stored_frame hc hk.frame ?_,hout.trans hn⟩
  · intro r hr
    rcases mem4 hr with rfl|rfl|rfl|rfl
    · exact .inl ⟨0,200,by rw [at_zero],by decide⟩
    · exact .inl ⟨840,136,rfl,by decide⟩
    · exact .inl ⟨200,640,rfl,by decide⟩
    · exact .inr rfl
  · intro d hd r hr
    have hd0 : 1800≤d ∧ d≤1816 := by
      rcases mem3 hd with rfl | rfl | rfl <;> omega_using []
    rcases mem4 hr with rfl|rfl|rfl|rfl
    · simpa only [at_zero] using (disj_scr (P := P) (a := d) (n := 8) (b := 0) (m := 200) (.inr (by omega_using [hd0])) (by omega_using [hd0]) (by omega_using []))
    · exact disj_scr (P := P) (a := d) (n := 8) (b := 840) (m := 136) (.inr (by omega_using [hd0])) (by omega_using [hd0]) (by omega_using [])
    · exact disj_scr (P := P) (a := d) (n := 8) (b := 200) (m := 640) (.inr (by omega_using [hd0])) (by omega_using [hd0]) (by omega_using [])
    · rw [he.sp]; exact (stk_scr' hp (a := d) (n := 8) (by omega_using [hd0])).symm
  · intro r hr
    rcases mem4 hr with rfl|rfl|rfl|rfl
    · exact hp.a_scr.sub_right (sub_scr0 (by decide))
    · exact a_scr' hp (by decide)
    · exact a_scr' hp (by decide)
    · rw [he.sp]; exact hp.stk_a.symm
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

end

end

/-! ## From `BallMath.lean` -/

@[expose] public section

section

/-! Splitting the sampler byte stream does not change its deterministic fold. -/
namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.Spec.MlDsa VG.Proof.MlDsa.Sample
open VG.Proof.Sha3 (length_squeezeFrom squeezeFrom_getElem)

theorem signs_append {X : List Byte} (hX : 8≤X.length) (Y : List Byte) :
    signs (X++Y)=signs X := by
  simp only [signs,List.take_append_of_le_length hX]

theorem fold_append_bytes (τ : Nat) {X : List Byte} (hX : 8≤X.length) (Y : List Byte) :
    ballFold τ (X++Y)=bFold τ (signs X) (ballFold τ X) Y := by
  simp only [ballFold,signs_append hX,List.drop_append_of_le_length hX,bFold_append]

theorem fold_append_done {τ : Nat} {X : List Byte} (hX : 8≤X.length)
    (hf : (ballFold τ X).2=256) (Y : List Byte) : ballFold τ (X++Y)=ballFold τ X := by
  rw [fold_append_bytes τ hX,bFold_full hf]

/-- The second call resumes exactly the suffix of the272-byte SHAKE stream. -/
theorem squeeze_split (S : Spec.Sha3.State) :
    Spec.Sha3.squeezeFrom 136 S 0 272 =
      Spec.Sha3.squeezeFrom 136 S 0 136 ++ Spec.Sha3.squeezeFrom 136 S 136 136 := by
  apply List.ext_getElem
  · simp only [List.length_append,length_squeezeFrom (rate := 136) (by decide) (by decide)]
  · intro i hi hi'
    rw [squeezeFrom_getElem (by decide) (by decide) S (by
      rw [length_squeezeFrom (rate := 136) (by decide) (by decide)] at hi; exact hi)]
    by_cases h : i<136
    · rw [List.getElem_append_left (by rw [length_squeezeFrom (rate := 136) (by decide) (by decide)]; exact h),
        squeezeFrom_getElem (by decide) (by decide) S h]
    · rw [List.getElem_append_right (by rw [length_squeezeFrom (rate := 136) (by decide) (by decide)]; omega_using [h])]
      simp only [length_squeezeFrom (rate := 136) (by decide) (by decide)]
      rw [squeezeFrom_getElem (by decide) (by decide) S (by
          rw [length_squeezeFrom (rate := 136) (by decide) (by decide)] at hi; omega_using [hi])]
      rw [show 136+(i-136)=0+i from by omega_using [h]]
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallSecond.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.Sha3 (bytesAt stateAt)

structure ChunkReady (a b : Addr) (c : Spec.MlDsa.IPoly) (i : Nat) (w : BitVec 64)
    (L : List Byte) (s : State) : Prop where
  parser : Parser a c i w s
  x2 : s.gpr .x2=b
  x5 : (s.gpr .x5).toNat=L.length
  buf : ∀j<L.length,s.mem (b+BitVec.ofNat 64 j)=L.getD j 0
  reads : Covers [⟨b,L.length⟩,polyR a] (s.rd++s.wr)
  writes : Covers [polyR a] s.wr

structure PrefixPost (P : Sp) (σ : State) (c : Spec.MlDsa.IPoly) (i : Nat) (w : BitVec 64) (Y : List Byte) (s : State) : Prop where
  env : Env P σ s
  ready : ChunkReady P.a (P.at' 840) c i w Y s

theorem next_ok (v : Proof.Sha3.AArch64.Permutation) {P : Sp} {σ s : State}
    {i : Nat} {c : Spec.MlDsa.IPoly} {w : BitVec 64} {Y : List Byte}
    (hp : SpOk P σ) (he : Env P σ s) (hparser : Parser P.a c i w s)
    (hY : Y.length=136) (hpos : (s.gpr .x0).toNat≤136)
    (hn : Spec.Sha3.squeezeFrom 136 (stateAt s.mem P.scr) (s.gpr .x0).toNat 136=Y)
    : WP isa (Impl.MlDsa.AArch64.Optimized.Ball.next v.callee) s (PrefixPost P σ c i w Y) := by
  unfold Impl.MlDsa.AArch64.Optimized.Ball.next
  refine WP.seq (WP.block_append (M := isa) (l₁ := ([.str .x .x9 .x25 1800,.str .x .x10 .x25 1808,.str .x .x11 .x25 1816] : List VG.AArch64.Instr))
    (l₂ := args) (WP.mono (save_ok (s := s) (p := P.scr) he.x25 (fun d hd => inScr hp he.wr (by
      rcases mem3 hd with rfl | rfl | rfl <;> omega_using []))) fun t ⟨kt,ft,sv⟩ => ?_))
  have et := env_saved hp he kt ft
  have ct : VG.Proof.MlDsa.AArch64.Sample.Ball.CStored t.mem P.a c := stored_frame hparser.stored ft (by
    intro r hr; rcases mem3 hr with rfl|rfl|rfl <;> exact a_scr' hp (by decide))
  have st : stateAt t.mem P.scr=stateAt s.mem P.scr := state_frame ft (by
    intro r hr
    have sep (d : Nat) (hd : 200≤d) (hd2 : d+8≤2048) :
        Region.Disjoint ⟨P.scr,200⟩ ⟨P.at' d,8⟩ := by
      simpa only [at_zero] using (disj_scr (P := P) (a := 0) (n := 200) (b := d) (m := 8) (.inl hd) (by decide) hd2)
    rcases mem3 hr with rfl|rfl|rfl <;> exact sep _ (by decide) (by decide))
  refine WP.mono (args_ok et.x25) fun u ⟨ku,ua⟩ => ?_
  have eu := et.keep ku.keep ku.mem
  refine WP.seq (WP.mono (resume_call_ok v (c := c) (Y := Y) (w9 := s.gpr .x9) (w10 := s.gpr .x10) (w11 := s.gpr .x11) hp eu ua
    (by rw [kt.get .x0]; exact hpos)
    (by rw [ku.mem,st,kt.get .x0]; exact hn)
    (by exact ⟨by rw [ku.mem]; exact sv.r9,by rw [ku.mem]; exact sv.r10,by rw [ku.mem]; exact sv.r11⟩) (by simpa only [ku.mem] using ct)) fun t₂ ⟨et₂,sv₂,ct₂,ot₂⟩ => ?_)
  refine WP.mono (restore_ok et₂.x25 sv₂ (fun d hd => inScrRd hp et₂.rd et₂.wr (by
    rcases mem3 hd with rfl | rfl | rfl <;> omega_using []))) fun t₃ ⟨kr,rr⟩ => ?_
  have er := et₂.keep kr.keep kr.mem
  have pr : Parser P.a c i w t₃ := ⟨er.x26,rr.x9.trans hparser.x9,
    by rw [rr.x10,hparser.x10],by rw [rr.x11,hparser.x11],rr.x12,rr.x15,by rw [kr.mem]; exact ct₂⟩
  refine ⟨er,pr,rr.x2,?_,?_,?_,?_⟩
  · rw [hY]; exact rr.x5
  · intro j hj
    rw [kr.mem,← ot₂,MlKem.bytesAt_getD _ _ (by rw [hY] at hj; exact hj)]
  · rw [regions hp er]
    refine Covers.of_sub fun r hr => ?_
    rcases mem2 hr with rfl|rfl
    · exact ⟨P.scrR,by simp,840,rfl,by change 840+Y.length≤2048; rw [hY]; decide⟩
    · exact ⟨polyR P.a,by simp,0,(ptr_zero _).symm,by simp⟩
  · rw [er.wr,hp.wr]
    exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨polyR P.a,by simp,0,(ptr_zero _).symm,by simp⟩

structure SecondPost (P : Sp) (σ : State) (τ : Nat) (h : Array Bool) (c : Spec.MlDsa.IPoly)
    (i : Nat) (w : BitVec 64) (Y : List Byte) (s : State) : Prop where
  env : Env P σ s
  parser : Parser P.a (bFold τ h (c,i) Y).1 (bFold τ h (c,i) Y).2
    (w >>> ((bFold τ h (c,i) Y).2-i)) s

theorem second_ok (v : Proof.Sha3.AArch64.Permutation) {P : Sp} {σ s : State}
    {τ i : Nat} {h : Array Bool} {c : Spec.MlDsa.IPoly} {w : BitVec 64} {Y : List Byte}
    (hp : SpOk P σ) (he : Env P σ s) (hparser : Parser P.a c i w s) (hi : i≤256)
    (hY : Y.length=136) (hpos : (s.gpr .x0).toNat≤136)
    (hn : Spec.Sha3.squeezeFrom 136 (stateAt s.mem P.scr) (s.gpr .x0).toNat 136=Y)
    (hsign : ∀ j,i≤j → j<256 → (w >>> (j-i)).getLsbD 0=h.getD (j+τ-256) false) :
    WP isa (Impl.MlDsa.AArch64.Optimized.Ball.second v.callee) s (SecondPost P σ τ h c i w Y) := by
  refine WP.seq (WP.mono (next_ok v hp he hparser hY hpos hn) fun t ht => ?_)
  refine WP.mono (chunk_ok (τ := τ) (h := h) (L := Y) (b := P.at' 840)
    (by rw [hY]; decide) (by rw [hY]; decide) hi ht.ready.parser ht.ready.x2 ht.ready.x5
    ht.ready.buf (fun j hj => ?_) (fun j hj => inA hp ht.env.wr hj)
    (by rw [hY]; exact (a_scr' hp (by decide)).symm) hsign) fun z hz => ?_
  · rw [at_add]; exact inScrRd hp ht.env.rd ht.env.wr (by rw [hY] at hj; omega_using [hj])
  · refine ⟨ht.env.keepA hp hz.keep hz.frame,?_⟩
    simpa only [Fold,List.take_length] using hz.parser
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample.Ball (spOf W)

 theorem whole_bytes (σ : State) : Sample.Ball.X σ=firstBytes σ++tailBytes σ := by
  change Spec.MlDsa.H _ 272=Spec.MlDsa.H _ 136++_
  rw [H_eq,H_eq]
  exact squeeze_split _

 theorem branch_ok (v : Proof.Sha3.AArch64.Permutation) {σ s : State}
    (hp : sbK.pre σ) (h : Initial σ s) :
    WP isa (.ite (.zero .x .x11) (.block []) (Impl.MlDsa.AArch64.Optimized.Ball.second v.callee))
      s (Sample.Ball.LP σ) := by
  have ht : tauOf σ≤64 := by have := (Sample.Ball.params hp).2.2; omega_using [this]
  have hl : (firstBytes σ).length=136 := H_length _ _
  have hi : (ballFold (tauOf σ) (firstBytes σ)).2≤256 := bFold_le (by simp only [Spec.MlDsa.n]; omega_using []) _
  have hg : 256-tauOf σ≤(ballFold (tauOf σ) (firstBytes σ)).2 := by
    simpa only [ballFold,Spec.MlDsa.n] using (bFold_ge (τ := tauOf σ) (h := signs (firstBytes σ)) (Vector.replicate 256 0,256-tauOf σ) ((firstBytes σ).drop 8))
  by_cases hd : (ballFold (tauOf σ) (firstBytes σ)).2=256
  · refine WP.ite true (by rw [eval_zero,eq_zero_iff,h.parser.x11,hd]; rfl) (fun _ => wp_nil ?_) (fun hh => nomatch hh)
    have heq : ballFold (tauOf σ) (Sample.Ball.X σ)=ballFold (tauOf σ) (firstBytes σ) := by
      rw [whole_bytes]; exact fold_append_done (by rw [hl]; decide) hd _
    refine ⟨h.env,?_,?_⟩
    · rw [heq]; exact h.parser.x10
    · rw [heq]; exact h.parser.stored
  · refine WP.ite (M := isa) false (by rw [eval_zero,eq_zero_iff,h.parser.x11]; simp only [decide_eq_false_iff_not, Option.some.injEq]; omega_using [hi, hd]) (fun hh => nomatch hh) (fun _ => ?_)
    refine WP.mono (second_ok v (τ := tauOf σ) (h := signs (firstBytes σ)) (Sample.Ball.spOk hp) h.env h.parser hi
      (Proof.Sha3.length_squeezeFrom (by decide) (by decide) _ _ _)
      h.pos h.next (fun j hj hjn => ?_)) fun u hu => ?_
    · rw [← BitVec.shiftRight_add]
      rw [show (ballFold (tauOf σ) (firstBytes σ)).2-(256-tauOf σ)+
        (j-(ballFold (tauOf σ) (firstBytes σ)).2)=j-(256-tauOf σ) from by omega_using [hg, hj]]
      exact Sample.Ball.sign_bit (by omega_using [ht]) (by omega_using [hg, hj]) hjn ht
    · have heq : ballFold (tauOf σ) (Sample.Ball.X σ)=
          bFold (tauOf σ) (signs (firstBytes σ)) (ballFold (tauOf σ) (firstBytes σ)) (tailBytes σ) := by
        rw [whole_bytes,fold_append_bytes _ (by rw [hl]; decide)]
      exact ⟨hu.env,heq.symm ▸ hu.parser.x10,heq.symm ▸ hu.parser.stored⟩

 theorem correctWith (v : Proof.Sha3.AArch64.Permutation) (σ : State) (hp : sbK.pre σ) :
    WP isa (Impl.MlDsa.AArch64.Optimized.Ball.main v.callee) σ
      (fun u => abiPreserved σ u ∧ sbK.post σ u) := by
  refine WP.seq (WP.mono (Sample.Ball.pro_ok hp) fun _ h0 =>
    WP.seq (WP.mono (spongeResume_ok (Sample.Ball.spOk hp) v (rate := 136) (outlen := 136)
      (by decide) (by decide) h0) fun s h1 => ?_))
  have hc := WP.mono (initial_ok hp h1) fun t ht =>
    WP.seq (WP.mono (branch_ok v hp ht) fun u hu => Sample.Ball.end_ok hp hu)
  exact WP.assoc (WP.seq hc)
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## MlDsa.AArch64.Optimized.BallInitialTiming -/

@[expose] public section

/-! ## From `BallFirstTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample

structure FirstReady (a b : Addr) (τ : Nat) (X : List Byte) (s : State) : Prop where
  x25 : s.gpr .x25+840=b
  x26 : s.gpr .x26=a
  x27 : (s.gpr .x27).toNat=τ
  buf : ∀j<136,s.mem (b+BitVec.ofNat 64 j)=X.getD j 0
  zero : ∀j<256,Proof.MlDsa.coeffAt s.mem a j=0
  reads : Covers [⟨b,136⟩,polyR a] (s.rd++s.wr)
  writes : Covers [polyR a] s.wr

 theorem first_relCT {a b : Addr} {τ : Nat} {X : List Byte} (hX : X.length=136) (hτ : τ≤64)
    (hsep : (⟨b,136⟩ : Region).Disjoint (polyR a)) :
    RelCT isa (fun s t => FirstReady a b τ X s ∧ FirstReady a b τ X t ∧ s.sp=t.sp)
      Impl.MlDsa.AArch64.Optimized.Ball.first (fun _ _ => True) := by
  let rd : List Region := [⟨b,136⟩]
  let wr : List Region := [polyR a]
  have run (s : State) (hs : FirstReady a b τ X s) :
      ∃tr u,Exec isa Impl.MlDsa.AArch64.Optimized.Ball.first (s.withRegions rd wr) tr u := by
    obtain ⟨tr,u,he,_⟩ := first_ok (τ := τ) (s := s.withRegions rd wr) hX hs.x25 hs.x26 hs.x27 hτ
      (in_rd (in_regions (List.mem_singleton_self _) (by simp [Region.Contains])))
      (fun j hj => in_rd (in_regions (List.mem_singleton_self _) (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))))
      hs.buf (fun j hj => in_regions (List.mem_singleton_self _) (coeff_contains _ hj)) hsep hs.zero
    exact ⟨tr,u,he⟩
  refine RelCT.narrow rd wr
    (fun s t ht => ⟨⟨ht.1.reads,ht.1.writes⟩,⟨ht.2.1.reads,ht.2.1.writes⟩⟩)
    (fun s t ht => ⟨run s ht.1,run t ht.2.1⟩)
    (RelCT.taint (A := memTaint) (Taint.ofRegs [.x25,.x26,.x27]) ?_ (by taint_decide))
  intro s t hp
  obtain ⟨s₀,t₀,⟨hs,ht,hsp⟩,rfl,rfl⟩ := hp
  refine ⟨agree_of hsp (fun r hr => ?_),rfl,rfl,fun x hx => ?_⟩
  · rcases mem3 hr with rfl|rfl|rfl
    · change s₀.gpr .x25=t₀.gpr .x25
      have hh := congrArg (fun z : BitVec 64 => z-840) (hs.x25.trans ht.x25.symm)
      simpa only [BitVec.add_sub_cancel] using hh
    · exact hs.x26.trans ht.x26.symm
    · exact BitVec.eq_of_toNat_eq (hs.x27.trans ht.x27.symm)
  · obtain ⟨r,hr,hx⟩ := hx
    rcases mem2 hr with rfl|rfl
    · obtain ⟨j,hj,rfl⟩ := Proof.MlKem.AArch64.Sample.at_off hx
      exact (hs.buf j hj).trans (ht.buf j hj).symm
    · exact (Proof.MlKem.AArch64.Sample.byte_zero hs.zero hx).trans
        (Proof.MlKem.AArch64.Sample.byte_zero ht.zero hx).symm
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallCursor.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64

private theorem pub_of_branch {τ τ' : VectorTaint.T} {h : VG.Taint.Hint VectorTaint.T}
    (hh : VectorTaint.taint.check τ (.ite (.nonzero .x .x0) (.block []) (.block [])) h=some τ') :
    Taint.pub τ.1 .x0=true := by
  cases h with
  | ite a b =>
    by_cases hp : VectorTaint.taint.condPub τ (.nonzero .x .x0)=true
    · exact hp
    · exact nomatch (show none=some τ' from (ite_eq_right hp).symm.trans hh)
  | _ => exact nomatch (show none=some τ' from hh)

/-- The position after the first block, which a second one continues from, is
public: the check of a branch on it succeeds. -/
theorem sponge_cursor (v : Proof.Sha3.AArch64.Permutation) :
    RelCT isa (VectorTaint.Agree (VectorTaint.ofRegs [.x25,.x26,.x27,.x3,.x4]))
      (Impl.MlDsa.AArch64.Sample.spongeWith v.callee 136 136) (fun s t => s.gpr .x0=t.gpr .x0) := by
  obtain ⟨hint,hh⟩ := v.mldsaBallTaint
  obtain ⟨τ',hh⟩ := Option.isSome_iff_exists.mp hh
  cases hint with
  | seq mid h₁ h₂ =>
    obtain ⟨τ,hc,hr⟩ := Option.bind_eq_some_iff.mp hh
    split at hr <;> [rename_i hle; cases hr]
    intro s t ts tt u z hs es et
    obtain ⟨he,ha⟩ := Taint.check_sound hc hs es et
    exact ⟨he,(VectorTaint.taint.le_sound hle ha).1.reg (pub_of_branch hr)⟩
  | _ => exact nomatch (show none=some τ' from hh)

end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallZeroReady.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.AArch64.Sample.Ball (spOf)

theorem zero_ready {σ s : State} (hp : sbK.pre σ) (h : Resume 136 136 (spOf σ) σ s) :
    WP isa Impl.MlDsa.AArch64.Optimized.Ball.zeroWide s fun u =>
      Keep [] s u ∧ FirstReady (spOf σ).a ((spOf σ).at' 840) (tauOf σ) (firstBytes σ) u := by
  have ps := Sample.Ball.spOk hp
  refine WP.mono (zeroWide_coeffs h.first.env.x26 (fun i hi => ?_)) fun t ⟨kt,ft,hz⟩ => ?_
  · rw [h.first.env.wr,ps.wr]
    exact in_regions (List.mem_cons_self ..) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
  have et := h.first.env.keepA ps kt ft
  have ot : bytesAt t.mem ((spOf σ).at' 840) 136=firstBytes σ := by
    rw [MlKem.bytesAt_frame ft (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact (a_scr' ps (by decide)).symm) (by decide),h.first.out]
    exact (H_eq _ _).symm
  refine ⟨kt,by rw [et.x25]; rfl,et.x26,?_,?_,hz,?_,?_⟩
  · rw [et.x27]; simp [tauOf]; omega_using []
  · intro j hj
    rw [← ot,MlKem.bytesAt_getD _ _ hj]
  · rw [regions ps et]
    refine Covers.of_sub fun r hr => ?_
    rcases mem2 hr with rfl|rfl
    · exact ⟨(spOf σ).scrR,by simp,840,rfl,by simp⟩
    · exact ⟨polyR (spOf σ).a,by simp,0,(ptr_zero _).symm,by simp⟩
  · rw [et.wr,ps.wr]
    exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨polyR (spOf σ).a,by simp,0,(ptr_zero _).symm,by simp⟩
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallInitialTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample.Ball (spOf pub_eq)

def CursorPair (J : State → State → Prop) (s t : State) : Prop :=
  ∃σ₁ σ₂,sbK.pre σ₁ ∧ sbK.pre σ₂ ∧ sbK.pub σ₁ σ₂ ∧ J σ₁ s ∧ J σ₂ t ∧ s.gpr .x0=t.gpr .x0

 theorem tau_eq {σ₁ σ₂ : State} (hq : sbK.pub σ₁ σ₂) : tauOf σ₁=tauOf σ₂ := congrArg BitVec.toNat hq.2.2.1
 theorem first_eq {σ₁ σ₂ : State} (hq : sbK.pub σ₁ σ₂) : firstBytes σ₁=firstBytes σ₂ := by
  simp only [firstBytes,Sp.msg]
  rw [hq.2.2.2.2.2.2]
 theorem tail_eq {σ₁ σ₂ : State} (hq : sbK.pub σ₁ σ₂) : tailBytes σ₁=tailBytes σ₂ := by
  simp only [tailBytes,Sp.msg]
  rw [hq.2.2.2.2.2.2]

 theorem sponge_step (v : Proof.Sha3.AArch64.Permutation) :
    RelCT isa (Rel2 sbK.pre sbK.pub (fun σ => J0 (spOf σ) σ))
      (Impl.MlDsa.AArch64.Sample.spongeWith v.callee 136 136)
      (CursorPair fun σ => Resume 136 136 (spOf σ) σ) := by
  intro s t ts tt u z ⟨σ₁,σ₂,p₁,p₂,hq,h₁,h₂⟩ es et
  have hh := sponge_cursor v _ _ _ _ _ _ (by
    refine ⟨agree_of (by rw [h₁.env.sp,h₂.env.sp,hq.2.2.2.2.2.1]) (fun r hr => ?_),fun r hr => by simp [VectorTaint.ofRegs,RegSet.mem_ofList] at hr⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · rw [h₁.env.x25,h₂.env.x25,pub_eq hq]
    · rw [h₁.env.x26,h₂.env.x26,pub_eq hq]
    · rw [h₁.env.x27,h₂.env.x27,pub_eq hq]
    · rw [h₁.x3,h₂.x3,pub_eq hq]
    · exact toNat_inj h₁.x4 (by rw [h₂.x4,pub_eq hq])) es et
  obtain ⟨_,_,e₁,f₁⟩ := spongeResume_ok (Sample.Ball.spOk p₁) v (rate := 136) (outlen := 136) (by decide) (by decide) h₁
  obtain ⟨_,_,e₂,f₂⟩ := spongeResume_ok (Sample.Ball.spOk p₂) v (rate := 136) (outlen := 136) (by decide) (by decide) h₂
  obtain ⟨_,rfl⟩ := Exec.det es e₁
  obtain ⟨_,rfl⟩ := Exec.det et e₂
  exact ⟨hh.1,σ₁,σ₂,p₁,p₂,hq,f₁,f₂,hh.2⟩

 theorem initial_step :
    RelCT isa (CursorPair fun σ => Resume 136 136 (spOf σ) σ)
      (.seq Impl.MlDsa.AArch64.Optimized.Ball.zeroWide Impl.MlDsa.AArch64.Optimized.Ball.first)
      (CursorPair Initial) := by
  intro s t ts tt u z ⟨σ₁,σ₂,p₁,p₂,hq,h₁,h₂,h0⟩ es et
  have hsp : s.sp=t.sp := by rw [h₁.first.env.sp,h₂.first.env.sp,hq.2.2.2.2.2.1]
  have full₁ := initial_full_ok p₁ h₁
  have full₂ := initial_full_ok p₂ h₂
  obtain ⟨_,_,e₁,f₁⟩ := full₁
  obtain ⟨_,_,e₂,f₂⟩ := full₂
  obtain ⟨_,rfl⟩ := Exec.det es e₁
  obtain ⟨_,rfl⟩ := Exec.det et e₂
  refine ⟨?_,σ₁,σ₂,p₁,p₂,hq,f₁.1,f₂.1,by rw [f₁.2,f₂.2,h0]⟩
  cases es with | seq ez₁ ef₁ =>
   cases et with | seq ez₂ ef₂ =>
    have hz := RelCT.taint (A := VectorTaint.taint) (VectorTaint.ofRegs [.x26])
      (P := fun a b => a.sp=b.sp ∧ a.gpr .x26=b.gpr .x26)
      (fun _ _ hh => ⟨agree_of hh.1 (fun r hr => by rw [List.mem_singleton.mp hr]; exact hh.2),fun r hr => by simp [VectorTaint.ofRegs,RegSet.mem_ofList] at hr⟩)
      (c := Impl.MlDsa.AArch64.Optimized.Ball.zeroWide) (by taint_decide)
      _ _ _ _ _ _ ⟨hsp,by rw [h₁.first.env.x26,h₂.first.env.x26,pub_eq hq]⟩ ez₁ ez₂
    obtain ⟨_,_,ze₁,k₁,r₁⟩ := zero_ready p₁ h₁
    obtain ⟨_,_,ze₂,k₂,r₂⟩ := zero_ready p₂ h₂
    obtain ⟨_,rfl⟩ := Exec.det ez₁ ze₁
    obtain ⟨_,rfl⟩ := Exec.det ez₂ ze₂
    have rr₂ := r₂
    rw [← pub_eq hq,← tau_eq hq,← first_eq hq] at rr₂
    have hf := first_relCT (H_length _ _) (by have := (Sample.Ball.params p₁).2.2; omega_using [this])
      (a_scr' (Sample.Ball.spOk p₁) (by decide)).symm _ _ _ _ _ _
      ⟨r₁,rr₂,by rw [k₁.sp,k₂.sp]; exact hsp⟩ ef₁ ef₂
    exact congr (congrArg (fun xs ys : List Leak => xs ++ ys) hz.1) hf.1
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## MlDsa.AArch64.Sample.Depth -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sample

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sample

variable (v : Proof.Sha3.AArch64.Permutation)

theorem sponge_depth (rate len : Nat) : (spongeWith v.callee rate len).aarch64Depth ≤ 3 := by
  simp only [spongeWith, Code.aarch64Depth, Nat.max_le, v.absorb_depth, v.pad_depth, v.squeeze_depth,
    Nat.zero_le, and_self]

theorem rejNTT_depth : (rejNTTWith v.callee).aarch64Depth ≤ 4 := by
  have h : (rejNTTMain v.callee).aarch64Depth ≤ 3 := by
    simp only [rejNTTMain, zeroPoly, rnLoop, rnBody, Code.aarch64Depth, Nat.max_le, sponge_depth v,
      Nat.zero_le, and_self]
  rw [rejNTTWith, Proof.Sha3.AArch64.depth_link]
  split <;> omega

theorem expandMask_depth : (expandMaskWith v.callee).aarch64Depth ≤ 4 := by
  have h : (expandMaskMain v.callee).aarch64Depth ≤ 3 := by
    simp only [expandMaskMain, expandMaskTailWith, emLoop, Code.aarch64Depth, Nat.max_le, sponge_depth v,
      Nat.zero_le, and_self]
  rw [expandMaskWith, Proof.Sha3.AArch64.depth_link]
  split <;> omega

/-! ## No access to the mode -/

theorem sponge_noDit (rate len : Nat) : (spongeWith v.callee rate len).all (fun i => !i.touchesDit) = true := by
  simp only [spongeWith, Code.all, v.absorb_noDit, v.pad_noDit, v.squeeze_noDit, Bool.and_true, List.all_append]
  rfl

theorem rejNTT_noDit : (rejNTTWith v.callee).all (fun i => !i.touchesDit) = true := by
  rw [rejNTTWith, Proof.Sha3.AArch64.noDit_link]
  simp only [rejNTTMain, zeroPoly, rnLoop, rnBody, Code.all, sponge_noDit v, Bool.true_and]
  decide

theorem expandMask_noDit : (expandMaskWith v.callee).all (fun i => !i.touchesDit) = true := by
  rw [expandMaskWith, Proof.Sha3.AArch64.noDit_link]
  simp only [expandMaskMain, expandMaskTailWith, emLoop, Code.all, sponge_noDit v, Bool.true_and]
  decide

end VG.Proof.MlDsa.AArch64.Sample

end

/-! ### `MlDsa.AArch64.Optimized.BallChunkTiming`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.AArch64.Sample.Ball (CStored)

 theorem stored_bytes {m₁ m₂ : Mem} {a : Addr} {c : Spec.MlDsa.IPoly}
    (h₁ : CStored m₁ a c) (h₂ : CStored m₂ a c) {x : Addr} (hx : (polyR a).Contains x 1) : m₁ x=m₂ x := by
  apply Proof.MlDsa.Pack.bytes_of_words (N := 256) (p := a) ?_ hx
  apply List.map_congr_left
  intro j hj
  rw [h₁ j (List.mem_range.mp hj),h₂ j (List.mem_range.mp hj)]

 theorem chunk_relCT {τ i : Nat} {h : Array Bool} {a b : Addr} {c : Spec.MlDsa.IPoly} {w : BitVec 64}
    {L : List Byte} (hlen : 0<L.length) (hmax : L.length<2^64) (hi : i≤256)
    (hsep : (⟨b,L.length⟩ : Region).Disjoint (polyR a))
    (hsign : ∀j,i≤j → j<256 → (w >>> (j-i)).getLsbD 0=h.getD (j+τ-256) false) :
    RelCT isa (fun s t => ChunkReady a b c i w L s ∧ ChunkReady a b c i w L t ∧ s.sp=t.sp)
      Impl.MlDsa.AArch64.Optimized.Ball.loop (fun _ _ => True) := by
  let rd : List Region := [⟨b,L.length⟩]
  let wr : List Region := [polyR a]
  have run (s : State) (hs : ChunkReady a b c i w L s) :
      ∃tr u,Exec isa Impl.MlDsa.AArch64.Optimized.Ball.loop (s.withRegions rd wr) tr u := by
    obtain ⟨tr,u,he,_⟩ := chunk_ok (τ := τ) (h := h) (s₀ := s.withRegions rd wr) hlen hmax hi
      ⟨hs.parser.x26,hs.parser.x9,hs.parser.x10,hs.parser.x11,hs.parser.x12,hs.parser.x15,hs.parser.stored⟩ hs.x2 hs.x5 hs.buf
      (fun j hj => in_rd (in_regions (List.mem_singleton_self _) (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hmax, hj]))))
      (fun j hj => in_regions (List.mem_singleton_self _) (coeff_contains _ hj)) hsep hsign
    exact ⟨tr,u,he⟩
  refine RelCT.narrow rd wr
    (fun s t ht => ⟨⟨ht.1.reads,ht.1.writes⟩,⟨ht.2.1.reads,ht.2.1.writes⟩⟩)
    (fun s t ht => ⟨run s ht.1,run t ht.2.1⟩)
    (RelCT.taint (A := memTaint) (Taint.ofRegs [.x2,.x5,.x9,.x10,.x11,.x12,.x15,.x26]) ?_ (by taint_decide))
  intro s t hp
  obtain ⟨s₀,t₀,⟨hs,ht,hsp⟩,rfl,rfl⟩ := hp
  refine ⟨agree_of hsp (fun r hr => ?_),rfl,rfl,fun x hx => ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hs.x2.trans ht.x2.symm
    · exact BitVec.eq_of_toNat_eq (hs.x5.trans ht.x5.symm)
    · exact hs.parser.x9.trans ht.parser.x9.symm
    · exact BitVec.eq_of_toNat_eq (hs.parser.x10.trans ht.parser.x10.symm)
    · exact BitVec.eq_of_toNat_eq (hs.parser.x11.trans ht.parser.x11.symm)
    · exact BitVec.eq_of_toNat_eq (hs.parser.x12.trans ht.parser.x12.symm)
    · exact BitVec.eq_of_toNat_eq (hs.parser.x15.trans ht.parser.x15.symm)
    · exact hs.parser.x26.trans ht.parser.x26.symm
  · obtain ⟨r,hr,hx⟩ := hx
    rcases mem2 hr with rfl|rfl
    · obtain ⟨j,hj,rfl⟩ := Proof.MlKem.AArch64.Sample.at_off hx
      exact (hs.buf j hj).trans (ht.buf j hj).symm
    · exact stored_bytes hs.parser.stored ht.parser.stored hx
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

end

/-! ## From `BallSecondTiming.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.Sha3 (stateAt)

structure SecondReady (P : Sp) (σ : State) (c : Spec.MlDsa.IPoly) (i : Nat)
    (w : BitVec 64) (Y : List Byte) (s : State) : Prop where
  env : Env P σ s
  parser : Parser P.a c i w s
  pos : (s.gpr .x0).toNat≤136
  next : Spec.Sha3.squeezeFrom 136 (stateAt s.mem P.scr) (s.gpr .x0).toNat 136=Y

 theorem second_relCT (v : Proof.Sha3.AArch64.Permutation)
    {P : Sp} {σ₁ σ₂ : State} {τ i : Nat} {h : Array Bool} {c : Spec.MlDsa.IPoly}
    {w : BitVec 64} {Y : List Byte} (hp₁ : SpOk P σ₁) (hp₂ : SpOk P σ₂)
    (hi : i≤256) (hY : Y.length=136)
    (hsign : ∀j,i≤j → j<256 → (w >>> (j-i)).getLsbD 0=h.getD (j+τ-256) false) :
    RelCT isa (fun s t => SecondReady P σ₁ c i w Y s ∧ SecondReady P σ₂ c i w Y t ∧
      s.sp=t.sp ∧ s.gpr .x0=t.gpr .x0)
      (Impl.MlDsa.AArch64.Optimized.Ball.second v.callee) (fun _ _ => True) := by
  intro s t ts tt u z ⟨hs,ht,hsp,h0⟩ es et
  obtain ⟨hint,hh⟩ := v.mldsaBallNextTaint
  cases es with | seq ep el =>
   cases et with | seq fp fl =>
    have hp := RelCT.taint (A := VectorTaint.taint) _ (fun _ _ h => h) hh _ _ _ _ _ _ (by
      refine ⟨agree_of hsp (fun r hr => ?_),fun r hr => by simp [VectorTaint.ofRegs,RegSet.mem_ofList] at hr⟩
      rcases mem4 hr with rfl|rfl|rfl|rfl
      · exact h0
      · exact hs.env.x25.trans ht.env.x25.symm
      · exact hs.env.x26.trans ht.env.x26.symm
      · exact hs.env.x27.trans ht.env.x27.symm) ep fp
    obtain ⟨_,_,eq₁,h₁⟩ := next_ok v hp₁ hs.env hs.parser hY hs.pos hs.next
    obtain ⟨_,_,eq₂,h₂⟩ := next_ok v hp₂ ht.env ht.parser hY ht.pos ht.next
    obtain ⟨_,rfl⟩ := Exec.det ep eq₁
    obtain ⟨_,rfl⟩ := Exec.det fp eq₂
    have he := chunk_relCT (τ := τ) (h := h) (by rw [hY]; decide) (by rw [hY]; decide) hi
      (by rw [hY]; exact (a_scr' hp₁ (by decide)).symm) hsign _ _ _ _ _ _
      ⟨h₁.ready,h₂.ready,by rw [h₁.env.sp,h₂.env.sp,← hs.env.sp,← ht.env.sp]; exact hsp⟩ el fl
    exact ⟨congr (congrArg (fun xs ys : List Leak => xs ++ ys) hp.1) he.1,trivial⟩
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallBranchTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample.Ball (spOf pub_eq W)

 theorem branch_timing (v : Proof.Sha3.AArch64.Permutation) :
    RelCT isa (CursorPair Initial)
      (.ite (.zero .x .x11) (.block []) (Impl.MlDsa.AArch64.Optimized.Ball.second v.callee))
      (fun _ _ => True) := by
  refine RelCT.ite (fun s t hh => ?_) ?_ ?_
  · obtain ⟨σ₁,σ₂,_,_,hq,h₁,h₂,_⟩ := hh
    rw [eval_zero,eval_zero,eq_zero_iff,eq_zero_iff,h₁.parser.x11,h₂.parser.x11,tau_eq hq,first_eq hq]
  · exact RelCT.taint (A := taint) (Taint.ofRegs []) (fun s t hh => by
      obtain ⟨⟨σ₁,σ₂,_,_,hq,h₁,h₂,_⟩,_⟩ := hh
      exact agree_of (by rw [h₁.env.sp,h₂.env.sp,hq.2.2.2.2.2.1]) (by simp)) (by taint_decide)
  · intro s t ts tt u z ⟨⟨σ₁,σ₂,p₁,p₂,hq,h₁,h₂,h0⟩,_⟩ es et
    have ht : tauOf σ₁≤64 := by have := (Sample.Ball.params p₁).2.2; omega_using [this]
    have hg : 256-tauOf σ₁≤(ballFold (tauOf σ₁) (firstBytes σ₁)).2 := by
      simpa only [ballFold,Spec.MlDsa.n] using (bFold_ge (τ := tauOf σ₁) (h := signs (firstBytes σ₁)) (Vector.replicate 256 0,256-tauOf σ₁) ((firstBytes σ₁).drop 8))
    have hs₂ : SpOk (spOf σ₁) σ₂ := by rw [pub_eq hq]; exact Sample.Ball.spOk p₂
    have e₂ : Env (spOf σ₁) σ₂ t := by rw [pub_eq hq]; exact h₂.env
    have pp₂ := h₂.parser
    rw [← pub_eq hq,← tau_eq hq,← first_eq hq] at pp₂
    have nx₂ := h₂.next
    rw [← pub_eq hq,← tail_eq hq] at nx₂
    exact second_relCT v (τ := tauOf σ₁) (h := signs (firstBytes σ₁))
      (i := (ballFold (tauOf σ₁) (firstBytes σ₁)).2)
      (c := (ballFold (tauOf σ₁) (firstBytes σ₁)).1)
      (w := W (firstBytes σ₁) >>> ((ballFold (tauOf σ₁) (firstBytes σ₁)).2-(256-tauOf σ₁)))
      (Y := tailBytes σ₁)
      (Sample.Ball.spOk p₁) hs₂ (bFold_le (by simp only [Spec.MlDsa.n]; omega_using []) _)
      (Proof.Sha3.length_squeezeFrom (by decide) (by decide) _ _ _)
      (fun j hj hjn => by
        rw [← BitVec.shiftRight_add]
        rw [show (ballFold (tauOf σ₁) (firstBytes σ₁)).2-(256-tauOf σ₁)+
          (j-(ballFold (tauOf σ₁) (firstBytes σ₁)).2)=j-(256-tauOf σ₁) from by omega_using [hg, hj]]
        exact Sample.Ball.sign_bit (by omega_using [ht]) (by omega_using [hg, hj]) hjn ht)
      s t ts tt u z
      ⟨⟨h₁.env,h₁.parser,h₁.pos,h₁.next⟩,⟨e₂,pp₂,h₂.pos,nx₂⟩,
        by rw [h₁.env.sp,h₂.env.sp,hq.2.2.2.2.2.1],h0⟩ es et

 theorem branch_step (v : Proof.Sha3.AArch64.Permutation) :
    RelCT isa (CursorPair Initial)
      (.ite (.zero .x .x11) (.block []) (Impl.MlDsa.AArch64.Optimized.Ball.second v.callee))
      (Rel2 sbK.pre sbK.pub Sample.Ball.LP) := by
  intro s t ts tt u z hh es et
  have he := branch_timing v _ _ _ _ _ _ hh es et
  obtain ⟨σ₁,σ₂,p₁,p₂,hq,h₁,h₂,_⟩ := hh
  obtain ⟨_,_,e₁,f₁⟩ := branch_ok v p₁ h₁
  obtain ⟨_,_,e₂,f₂⟩ := branch_ok v p₂ h₂
  obtain ⟨_,rfl⟩ := Exec.det es e₁
  obtain ⟨_,rfl⟩ := Exec.det et e₂
  exact ⟨he.1,σ₁,σ₂,p₁,p₂,hq,f₁,f₂⟩
end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.AArch64.Sample.Ball (spOf pub_eq)

 theorem ctWith (v : Proof.Sha3.AArch64.Permutation) :
    ConstantTime isa sbK.pre sbK.pub (Impl.MlDsa.AArch64.Optimized.Ball.main v.callee) := by
  refine RelCT.constantTime (Q := fun _ _ => True) (RelCT.mono (Q := fun _ _ => True)
    (P := Rel2 sbK.pre sbK.pub fun σ s => s=σ)
    ?_ (fun s₁ s₂ h => ⟨s₁,s₂,h.1,h.2.1,h.2.2,rfl,rfl⟩) fun _ _ _ => trivial)
  refine RelCT.seq (relTaintStep (J' := fun σ => J0 (spOf σ) σ) [.x0,.x1,.x3,.x4]
    (fun σ s hp h => by subst h; exact Sample.Ball.pro_ok hp)
    (fun σ₁ σ₂ s₁ s₂ _ _ hq h₁ h₂ => by
      subst h₁ h₂
      refine ⟨hq.2.2.2.2.2.1,fun r hr => ?_⟩
      rcases mem4 hr with rfl|rfl|rfl|rfl
      exacts [hq.1,hq.2.1,hq.2.2.2.1,hq.2.2.2.2.1]) (by taint_decide)) ?_
  refine RelCT.seq (sponge_step v) ?_
  refine RelCT.assoc (RelCT.seq initial_step ?_)
  refine RelCT.seq (branch_step v) ?_
  exact relTaint [.x25] (fun σ₁ σ₂ s₁ s₂ _ _ hq h₁ h₂ => ⟨by rw [h₁.env.sp,h₂.env.sp,hq.2.2.2.2.2.1],
    fun r hr => by rw [List.mem_singleton.mp hr,h₁.env.x25,h₂.env.x25,pub_eq hq]⟩) (by taint_decide)

end VG.Proof.MlDsa.AArch64.Optimized.Ball

end

/-! ## From `BallVerified.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Ball
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (H)
open VG.Spec.Sha3 (bytesAt)

theorem main_verified (v : Proof.Sha3.AArch64.Permutation) : Verified AArch64.target (Impl.MlDsa.AArch64.Optimized.Ball.main v.callee)
    (Proof.MlDsa.sampleInBallContract AArch64.abi 48) :=
  Verified.of_correct (correctWith v) (ctWith v)
    { pre := by sig_implies_pre [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK,
        AArch64.abi, AArch64.argRegs]
      post := by
        intro s s' _ h
        sig_post [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, AArch64.abi,
          AArch64.argRegs]
        dsimp only [sbK] at h
        obtain ⟨hr, hp⟩ := h
        by_cases hf : (ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .x0) (s.gpr .x1).toNat) 272)).2 = 256
        · rw [ifT hf] at hr
          obtain ⟨hred, hpoly⟩ := hp hf
          exact ⟨fun _ => hred, .inl ⟨hr, { Spec.MlDsa.minBounds with ball := 272 }, by
            show Option.map _ (Spec.MlDsa.sampleInBall _ 272 _) = _
            rw [sampleInBall_some _ (by decide) hf, hpoly]; rfl⟩⟩
        · rw [ifF hf] at hr
          exact ⟨fun h1 => absurd (hr.symm.trans h1) (by decide),
            .inr ⟨hr, by
              show Option.map _ (Spec.MlDsa.sampleInBall _ Spec.MlDsa.minBounds.ball _) = none
              rw [sampleInBall_none (B := 272) _ (by decide) (by decide) hf]; rfl⟩⟩
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, AArch64.abi,
          AArch64.argRegs] at h
        obtain ⟨hsp, hb, hx0, hx1, hx2, hx3, hx4⟩ := h
        exact ⟨hx0, hx1, hx2, hx3, hx4, hsp, VG.Proof.MlKem.map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK,
        AArch64.abi, AArch64.argRegs] [sbSat] using sbSat }

theorem sampleInBall_verifiedWith (v : Proof.Sha3.AArch64.Permutation) : Verified AArch64.target (Impl.MlDsa.AArch64.Optimized.Ball.codeWith v.callee)
    (Proof.MlDsa.sampleInBallContract AArch64.abi 64) :=
  Proof.Sha3.AArch64.Verified.linkL .abi (sampleInBall_local _) (by decide) _ (main_verified v)
    (by sig_implies_sat [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK,
      AArch64.abi, AArch64.argRegs] [sbSat] using sbSat)

open VG.Impl.MlDsa.AArch64.Optimized.Ball

theorem main_depth (v : Proof.Sha3.AArch64.Permutation) : (main v.callee).aarch64Depth≤3 := by
  simp only [main,zeroWide,first,second,next,loop,earlyBody,Impl.MlDsa.AArch64.Sample.bTry,
    Code.aarch64Depth,Nat.max_le,sponge_depth v,v.squeeze_depth,Nat.zero_le,and_self]

theorem main_noDit (v : Proof.Sha3.AArch64.Permutation) :
    (main v.callee).all (fun i => !i.touchesDit) = true := by
  simp only [main,zeroWide,first,second,next,loop,earlyBody,Impl.MlDsa.AArch64.Sample.bTry,
    Code.all,sponge_noDit v,v.squeeze_noDit,Bool.true_and]
  decide

theorem codeWith_depth (v : Proof.Sha3.AArch64.Permutation) : (codeWith v.callee).aarch64Depth ≤ 4 := by
  have := main_depth v
  rw [codeWith, Proof.Sha3.AArch64.depth_link]
  split <;> omega

theorem codeWith_noDit (v : Proof.Sha3.AArch64.Permutation) :
    (codeWith v.callee).all (fun i => !i.touchesDit) = true :=
  (Proof.Sha3.AArch64.noDit_link _ _).trans (main_noDit v)

end VG.Proof.MlDsa.AArch64.Optimized.Ball

end
