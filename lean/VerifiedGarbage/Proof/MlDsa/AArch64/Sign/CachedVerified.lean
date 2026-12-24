module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSignTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedSignTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.CachedLoop
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedCommitmentCorrect
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseOCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedChecksCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.SignCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSignTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedSignTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.CachedLoop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedCommitmentCorrect
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseOCT
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedChecksCorrect
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.SignCT
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.TCB.Axioms
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedHints
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZ
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZCheck
import Mathlib.Tactic.FinCases
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZ
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZCheck
meta import Mathlib.Tactic.FinCases
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Verified
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.InverseTable
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSpecPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttOutVerified
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Verified
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.InverseTable
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSpecPre
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttOutVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3CT
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3CT
meta import VerifiedGarbage.Proof.MlKem.Bits
meta import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsExecution
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3
public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
public import VerifiedGarbage.Spec.MlDsa
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Blocks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inv
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
meta import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
meta import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsExecution
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
meta import VerifiedGarbage.Spec.MlDsa
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Blocks
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inv
meta import VerifiedGarbage.Proof.MlDsa.Sign.Bounds

/-! ### `MlDsa.AArch64.Sign.CachedLoopConcrete`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Sign.CachedChecksBase`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)

/-- What the parts of an attempt after its commitment write. -/
def checkWrites (p : Params) : List (List (Ptr × Nat)) :=
  [[],[(t1P,2048)],[(sc oONES,8)],[(sc oPS,244),(sc oWB,512)],[(sc oCNT,8)],[(sc oKAP,8)],[(cP,1024),(sc oPS,2048)]] ++
  (List.range p.k).map (fun i=>[(t1P,1536),(hP i,1024)]) ++ (List.range p.ℓ).map (fun r=>[(yP p r,1024)]) ++
  (List.range p.k).map fun i=>[(wP p i,1024),(hP i,1024)]

/-- `f` survives an attempt's checks. -/
def Kept (p : Params) (f : State → Prop) : Prop :=
  ∀{S s t ws},ws∈checkWrites p → Lay S (sgR p) (sgW p) s → PPostB S s t ws → f s → f t

/-- `f` holds, and survives an attempt's checks. -/
structure Held (p : Params) (f : State → Prop) (s : State) : Prop where
  kept : Kept p f
  cache : f s

theorem Held.step {p : Params} {S : Nat} {f : State → Prop} {s t : State}
    {ws : List (Ptr × Nat)} (h : Held p f s) (L : Lay S (sgR p) (sgW p) s)
    (hp : PPostB S s t ws) (hc : ws∈checkWrites p) : Held p f t :=
  ⟨h.kept,h.kept hc L hp h.cache⟩

/-- What is in `C`, apart from all they write, survives the checks. -/
theorem kept_at {p : Params} {C : Ptr × Nat} (h : (checkWrites p).all (keepB (sgR p) (sgW p) · C.1 C.2)=true)
    {ws : List (Ptr × Nat)} (hw : ws∈checkWrites p) : keepB (sgR p) (sgW p) ws C.1 C.2=true :=
  List.all_eq_true.mp h ws hw

theorem mem_hint {p : Params} {i : Nat} (hi : i<p.k) : [(t1P,1536),(hP i,1024)]∈checkWrites p :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f:=fun i=>[(t1P,1536),(hP i,1024)]) (List.mem_range.mpr hi))))

theorem mem_z {p : Params} {r : Nat} (hr : r<p.ℓ) : [(yP p r,1024)]∈checkWrites p :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f:=fun r=>[(yP p r,1024)]) (List.mem_range.mpr hr)))

theorem mem_low {p : Params} {i : Nat} (hi : i<p.k) : [(wP p i,1024),(hP i,1024)]∈checkWrites p :=
  List.mem_append_right _ (List.mem_map_of_mem (f:=fun i=>[(wP p i,1024),(hP i,1024)]) (List.mem_range.mpr hi))

theorem mem_fixed {p : Params} {ws : List (Ptr × Nat)}
    (h : ws∈([[],[(t1P,2048)],[(sc oONES,8)],[(sc oPS,244),(sc oWB,512)],[(sc oCNT,8)],[(sc oKAP,8)],
      [(cP,1024),(sc oPS,2048)]] : List (List (Ptr × Nat)))) : ws∈checkWrites p :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

end

/-! ### `MlDsa.AArch64.Sign.CachedLoopCorrect`, which only this module used -/

section

/-! ### `MlDsa.AArch64.Sign.CachedChecksBoundary`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc callAt)
open VG.Proof.MlDsa.AArch64.Optimized
variable {f : State → Prop}

theorem both {c : Prog isa} {s : State} {Q R : State → Prop}
    (h : WP isa c s Q) (g : WP isa c s R) : WP isa c s fun u=>Q u ∧ R u := by
  obtain ⟨t,u,e,q⟩ := h
  obtain ⟨t',u',e',r⟩ := g
  obtain ⟨_,rfl⟩ := Exec.det e e'
  exact ⟨t,u,e,q,r⟩

theorem challenge_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (held : Held p f s) (h : LazyIB p S σ t s)
    (h1 : (s.gpr .x0).setWidth 32=1) :
    WP isa (windowsAt p cP) s fun u=>LazyChallenge p S σ t u ∧ Held p f u := by
  refine both (lazyChallenge_ok hp h h1) ?_
  have hc := lazyChallengeChk_ok hp
  simp only [lazyChallengeChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hw,_⟩,_⟩,_⟩ := hc
  obtain ⟨hf,hsampled⟩ := h.ok h1
  refine WP.mono_syms (windowsAt_ok h.c.masks.l.st.lay hw (chal_of hp hsampled) hf)
    fun u ⟨hpu,_,_⟩ _=>?_
  exact held.step h.c.masks.l.st.lay hpu (mem_fixed (by simp))

theorem init_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (held : Held p f s)
    (h : LazyChallenge p S σ t s) :
    WP isa (.block kInit) s fun u=>LazyIZ p S σ t 0 u ∧ Held p f u := by
  refine both (lazyChecksInit_ok hp hc h) ?_
  refine ksChk_spec hc fun c4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>?_
  have hk := kwInitChk_ok hp
  simp only [kwInitChk,Bool.and_eq_true,decide_eq_true_eq] at hk
  have b : LazyKW p S σ t s :=
    ⟨h.c.masks.l,h.ct,h.challenge,h.sampled,⟨chal_of hp h.sampled,hk.2⟩,h.win⟩
  rw [WP.block_append_iff]
  refine WP.mono_syms (lazyFlagInit s) fun u ⟨hu,_⟩ hsu=>?_
  have hpu : PPostB S s u [] := postB24 hu []
  have bu := b.step hpu hsu hk.1.1 (by simp)
  have ru := held.step b.l.st.lay hpu (mem_fixed (by simp))
  refine WP.mono_syms (setQ_ok bu.l.st.lay (by decide) (by decide) c4 (by decide))
    fun v ⟨hpv,_,_⟩ _=>?_
  exact ru.step bu.l.st.lay hpv (mem_fixed (by simp))

theorem ones_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hc : ksChk p=true) (held : Held p f s)
    (h : LazyIH p S σ t p.k s) :
    WP isa (.block (onesOk p)) s fun u=>LazyKO p S σ t u ∧ Held p f u := by
  refine both (lazyOnesOk_ok hc h) ?_
  refine ksChk_spec hc fun _ _ _ _ c8 _ _ _ _ _ _ _ _ _ _ _ hω _ _ _ _ _=>?_
  refine WP.mono_syms (onesOk_run p hω s (h.1.b.l.st.lay.inR c8))
    fun u ⟨⟨_,hm⟩,k⟩ _=>?_
  have hpu : PPostB S s u [] := postB_of_keep k (by decide) (by rw [hm]; exact Frame.refl _ _)
  exact held.step h.1.b.l.st.lay hpu (mem_fixed (by simp))

theorem branch_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (held : Held p f s)
    (h : LazyKO p S σ t s) :
    WP isa (ifOkElse (.block (setQ (sc oCNT) 1)) (.block (kapAdd p))) s fun u=>
      (LazyEP p S σ t u ∨ LazyEF p S σ t u) ∧ Held p f u := by
  refine both (lazyKBranch_ok hp hc h) ?_
  refine ksChk_spec hc fun _ _ _ _ _ c9 c10 _ _ _ _ _ _ _ _ _ _ hl _ _ _ c23=>?_
  have L := h.b.l.st.lay
  refine ifOkElse_ok (fun _=>?_) fun _=>?_
  · refine WP.mono_syms (setQ_ok L (by decide) (by decide) c9 (by decide)) fun u ⟨hpu,_,_⟩ _=>?_
    exact held.step L hpu (mem_fixed (by simp))
  · refine WP.mono_syms (kapAdd_ok p hl s (L.inW c10) (L.inR c23)) fun u ⟨hm,k⟩ _=>?_
    have hf : Frame [⟨pa s (sc oKAP),8⟩] s.mem u.mem := by
      rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    have hpu : PPostB S s u [(sc oKAP,8)] := postB_of_keep k (by decide) hf
    exact held.step L hpu (mem_fixed (by simp))

/-- Early rejection preserves the look-ahead mask just like the final
rejection branch. -/
theorem reject_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (held : Held p f s)
    (h : LazyIL p S σ t s)
    (sampled : (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ*t))).isSome)
    (fail : ¬ PassV p σ (p.ℓ*t)) (flag : s.gpr .x24=0) :
    WP isa (.block (kapAdd p)) s fun u=>LazyEF p S σ t u ∧ Held p f u := by
  refine both (lazyReject_ok hp hc h sampled fail flag) ?_
  refine ksChk_spec hc fun _ _ _ _ _ _ c10 _ _ _ _ _ _ _ _ _ _ hl _ _ _ c23=>?_
  have L := h.st.lay
  refine WP.mono_syms (kapAdd_ok p hl s (L.inW c10) (L.inR c23)) fun u ⟨hm,k⟩ _=>?_
  have hf : Frame [⟨pa s (sc oKAP),8⟩] s.mem u.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hpu : PPostB S s u [(sc oKAP,8)] := postB_of_keep k (by decide) hf
  exact held.step L hpu (mem_fixed (by simp))

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

end

/-! ### `MlDsa.AArch64.Sign.CachedChecksZVector`, which only this module used -/

section

/-! ## From `CachedChecksZ.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
variable {f : VG.AArch64.State → Prop}
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Proof.MlDsa.AArch64.Optimized

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedChecksZVector.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
variable {f : VG.AArch64.State → Prop}
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
open VG.Proof.MlDsa.AArch64.Optimized

theorem optimizedZ_held_ok {p : Params} {S : Nat} {σ s : State} {t r : Nat}
    (hp : Ok3 p) (hr : r<p.ℓ) (held : Held p f s) (h : LazyIZ p S σ t r s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.zR p r) s (fun u => LazyIZ p S σ t (r+1) u ∧ Held p f u) := by
  have hc := optimizedZChk_ok hp r hr
  simp only [optimizedZChk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyr,hcr⟩,hyw⟩,hsep⟩,hb⟩,zp⟩,yp⟩,zz⟩,yz⟩,ze⟩,ye⟩,hwp⟩,hcs⟩,ho1⟩,ho2⟩ := hc
  obtain ⟨h,hflag,hodd⟩ := h
  unfold Impl.MlDsa.AArch64.Sign.Optimized.zR
  refine WP.seq (WP.mono_syms (challengeProduct_ok h.b (by omega_using [hr]) hcs hodd) fun a ⟨hpa,h24a,hprod,ha'⟩ hsa => ?_)
  have ra := held.step h.b.l.st.lay hpa (mem_fixed (by simp))
  have ha := h.step hpa hsa zp yp hwp
  have hy : PolyIs a.mem (pa a (yP p r)) (Yv p σ (p.ℓ*t) r) := by
    have hv := ha.y 0 (by omega_using [hr])
    simpa only [Nat.add_zero] using hv
  have hraw : RawPolyIs a.mem (pa a (prodP r))
      (nttInv (multiplyNTT (VG.Proof.MlDsa.Sign.chF (cV p σ (p.ℓ*t))) (S1v p σ r))) := hprod.raw
  have ready := addNormReady_layout ha.b.l.st.lay hyr hcr hyw hsep hy.1 hraw.1 hb.1 hb.2
  refine WP.seq (WP.mono_syms (addNormAt_field_layout ha.b.l.st.lay hyr hcr ready hy hraw)
    fun b ⟨hpb,h24b,hz,hret⟩ hsb => ?_)
  have rb := ra.step ha.b.l.st.lay hpb (mem_z hr)
  have hz' : SignedPl b (yBase p+r) (Zv p σ (p.ℓ*t) r) (-(q:Int)+1) ((q:Int)-1) := by
    change SignedPolyIs b.mem (pa b (yP p r)) _ _ _
    rw [hpb.pa (ha.b.l.st.lay.ptrBs hyr)]
    exact hz
  simp only [zfam,Bool.and_eq_true] at zz
  have hbstate : LazyIZb p S σ t (r+1) b :=
    ⟨ha.b.step hpb hsb zz.1.1.1 (by simpa using hyw),
      (ha.z.keep ha.b.l.st.lay hpb zz.1.1.2).snoc hz',
      (ha.y.shift hr).keep ha.b.l.st.lay hpb yz,
      ha.w.keep ha.b.l.st.lay hpb zz.1.2,(ha.b.l.st.lay.keepW hpb zz.2).trans ha.ones⟩
  refine WP.mono_syms (and24_ok b) fun c ⟨hkc,hflagc⟩ hsc => ?_
  have hpc : PPostB S b c [] := postB24 hkc []
  refine ⟨⟨hbstate.step hpc hsc ze ye (by simp),?_,
      (ha'.keep ha.b.l.st.lay hpb ho1).keep hbstate.b.l.st.lay hpc ho2⟩,
    rb.step hbstate.b.l.st.lay hpc (mem_fixed (by simp))⟩
  rw [hflagc,bit_and (h24b.trans (h24a.trans hflag)) hret]
  exact bit_congr forall_lt_succ

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

end

end

/-! ## From `CachedLoopFrame.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sign
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
variable {f : State → Prop}

/-- Sampling writes only the challenge and SHAKE work buffers, retaining the
next iteration's cached odd mask even when sampling exhausts its bound. -/
theorem ball_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) (hc : bChk p=true) {σ s : State} {t : Nat}
    (held : Held p f s) (h : LazyIC p S σ t s) :
    WP isa (ballAt P (cLen p) p.τ cP) s fun u=>LazyIB p S σ t u ∧ Held p f u := by
  refine both (lazyBall_ok hP hp hc h) ?_
  simp only [bChk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1,_⟩,_⟩,hbp⟩ := hc
  refine WP.mono_syms (ballCall_ok hP h.c.masks.l.st.lay hbp c1)
    fun u ⟨hpu,_,_,_,_⟩ _=>?_
  exact held.step h.c.masks.l.st.lay hpu (mem_fixed (by simp))

/-- The bounded-sampling failure path changes only the flag and loop counter. -/
theorem ballFailure_ok {S : Nat} {p : Params} (hp : Ok3 p) (hc : lChk p=true)
    {σ s : State} {t : Nat} (held : Held p f s)
    (h : LazyIB p S σ t s) (h0 : (s.gpr .x0).setWidth 32=0) :
    WP isa (.block (([.movz .x .x24 0 0] : List Instr)++setQ (sc oCNT) 1)) s fun u=>
      LazyEB p S σ t u ∧ Held p f u := by
  refine both (lazyBallFailure_ok hp hc h h0) ?_
  simp only [lChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,k0⟩,_⟩,_⟩,_⟩ := hc
  have hz : WP isa (.block [.movz .x .x24 0 0]) s fun u=>
      VG.Proof.MlKem.AArch64.Only [.x24] s u ∧ u.gpr .x24=0 := by
    refine VG.Proof.MlKem.AArch64.wp_movz fun u hu hv=>VG.Proof.MlKem.AArch64.wp_nil ⟨hu,hv⟩
  rw [WP.block_append_iff]
  refine WP.mono_syms hz fun u ⟨hu,_⟩ hy=>?_
  have hpu : PPostB S s u [] := postB24 hu []
  have ku := h.c.masks.l.k.step hpu hy k0 (by simp)
  have ru := held.step h.c.masks.l.st.lay hpu (mem_fixed (by simp))
  refine WP.mono_syms (setQ_ok ku.d.im.st.lay (by decide) (by decide) w1 (by decide))
    fun v ⟨hpv,_,_⟩ _=>?_
  exact ru.step ku.d.im.st.lay hpv (mem_fixed (by simp))

/-- Counter decrement retains the cached polynomial on every loop outcome:
accepted, rejected, or bounded-sampling failure. -/
theorem decEnd_ok {S : Nat} {p : Params} (hp : Ok3 p) (hparam : ParamsOk p)
    (hc : lChk p=true) {σ s : State} {t : Nat} (held : Held p f s)
    (h : LazyEP p S σ t s ∨ LazyEF p S σ t s ∨ LazyEB p S σ t s) :
    WP isa (.block cntDec) s fun u=>LazyLP p S σ t u ∧ Held p f u := by
  refine both (lazyDecEnd hp hparam hc h) ?_
  simp only [lChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1,r1⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hc
  have hk : LazyIK p S σ s := by rcases h with h|h|h <;> exact h.k
  have L := hk.d.im.st.lay
  refine WP.mono_syms (cntDec_ok s (L.inW w1) (L.inR r1)) fun u ⟨⟨hm,_⟩,k⟩ _=>?_
  have hf : Frame [⟨pa s (sc oCNT),8⟩] s.mem u.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hpu : PPostB S s u [(sc oCNT,8)] := postB_of_keep k (by decide) hf
  exact held.step L hpu (mem_fixed (by simp))

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedChecksLow.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
variable {f : VG.AArch64.State → Prop}
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Proof.MlDsa.AArch64.Optimized

theorem optimizedR0_held_ok {p : Params} {S : Nat} {σ s : State} {t i : Nat}
    (hp : Ok3 p) (hi : i<p.k) (held : Held p f s) (h : LazyIR p S σ t i s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.r0R p i) s (fun u=>LazyIR p S σ t (i+1) u ∧ Held p f u) := by
  have hc := optimizedR0Chk_ok hp i hi
  simp only [optimizedR0Chk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cl,hgb⟩,rp⟩,wp⟩,rr⟩,wr⟩,re⟩,we⟩,hwp⟩,hcs⟩,ho1⟩,ho2⟩ := hc
  simp only [subLowNormChk,Bool.and_eq_true] at cl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwr,hcr⟩,hlr⟩,hww⟩,hwl⟩,hwc⟩,hwo⟩,hco⟩,_⟩ := cl
  obtain ⟨h,hflag,hodd⟩ := h
  unfold Impl.MlDsa.AArch64.Sign.Optimized.r0R
  refine WP.seq (WP.mono_syms (challengeProduct_ok h.b (by omega_using [hi]) hcs hodd) fun a ⟨hpa,h24a,hprod,ha'⟩ hsa => ?_)
  have ra := held.step h.b.l.st.lay hpa (mem_fixed (by simp))
  have ha := h.step hpa hsa rp wp hwp
  have hw : PolyIs a.mem (pa a (wP p i)) (Wv p σ (p.ℓ*t) i) := by
    have hv := ha.w 0 (by omega_using [hi])
    simpa only [Nat.add_zero] using hv
  have hraw : RawPolyIs a.mem (pa a (prodP (p.ℓ+i))) (nttInv (multiplyNTT
      (VG.Proof.MlDsa.Sign.chF (cV p σ (p.ℓ*t))) (S2v p σ i))) := by
    rw [← SKv_s2]; exact hprod.raw
  have ready := subLowNormReady_layout ha.b.l.st.lay hwr hcr hlr hww hwl hwc hwo hco
    hw.1 hprod.small hgb.1 hgb.2.1 hgb.2.2
  refine WP.seq (WP.mono_syms (subLowNormAt_field_layout ha.b.l.st.lay hwr hcr hlr ready hw hraw)
    fun b ⟨hpb,h24b,hhigh,hlow,hret⟩ hsb => ?_)
  have rb := ra.step ha.b.l.st.lay hpb (mem_low hi)
  have high' : NatPl b (wBase p+i) (WHighv p σ (p.ℓ*t) i) := by
    change NatPolyIs b.mem (pa b (wP p i)) _
    rw [hpb.pa (ha.b.l.st.lay.ptrBs hwr)]
    exact hhigh
  have low' : SignedPl b (5+i) (R0v p σ (p.ℓ*t) i) (-(p.γ₂:Int)) p.γ₂ := by
    change SignedPolyIs b.mem (pa b (hP i)) _ _ _
    rw [hpb.pa (ha.b.l.st.lay.ptrBs hlr)]
    exact hlow
  simp only [lazyRfam,Bool.and_eq_true] at rr
  have hbstate : LazyIRb p S σ t (i+1) b :=
    ⟨ha.b.step hpb hsb rr.1.1.1.1 (by simpa using And.intro hww hwl),
      ha.z.keep ha.b.l.st.lay hpb rr.1.1.1.2,
      (ha.high.keep ha.b.l.st.lay hpb rr.1.1.2).snoc high',
      (ha.low.keep ha.b.l.st.lay hpb rr.1.2).snoc low',
      (ha.w.shift hi).keep ha.b.l.st.lay hpb wr,(ha.b.l.st.lay.keepW hpb rr.2).trans ha.ones⟩
  refine WP.mono_syms (and24_ok b) fun c ⟨hkc,hflagc⟩ hsc => ?_
  have hpc : PPostB S b c [] := postB24 hkc []
  refine ⟨⟨hbstate.step hpc hsc re we (by simp),?_,
      (ha'.keep ha.b.l.st.lay hpb ho1).keep hbstate.b.l.st.lay hpc ho2⟩,
    rb.step hbstate.b.l.st.lay hpc (mem_fixed (by simp))⟩
  rw [hflagc,bit_and (h24b.trans (h24a.trans hflag)) hret]
  exact bit_congr ⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,forall_lt_succ.mp ⟨b,c⟩⟩,
    fun ⟨a,b⟩=>⟨⟨a,(forall_lt_succ.mpr b).1⟩,(forall_lt_succ.mpr b).2⟩⟩


end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedChecksHints.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
variable {f : VG.AArch64.State → Prop}
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc seqR)
open VG.Proof.MlDsa.AArch64.Optimized

theorem hintVector_held_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (held : Held p f s) (h : LazyIH p S σ t 0 s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.hintVector p) s fun u =>
      LazyIH p S σ t p.k u ∧ Held p f u := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.hintVector
  simpa only [Nat.zero_add] using seqR_ok (I:=fun j s=>LazyIH p S σ t j s ∧ Held p f s) p.k 0
    (fun j _ hj s hs=>by
      have hi : j<p.k := by omega_using [hj]
      exact WP.mono (hintStep_writes hp hi hs.1) fun u ⟨hu,a,⟨hpa,_⟩,La,hpu,_⟩=>
        ⟨hu,(hs.2.step hs.1.1.b.l.st.lay hpa (mem_hint hi)).step La hpu (mem_fixed (by simp))⟩) s ⟨h,held⟩

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedChecksCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- What an attempt leaves for the next is retained through every response and hint check.
The frame comes from each callee's actual writes, including its bounded work
area, rather than the overall signer's writable scratch region. -/
theorem checks_ok {p : Params} {S : Nat} {σ s : State} {t : Nat} {f : State → Prop}
    (hp : Ok3 p) (hc : ksChk p=true)
    (h : LazyIB p S σ t s) (h1 : (s.gpr .x0).setWidth 32=1)
    (kept : Kept p f) (cache : f s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) s fun u=>
      (LazyEP p S σ t u ∨ LazyEF p S σ t u) ∧ f u := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks
  refine WP.seq (WP.seq (WP.mono (challenge_ok hp ⟨kept,cache⟩ h h1) fun a ha=>?_))
  refine WP.seq (WP.mono (init_ok hp hc ha.2 ha.1) fun b hb=>?_)
  refine WP.mono (seqOk_ok (I:=fun r u=>LazyIZ p S σ t r u ∧ Held p f u) p.ℓ 0
    (fun r _ hr s h=>optimizedZ_held_ok hp (by omega_using [hr]) h.2 h.1) b hb) fun c ⟨nz,_,hnz,hz,hdz⟩=>?_
  rw [Nat.zero_add] at hnz hdz
  have zflag:=LazyIZ.done hnz hz.1 hdz
  refine ifOkElse_ok (fun hzpass=>?_) fun hzfail=>?_
  · have he:nz=p.ℓ:=hdz.resolve_right hzpass
    subst he
    refine WP.seq (WP.mono (seqOk_ok (I:=fun r u=>LazyIR p S σ t r u ∧ Held p f u) p.k 0
      (fun r _ hr s h=>optimizedR0_held_ok hp (by omega_using [hr]) h.2 h.1) c ⟨lazyIR_of_IZ hz.1,hz.2⟩)
      fun d ⟨nr,_,hnr,hr,hdr⟩=>?_)
    rw [Nat.zero_add] at hnr hdr
    have rflag:=LazyIR.done hnr hr.1 hdr
    refine ifOkElse_ok (fun hrpass=>?_) fun hrfail=>?_
    · have he:nr=p.k:=hdr.resolve_right hrpass
      subst he
      refine WP.seq (WP.mono (hintVector_held_ok hp hr.2 (lazyIH_of_IR hr.1)) fun e he=>?_)
      refine WP.seq (WP.mono (ones_ok hc he.2 he.1) fun a ha=>?_)
      exact WP.mono (branch_ok hp hc ha.2 ha.1) fun u hu=>⟨hu.1,hu.2.cache⟩
    · have flag : d.gpr .x24=0 := by
        rw [rflag]; exact bit_zero.mpr (fun h=>(bit_ne.mpr h) (by rw [←rflag]; exact hrfail))
      have fail : ¬ PassV p σ (p.ℓ*t) := by
        intro hpass
        exact (bit_ne.mpr (show ZOk p σ (p.ℓ*t) ∧ R0Ok p σ (p.ℓ*t) from ⟨hpass.1,hpass.2.1⟩))
          (by rw [←rflag]; exact hrfail)
      exact WP.mono (reject_ok hp hc hr.2 hr.1.1.b.l hr.1.1.b.sampled fail flag)
        fun _ hu=>⟨.inr hu.1,hu.2.cache⟩
  · have flag : c.gpr .x24=0 := by
      rw [zflag]; exact bit_zero.mpr (fun h=>(bit_ne.mpr h) (by rw [←zflag]; exact hzfail))
    have fail : ¬ PassV p σ (p.ℓ*t) := by
      intro hpass
      exact (bit_ne.mpr hpass.1) (by rw [←zflag]; exact hzfail)
    exact WP.mono (reject_ok hp hc hz.2 hz.1.1.b.l hz.1.1.b.sampled fail flag)
      fun _ hu=>⟨.inr hu.1,hu.2.cache⟩

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedLoopCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- What attempt `t` at signing finds in memory, which the one before leaves for it. -/
structure Carry (p : Params) where
  held : State → Nat → State → Prop
  kept : ∀σ t,CachedChecks.Kept p (held σ t)
  congr : ∀{σ τ t s},rppOf p σ=rppOf p τ → held σ t s → held τ t s

/-- A commitment which takes what the attempt before left, and leaves it for the next. -/
def CommitCorrect (commit : Prog isa) (p : Params) (S : Nat) (C : Carry p) : Prop :=
  ∀σ s t,LazyIL p S σ t s → C.held σ t s →
    WP isa commit s fun u=>LazyIC p S σ t u ∧ C.held σ (t+1) u

theorem iter_ok {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) (hcommit : CommitCorrect commit p S C)
    {σ s : State} {t : Nat} (h : LazyIL p S σ t s) (held : C.held σ t s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      s fun u=>LazyLP p S σ t u ∧ C.held σ (t+1) u := by
  unfold Impl.MlDsa.AArch64.Sign.Cached.iter
  refine WP.seq (WP.mono (hcommit σ s t h held) fun a ⟨ha,ca⟩=>?_)
  refine WP.seq (WP.mono (CachedChecks.ball_ok hP hp (bChk_ok hp) ⟨C.kept σ (t+1),ca⟩ ha) fun b ⟨hball,rb⟩=>?_)
  refine WP.seq (WP.ite (M:=isa) _ (eval_w0 b) (fun he=>?_) fun he=>?_)
  · have h1 : (b.gpr .x0).setWidth 32=1 := by
      rcases hball.r01 with e|e
      · rw [e] at he; exact absurd he (by decide)
      · exact e
    refine WP.mono (CachedChecks.checks_ok hp (ksChk_ok hp) hball h1 rb.kept rb.cache)
      fun u ⟨hu,cu⟩=>?_
    exact WP.mono (CachedChecks.decEnd_ok hp (paramsOk hp) (lChk_ok hp) ⟨rb.kept,cu⟩
      (hu.elim .inl (fun h=>.inr (.inl h)))) fun v hv=>⟨hv.1,hv.2.cache⟩
  · refine WP.mono (CachedChecks.ballFailure_ok hp (lChk_ok hp) rb hball (by simpa using he))
      fun u ⟨hu,ru⟩=>?_
    exact WP.mono (CachedChecks.decEnd_ok hp (paramsOk hp) (lChk_ok hp) ru (.inr (.inr hu)))
      fun v hv=>⟨hv.1,hv.2.cache⟩

/-- The attempts, each with what the one before left, kept through all checks and
the counter decrement. -/
theorem loop_ok {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) (hcommit : CommitCorrect commit p S C)
    {σ s : State} (h : LazyIL p S σ 0 s) (held : C.held σ 0 s) :
    WP isa (.loop (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      (.nonzero .x .x9)) s (LazyXS p S σ) := by
  refine WP.loop (M:=isa)
    (fun n s=>∃t,n=814-t ∧ LazyIL p S σ t s ∧ C.held σ t s)
    (fun n s ⟨t,hn,hs,cs⟩=>?_) 814 s ⟨0,rfl,h,held⟩
  refine WP.mono (iter_ok hP hp hcommit hs cs) fun u ⟨hu,cu⟩=>?_
  rcases hu with ⟨hz,hi⟩|⟨hz,hx⟩
  · exact .inr ⟨by rw [eval_x9]; simpa using hz,814-(t+1),by have := hs.t_lt; omega_arith,
      t+1,rfl,hi,cu⟩
  · exact .inl ⟨by rw [eval_x9,hz]; rfl,hx⟩

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

end

end


@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- The odd mask of the next attempt, which the first samples itself. -/
def oddMask {p : Params} (hp : Ok3 p) : Carry p where
  held σ t s := t=0 ∨ Mask p σ t s
  kept _ _ := fun hw L hP h=>h.imp id fun h=>L.keepPoly hP (CachedChecks.kept_at (C:=(t4P,1024)) (by rcases hp with rfl|rfl|rfl <;> decide) hw) h
  congr hr h := by simpa only [Mask,Yv,hr] using h

theorem commit_correct {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : p=mlDsa65 ∨ p=mlDsa87) (hp3 : Ok3 p) :
    CommitCorrect (Impl.MlDsa.AArch64.Sign.Cached.commit P p) p S (oddMask hp3) := by
  intro σ s t h hm
  exact WP.mono (commit_ok hP hp h hm) fun u ⟨hu,hm⟩=>⟨hu,.inr hm⟩

theorem signLoop_concrete_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : p=mlDsa65 ∨ p=mlDsa87)
    {σ s : State} (h : LazyIK p S σ s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Cached.signLoop P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      s (LazyXS p S σ) := by
  have hp3 : Ok3 p := by rcases hp with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
  unfold Impl.MlDsa.AArch64.Sign.Cached.signLoop
  exact WP.seq (WP.mono (lazyLoopInit_ok (lChk_ok hp3) h)
    fun a ha=>loop_ok hP hp3 (commit_correct hP hp hp3) ha (.inl rfl))

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

end

/-! ## From `CachedRestTiming.lean` -/

@[expose] public section

/-! ## From `CachedLoopCache.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- What is held does not depend on the initial state that witnesses the key's
invariant: all of them have the same private mask seed. -/
def CacheHeld {p : Params} (C : Carry p) (S t : Nat) (s : State) : Prop :=
  ∀σ,LazyIK p S σ s → C.held σ t s

theorem cacheHeld_of {p : Params} {C : Carry p} {S : Nat} {σ s : State} {t : Nat}
    (hk : LazyIK p S σ s) (h : C.held σ t s) : CacheHeld C S t s :=
  fun _ hτ=>C.congr (hk.rpp.symm.trans hτ.rpp) h

theorem LazyLP.key {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (h : LazyLP p S σ t s) : LazyIK p S σ s := by
  rcases h with ⟨_,h⟩|⟨_,h⟩ <;> exact h.k

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedDepth.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Message
open VG VG.AArch64

theorem cachedCommit_dle (v : Proof.Sha3.AArch64.Permutation)
    {p : Spec.MlDsa.Params} (hp3 : p=Spec.MlDsa.mlDsa65∨p=Spec.MlDsa.mlDsa87) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.Cached.commit (Sign.primsWith v.callee) p) := by
  have C := Sign.prims_okWith (keccak := v)
  have hm := DLe.of_fd C.expandMask.fd C.expandMask.nd
  have hm2 := DLe.of_fd C.expandMaskPair.fd C.expandMaskPair.nd
  have hn : DLe 5 Impl.MlDsa.AArch64.Optimized.Ntt.outNtt := ⟨by decide +kernel, by lit_decide⟩
  have hd : DLe 5 (Impl.MlDsa.AArch64.Optimized.DotInverse.staticCode p.ℓ) := by
    rcases hp3 with rfl|rfl <;> exact ⟨by decide +kernel, by lit_decide⟩
  have hh : DLe 5 ((Sign.primsWith v.callee).highPack p.γ₂) := by
    rcases hp3 with rfl|rfl <;>
    (dsimp only [Sign.primsWith,Impl.MlDsa.AArch64.Optimized.W1.highPack]; dle_tac)
  have hc : DLe 5 Impl.MlDsa.AArch64.Sign.CommitTail.code := ⟨by decide +kernel, by lit_decide⟩
  unfold Impl.MlDsa.AArch64.Sign.Cached.commit
  dle_tac

theorem cachedSignLoop_dle (v : Proof.Sha3.AArch64.Permutation)
    {p : Spec.MlDsa.Params} (hp : p=Spec.MlDsa.mlDsa65∨p=Spec.MlDsa.mlDsa87) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.Cached.signLoop (Sign.primsWith v.callee) p
      (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) := by
  have hc := cachedCommit_dle v hp
  have hb := pairedBall_dle v p
  have hk := pairedChecks_dle (.inr hp)
  unfold Impl.MlDsa.AArch64.Sign.Cached.signLoop Impl.MlDsa.AArch64.Sign.Cached.iter
  dle_tac

end VG.Proof.MlDsa.AArch64.Message

end

/-! ## From `CachedCorrect.lean` -/

/-! ## From `CachedHashTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (callAt sc)
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Sign.Cached (hashArgs)

theorem hashCall_tr {p : Params} {S : Nat} {n : String} {c : Prog isa} {k : Contract isa} (C : CalleeOk S c k)
    {P : State → State → Prop}
    (hP : ∀ x y x1 y1, P x y → Args (hashArgs p) x x1 → Args (hashArgs p) y y1 → ∃ rd wr : List Region,
      k.pre (x1.callEntry.withRegions rd wr) ∧ k.pre (y1.callEntry.withRegions rd wr) ∧
      k.ditFree.pub (x1.callEntry.withRegions rd wr) (y1.callEntry.withRegions rd wr) ∧
      Covers (rd ++ wr) (x.rd ++ x.wr) ∧ Covers wr x.wr ∧
      Covers (rd ++ wr) (y.rd ++ y.wr) ∧ Covers wr y.wr) :
    RelCT isa P (callAt n c (hashArgs p)) fun _ _ => True :=
  RelCT.seq (RelCT.postDep (Q := fun x1 y1 => ∃ x y, P x y ∧ Args (hashArgs p) x x1 ∧ Args (hashArgs p) y y1)
      (block_nomem_tr (glue_nomem (hashArgs p))) (fun x y _ => ⟨hashGlue_ok p x, hashGlue_ok p y⟩)
      fun x y _ _ hp h1 h2 => ⟨x, y, hp, h1, h2⟩)
    (RelCT.mono (RelCT.exists_ (P := fun (a : List Region × List Region) (x1 y1 : State) =>
        k.pre (x1.callEntry.withRegions a.1 a.2) ∧ k.pre (y1.callEntry.withRegions a.1 a.2) ∧
        k.ditFree.pub (x1.callEntry.withRegions a.1 a.2) (y1.callEntry.withRegions a.1 a.2) ∧
        Covers (a.1 ++ a.2) (x1.rd ++ x1.wr) ∧ Covers a.2 x1.wr ∧
        Covers (a.1 ++ a.2) (y1.rd ++ y1.wr) ∧ Covers a.2 y1.wr)
      fun a => RelCT.call (k := k.ditFree) C.correct C.ct a.1 a.2 fun _ _ h => h)
      (fun x1 y1 ⟨x, y, hp, h1, h2⟩ => by
        obtain ⟨rd, wr, p₁, p₂, pub, c₁, w₁, c₂, w₂⟩ := hP x y x1 y1 hp h1 h2
        exact ⟨(rd, wr), p₁, p₂, pub, by rw [h1.2.rd, h1.2.wr]; exact c₁, by rw [h1.2.wr]; exact w₁,
          by rw [h2.2.rd, h2.2.wr]; exact c₂, by rw [h2.2.wr]; exact w₂⟩)
      fun _ _ h => h)

theorem hashRegions_eq {p : Params} {x y : State} (e : SameB x y) :
    hashReads p x=hashReads p y ∧ hashWrites p x=hashWrites p y := by
  simp only [hashReads,hashWrites]
  rw [e.pa (p:=(.x27,0)) (by decide),e.pa (p:=sc oW1) (by decide),
    e.pa (p:=sc oMS) (by decide),e.pa (p:=sc oCT) (by decide),
    e.pa (p:=t1P) (by decide),e.pa (p:=t4P) (by decide)]
  exact ⟨rfl,rfl⟩

theorem hashReady_tr {p : Params} (hp : p=mlDsa65 ∨ p=mlDsa87)
    {S : Nat} (hS : S<2^64) {P : State→State→Prop}
    (hP : ∀x y,P x y→Lay S (sgR p) (sgW p) x ∧ Lay S (sgR p) (sgW p) y ∧ SameB x y) :
    RelCT isa P (callAt "vg_mldsa_commit_tail"
      Impl.MlDsa.AArch64.Sign.CommitTail.code (hashArgs p))
      fun _ _=>True := by
  have C : CalleeOk S Impl.MlDsa.AArch64.Sign.CommitTail.code
      (commitTailContract abi (p.k*w1Len p) (cLen p) S) := by
    rcases hp with rfl|rfl
    · exact CommitTail.callee65 hS
    · exact CommitTail.callee87 hS
  refine hashCall_tr C fun x y x1 y1 hxy hx hy => ?_
  obtain ⟨Lx,Ly,e⟩ := hP x y hxy
  obtain ⟨hr,hw⟩ := hashRegions_eq (p:=p) e
  refine ⟨hashReads p x,hashWrites p x,hash_pre hp Lx hx,?_,?_,
    (hash_cov hp Lx).1,(hash_cov hp Lx).2,?_,?_⟩
  · rw [hr,hw]; exact hash_pre hp Ly hy
  · sig_pub [commitTailContract,commitTailSig,AArch64.abi,AArch64.argRegs]
    rw [hx.ptr (r:=.x0) (p:=(.x27,0)) (by simp [hashArgs]),
      hx.ptr (r:=.x1) (p:=sc oW1) (by simp [hashArgs]),
      hx.ptr (r:=.x2) (p:=sc oCT) (by simp [hashArgs]),
      hx.ptr (r:=.x3) (p:=t1P) (by simp [hashArgs]),
      hx.ptr (r:=.x4) (p:=sc oMS) (by simp [hashArgs]),
      hx.ptr (r:=.x6) (p:=t4P) (by simp [hashArgs]),hx.imm (r:=.x7) (v:=Impl.MlDsa.AArch64.Sign.CommitTail.permutations (p.k*w1Len p)) (by simp [hashArgs]),
      hy.ptr (r:=.x0) (p:=(.x27,0)) (by simp [hashArgs]),
      hy.ptr (r:=.x1) (p:=sc oW1) (by simp [hashArgs]),
      hy.ptr (r:=.x2) (p:=sc oCT) (by simp [hashArgs]),
      hy.ptr (r:=.x3) (p:=t1P) (by simp [hashArgs]),
      hy.ptr (r:=.x4) (p:=sc oMS) (by simp [hashArgs]),
      hy.ptr (r:=.x6) (p:=t4P) (by simp [hashArgs]),hy.imm (r:=.x7) (v:=Impl.MlDsa.AArch64.Sign.CommitTail.permutations (p.k*w1Len p)) (by simp [hashArgs]),Args.sp hx,Args.sp hy]
    exact ⟨e.2,e.pa (by decide),e.pa (by decide),e.pa (by decide),
      e.pa (by decide),e.pa (by decide),e.pa (by decide),rfl⟩
  · rw [hr,hw]; exact (hash_cov hp Ly).1
  · rw [hw]; exact (hash_cov hp Ly).2

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedSignTiming.lean` -/

/-! ## From `CachedHashSetupTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)

/-- Loading the nonce does not make its value public; only the scratch
address contributes to this straight-line block's trace. -/
theorem hashSetup_tr {p : Params} {S : Nat} {P : State→State→Prop}
    (hP : ∀x y,P x y→LRel S (sgR p) (sgW p) x y) :
    RelCT isa P (.block [.ldr .x .x9 .x26 oKAP,.addImm .x .x9 .x9 (2*p.ℓ-1)])
      fun _ _=>True :=
  lrel_tr (hc:=.block []) hP rfl

/-- The complete commitment-plus-cache call has no data-dependent trace. -/
theorem hash_tr {p : Params} (hp : p=mlDsa65 ∨ p=mlDsa87)
    {S : Nat} (hS : S<2^64) :
    RelCT isa (LRel S (sgR p) (sgW p)) (Impl.MlDsa.AArch64.Sign.Cached.hash p)
      fun _ _=>True := by
  have hp3 : Ok3 p := by rcases hp with rfl|rfl <;> simp [Ok3]
  have hr : inB (sgB p) (sc oKAP) 8=true := by rcases hp with rfl|rfl <;> decide
  have ht := seqL (p:=p) (D:=S) (I:=fun _=>True) (J:=fun _=>True)
    (hashSetup_tr (fun _ _ h=>h.1))
    (fun s L _=>WP.mono (hashSetup_run hp3 s (L.inR hr)) fun t ⟨hk,_⟩=>
      ⟨⟨[],postB_of_keep hk.keep (by decide) (by rw [hk.mem]; exact Frame.refl _ _)⟩,trivial⟩)
    (hashReady_tr hp hS (fun _ _ h=>⟨h.1.lx,h.1.ly,h.1.regs,h.1.sp⟩))
  exact RelCT.mono ht (fun _ _ h=>⟨h,trivial,trivial⟩) (fun _ _ h=>h)

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedConcreteCorrect.lean` -/

/-! ## From `CachedCommitmentTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- The cached digest call preserves the original strict signing relation while
producing both the current commitment and the next attempt's tail mask. -/
theorem hash_root_tr {p : Params} (hp : p=mlDsa65 ∨ p=mlDsa87)
    {S : Nat} (hS : S<2^64) {E : State→State→Prop} {t : Nat} :
    RelCT isa (RootRS p S E (LazyICh p S · t p.k))
      (Impl.MlDsa.AArch64.Sign.Cached.hash p)
      (RootRS p S E fun σ s=>LazyIC p S σ t s ∧ Mask p σ (t+1) s) := by
  apply liftRootT (fun _ _ h=>⟨h.c.masks.l.st,h.c.masks.l.k.d.roots⟩)
    (fun _ _ _ h=>hash_ok hp hS h)
  exact RelCT.mono (hash_tr hp hS) (fun _ _ h=>h.1) (fun _ _ h=>h)

/-- Cached commitment timing uses only the public attempt index; cached mask and
hash contents remain secret throughout the unchanged signing schedule. -/
theorem commit_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : p=mlDsa65 ∨ p=mlDsa87) {E : State→State→Prop} {t : Nat} :
    RelCT isa (RootRS p S E fun σ s=>LazyIL p S σ t s ∧ (t=0 ∨ Mask p σ t s))
      (Impl.MlDsa.AArch64.Sign.Cached.commit P p)
      (RootRS p S E fun σ s=>LazyIC p S σ t s ∧ Mask p σ (t+1) s) := by
  have hp3 : Ok3 p := by
    rcases hp with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  unfold Impl.MlDsa.AArch64.Sign.Cached.commit
  exact RelCT.seq (masks_tr hP hp) (RelCT.seq (lazyRows_tr hp3)
    (RelCT.seq (lazyPackRows_tr hP hp3) (hash_root_tr hp (by have := hP.sl; omega_using [this]))))

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedLoopTrace.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem iter_trace {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) {checks : Prog isa} (hchecks : PairedChecksCT p S checks)
    {t : Nat} (ht : t<814)
    (tr : RelCT isa (RootRS p S (LeakEq p t) fun σ s=>LazyIL p S σ t s ∧ C.held σ t s) commit
      (RootRS p S (LeakEq p t) (LazyIC p S · t))) :
    RelCT isa (RootRS p S (LeakEq p t) fun σ s=>LazyIL p S σ t s ∧ C.held σ t s)
      (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p checks) (LazyIX p S t) := by
  unfold Impl.MlDsa.AArch64.Sign.Cached.iter
  refine RelCT.seq tr (RelCT.seq (lazyBall_step_tr hP hp ht) ?_)
  refine RelCT.seq (R:=fun x y=>
      (RootRS p S (LeakEq p t) (fun σ s=>LazyEP p S σ t s ∨ LazyEF p S σ t s) x y ∧ True) ∨
      (RootRS p S (LeakEq p t) (LazyEB p S · t) x y ∧ True))
    (RelCT.ite ?_ ?_ ?_)
    (relOr (lazyEndPF_tr hp (paramsOk hp) (lChk_ok hp))
      (lazyEndB_tr hp (paramsOk hp) (lChk_ok hp)))
  · rintro x y ⟨_,he⟩; rw [eval_w0,eval_w0,he]
  · refine RelCT.mono (hchecks t ht) ?_ (fun _ _ h=>.inl ⟨h,trivial⟩)
    rintro x y ⟨⟨hr,eq⟩,hb⟩
    obtain ⟨⟨σ,τ,ps,pt,pub,he,hx,hy⟩,rs⟩ := hr
    have h1 := x0_one hx.r01 hb
    exact ⟨⟨σ,τ,ps,pt,pub,he,⟨hx,h1⟩,⟨hy,eq.symm.trans h1⟩⟩,rs⟩
  · have hf : RelCT isa (RootRS p S (LeakEq p t) fun σ s=>LazyIB p S σ t s ∧ (s.gpr .x0).setWidth 32=0)
        (.block (([.movz .x .x24 0 0] : List Instr)++setQ (VG.Impl.MlDsa.AArch64.Call.sc oCNT) 1))
        (RootRS p S (LeakEq p t) (LazyEB p S · t)) :=
      lazyBallFailure_tr hp (lChk_ok hp)
    refine RelCT.mono hf ?_ (fun _ _ h=>.inr ⟨h,trivial⟩)
    rintro x y ⟨⟨hr,eq⟩,hb⟩
    obtain ⟨⟨σ,τ,ps,pt,pub,he,hx,hy⟩,rs⟩ := hr
    have h0 := x0_zero hb
    exact ⟨⟨σ,τ,ps,pt,pub,he,⟨hx,h0⟩,⟨hy,eq.symm.trans h0⟩⟩,rs⟩

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedLoopTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- What is held is an invariant of each execution, not additional observable
information: the leakage relation is that of any attempt. -/
theorem iter_tr {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) (ok : CommitCorrect commit p S C)
    {t : Nat} (ht : t<814)
    (tr : RelCT isa (RootRS p S (LeakEq p t) fun σ s=>LazyIL p S σ t s ∧ C.held σ t s) commit
      (RootRS p S (LeakEq p t) (LazyIC p S · t))) :
    RelCT isa (RootRS p S (LeakEq p t) fun σ s=>LazyIL p S σ t s ∧ C.held σ t s)
      (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      (fun x y=>LazyIX p S t x y ∧ CacheHeld C S (t+1) x ∧ CacheHeld C S (t+1) y) := by
  have hchecks : PairedChecksCT p S (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) := by
    intro t ht
    apply lazyPairedChecks_tr hp (ksChk_ok hp) fun _ _ he=>leq_ct he ht
    intro σ τ he hs ht'
    exact leq_prefixAgree (paramsOk hp) he ht hs ht'
  intro x y tx ty x' y' hr ex ey
  obtain ⟨eq,hi⟩ := iter_trace hP hp hchecks ht tr _ _ _ _ _ _ hr ex ey
  obtain ⟨σ,τ,_,_,_,_,hx,hy⟩ := hr.1
  obtain ⟨_,u,eu,hu,cu⟩ := iter_ok hP hp ok hx.1 hx.2
  obtain ⟨_,v,ev,hv,cv⟩ := iter_ok hP hp ok hy.1 hy.2
  obtain ⟨_,rfl⟩ := Exec.det ex eu
  obtain ⟨_,rfl⟩ := Exec.det ey ev
  exact ⟨eq,hi,cacheHeld_of (LazyLP.key hu) cu,cacheHeld_of (LazyLP.key hv) cv⟩

theorem loop_tr {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) (ok : CommitCorrect commit p S C)
    (tr : ∀t,RelCT isa (RootRS p S (LeakEq p t) fun σ s=>LazyIL p S σ t s ∧ C.held σ t s) commit
      (RootRS p S (LeakEq p t) (LazyIC p S · t))) :
    RelCT isa (RootRS p S (LeakEq p 0) fun σ s=>LazyIL p S σ 0 s ∧ C.held σ 0 s)
      (.loop (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
        (.nonzero .x .x9)) (LazyOX p S) := by
  refine RelCT.mono (RelCT.loop (M:=isa)
    (fun n x y=>∃t,n=814-t ∧ RootRS p S (LeakEq p t)
      (fun σ s=>LazyIL p S σ t s ∧ C.held σ t s) x y)
    (fun n=>?_) 814)
    (fun _ _ h=>⟨0,rfl,h⟩) (fun _ _ h=>h)
  intro x y tx ty x' y' ⟨t,hn,hr⟩ ex ey
  have ht : t<814 := by obtain ⟨_,_,_,_,_,_,hx,_⟩ := hr.1; exact hx.1.t_lt
  obtain ⟨htr,hi,cx,cy⟩ := iter_tr hP hp ok ht (tr t) _ _ _ _ _ _ hr ex ey
  refine ⟨htr,by rw [eval_x9,eval_x9,hi.1],fun h=>hi.2.2 (x9_zero h),fun h=>?_⟩
  have hnxt := hi.2.1 (x9_ne h)
  obtain ⟨⟨σ,τ,ps,pt,pub,he,hx,hy⟩,rs⟩ := hnxt
  exact ⟨814-(t+1),by omega_using [hn, ht],t+1,rfl,
    ⟨⟨σ,τ,ps,pt,pub,he,⟨hx,cx σ hx.k⟩,⟨hy,cy τ hy.k⟩⟩,rs⟩⟩

theorem loopInit_tr {S : Nat} {p : Params} (hp : Ok3 p) :
    RelCT isa (RootRS p S (LeakEq p 0) (LazyIK p S))
      (.block (setQ (VG.Impl.MlDsa.AArch64.Call.sc oKAP) 0++setQ (VG.Impl.MlDsa.AArch64.Call.sc oCNT) 814))
      (RootRS p S (LeakEq p 0) fun σ s=>LazyIL p S σ 0 s) :=
  liftRootR (J:=fun σ s=>LazyIL p S σ 0 s)
    (fun _ _ _ h=>lazyLoopInit_ok (lChk_ok hp) h)
    (lrel_tr (fun _ _ h=>h.1.lrel (fun _ _ h=>h.d.im.st)) (by taint_decide))

theorem signLoop_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : p=mlDsa65 ∨ p=mlDsa87) :
    RelCT isa (RootRS p S (LeakEq p 0) (LazyIK p S))
      (Impl.MlDsa.AArch64.Sign.Cached.signLoop P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      (LazyOX p S) := by
  have hp3 : Ok3 p := by rcases hp with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
  unfold Impl.MlDsa.AArch64.Sign.Cached.signLoop
  refine RelCT.seq (loopInit_tr hp3) (RelCT.mono
    (loop_tr hP hp3 (commit_correct hP hp hp3) fun t=>?_)
    (fun _ _ h=>h.mono fun _ _ h=>⟨h,.inl rfl⟩) (fun _ _ h=>h))
  exact RelCT.mono (commit_tr hP hp) (fun _ _ h=>h) (fun _ _ h=>h.mono fun _ _ h=>h.1)

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedVerified.lean` -/

