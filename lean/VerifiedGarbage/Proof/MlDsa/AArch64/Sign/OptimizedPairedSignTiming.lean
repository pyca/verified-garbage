module

import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSignTiming
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLoop
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedInitialization
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedOutput
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseOCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.SignCT
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSignTiming
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLoop
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedInitialization
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedOutput
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseOCT
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.SignCT
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.TCB.Axioms
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedChecksCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEndTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseKCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedHints
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLoop
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedHintState
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEndTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedChecksCorrect
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseKCT
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedHints
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLoop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedHintState
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedHints
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZTiming
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedHints
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt

/-! ### `MlDsa.AArch64.Sign.OptimizedPairedLoopTiming`, which this module and modules that import it used -/

section

@[expose] public section

/-! ## From `OptimizedPairedBallTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem lazyBall_step_tr {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params}
    (h3 : Ok3 p) {t : Nat} (ht : t<814) :
    RelCT isa (RootRS p D (LeakEq p t) (LazyIC p D · t))
      (ballAt P (cLen p) p.τ cP) fun x y=>RootRS p D (LeakEq p t) (LazyIB p D · t) x y ∧
        (x.gpr .x0).setWidth 32=(y.gpr .x0).setWidth 32 := by
  have hc2 := bChk_ok h3
  have hc2' := hc2
  simp only [bChk,Bool.and_eq_true,decide_eq_true_eq] at hc2'
  obtain ⟨⟨⟨c1,_⟩,_⟩,hbp⟩ := hc2'
  refine RelCT.mono (liftRootQ (G := fun _ _=>True) (J := fun σ s=>LazyIB p D σ t s) (F := fun _ _=>True)
    (fun _ _ _ h=>WP.mono (lazyBall_ok hP h3 hc2 h) fun _ h=>⟨h,trivial⟩)
    (RelCT.mono (ballCall_tr hP hbp c1) (fun x y ⟨h,_⟩=>⟨h.1.lrel (fun _ _ h=>h.c.masks.l.st),by
      obtain ⟨σ,τ,_,_,_,he,hx,hy⟩ := h.1
      rw [hx.ct,hy.ct]; exact leq_ct he ht⟩) (fun _ _ h=>h))
    (fun σ τ x y x' y' ps pt pub he _ _ _ jx jy _ _ eq roots=>
      ⟨⟨⟨σ,τ,ps,pt,pub,he,jx,jy⟩,roots⟩,eq⟩))
    (fun _ _ h=>⟨h,trivial⟩) (fun _ _ h=>h)

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `OptimizedHintEndTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem lazyOnesOk_tr {p : Params} {S : Nat} (hc : ksChk p=true)
    {t : Nat} {E : State → State → Prop} :
    RelCT isa (RootRS p S E (LazyIH p S · t p.k)) (.block (onesOk p))
      (RootRS p S E (LazyKO p S · t)) :=
  liftRootT (fun _ _ h=>⟨h.1.b.l.st,h.1.b.l.k.d.roots⟩)
    (fun _ _ _ h=>lazyOnesOk_ok hc h)
    (lrel_tr (fun _ _ h=>h.1) (onesOk_taint p))

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## The hints -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (seqR)
open VG.Proof.MlDsa.AArch64.Optimized

theorem hintStep_tr {p : Params} {S : Nat} (hp : Ok3 p) {t i : Nat} (hi : i<p.k) {E : State → State → Prop}
    (hC : ∀σ τ,E σ τ → CTv p σ (p.ℓ*t)=CTv p τ (p.ℓ*t)) :
    RelCT isa (RootRS p S E (LazyIH p S · t i))
      (Impl.MlDsa.AArch64.Sign.Optimized.hintStep p i) (RootRS p S E (LazyIH p S · t (i+1))) := by
  have hc := hintRowChk_ok hp i hi
  refine liftRootR (fun _ _ _ h=>hintStep_ok hp hi h) ?_
  let I := fun c s => ∃σ,LazyIH p S σ t i s ∧ cV p σ (p.ℓ*t)=c
  have ht (c : IPoly) : RelCT isa (fun x y => LRel S (sgR p) (sgW p) x y ∧ I c x ∧ I c y)
      (Impl.MlDsa.AArch64.Sign.Optimized.hintStep p i) fun _ _=>True := by
    refine seqL (I:=I c) (J:=fun _=>True) ?_ ?_ ?_
    · apply hintRowAt_tr hc
      rintro x y ⟨L,⟨σ,hx,ex⟩,⟨τ,hy,ey⟩⟩
      exact ⟨L,c,_,_,ex ▸ hintRow_in hc hi hx,ey ▸ hintRow_in hc hi hy⟩
    · rintro x _ ⟨σ,hx,_⟩
      exact WP.mono (hintRow_ok hc hi hx) fun _ h=>⟨⟨_,h.1⟩,trivial⟩
    · exact lrel_tr (fun _ _ h=>h.1) (by taint_decide)
  refine RelCT.mono (RelCT.exists_ ht) (fun x y h=>?_) (fun _ _ h=>h)
  have L := h.1.lrel (fun _ _ h=>h.1.b.l.st)
  obtain ⟨σ,τ,_,_,_,he,hx,hy⟩ := h.1
  exact ⟨_,L,⟨σ,hx,rfl⟩,⟨τ,hy,by rw [cV,cV,hC σ τ he]⟩⟩

theorem hintVector_tr {p : Params} {S : Nat} (hp : Ok3 p) {t : Nat} {E : State → State → Prop}
    (hC : ∀σ τ,E σ τ → CTv p σ (p.ℓ*t)=CTv p τ (p.ℓ*t)) :
    RelCT isa (RootRS p S E (LazyIH p S · t 0))
      (Impl.MlDsa.AArch64.Sign.Optimized.hintVector p) (RootRS p S E (LazyIH p S · t p.k)) := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.hintVector
  simpa only [Nat.zero_add] using seqR_tr (Q:=fun j=>RootRS p S E (LazyIH p S · t j)) p.k 0
    (fun j _ hj=>hintStep_tr hp (by omega_using [hj]) hC)

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `OptimizedPairedChecksTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)

theorem earlyNil {R Q:State→State→Prop} (h:∀x y,R x y→Q x y) : RelCT isa R (.block []) Q := by
  intro _ _ _ _ _ _ hr e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  simp only [execBlock,Option.some.injEq,Prod.mk.injEq] at e₁ e₂
  obtain ⟨rfl,rfl⟩:=e₁
  obtain ⟨rfl,rfl⟩:=e₂
  exact ⟨rfl,h _ _ hr⟩

theorem earlyIf_tr {p:Params} {S:Nat} {E I:State→State→Prop} {Q:State→State→Prop} {a b:Prog isa}
    (hq:∀x y,RootRS p S E I x y→(x.gpr .x24).setWidth 32=(y.gpr .x24).setWidth 32)
    (ha:RelCT isa (RootRS p S E fun σ s=>I σ s ∧ (s.gpr .x24).setWidth 32≠0) a Q)
    (hb:RelCT isa (RootRS p S E fun σ s=>I σ s ∧ (s.gpr .x24).setWidth 32=0) b Q) :
    RelCT isa (RootRS p S E I) (ifOkElse a b) Q := by
  refine ifOkElse_tr hq ?_ ?_
  · refine RelCT.mono ha (fun x y ⟨h,hx⟩=>?_) (fun _ _ h=>h)
    obtain ⟨σ,τ,p₁,p₂,pub,he,i₁,i₂⟩:=h.1
    exact ⟨⟨σ,τ,p₁,p₂,pub,he,⟨i₁,hx⟩,⟨i₂,(hq x y h) ▸ hx⟩⟩,h.2⟩
  · refine RelCT.mono hb (fun x y ⟨h,hx⟩=>?_) (fun _ _ h=>h)
    obtain ⟨σ,τ,p₁,p₂,pub,he,i₁,i₂⟩:=h.1
    exact ⟨⟨σ,τ,p₁,p₂,pub,he,⟨i₁,hx⟩,⟨i₂,(hq x y h) ▸ hx⟩⟩,h.2⟩

/-- Stopping at the first failure reveals only which checks, in order, pass. -/
theorem seqOk_tr {p : Params} {S : Nat} {E : State → State → Prop}
    {I : Nat → State → State → Prop} {c : Nat → Prog isa} :
    ∀ (n a : Nat),
      (∀ k, a<k → k≤a+n → ∀ x y, RootRS p S E (I k) x y →
        (x.gpr .x24).setWidth 32=(y.gpr .x24).setWidth 32) →
      (∀ k, a≤k → k<a+n → RelCT isa (RootRS p S E (I k)) (c k)
        (RootRS p S E (I (k+1)))) →
      RelCT isa (RootRS p S E (I a))
        (Impl.MlDsa.AArch64.Sign.Optimized.seqOk c a n)
        (RootRS p S E fun σ s => ∃ k, a≤k ∧ k≤a+n ∧ I k σ s ∧
          (k=a+n ∨ (s.gpr .x24).setWidth 32=0))
  | 0,a,_,_ => earlyNil fun _ _ h =>
      h.mono fun _ _ hi => ⟨a,Nat.le_refl _,by omega_using [],hi,.inl (by omega_using [])⟩
  | n+1,a,hq,h => by
    rw [Impl.MlDsa.AArch64.Sign.Optimized.seqOk]
    refine RelCT.seq (h a (Nat.le_refl _) (by omega_using [])) ?_
    refine earlyIf_tr (hq (a+1) (by omega_using []) (by omega_using [])) ?_ ?_
    · refine RelCT.mono (seqOk_tr n (a+1)
        (fun k hk hk' => hq k (by omega_using [hk]) (by omega_using [hk']))
        (fun k hk hk' => h k (by omega_using [hk]) (by omega_using [hk'])))
        (fun _ _ h => h.mono fun _ _ hi => hi.1) ?_
      intro _ _ h
      exact h.mono fun _ _ ⟨k,hk,hk',hi,hd⟩ =>
        ⟨k,by omega_using [hk],by omega_using [hk'],hi,hd.imp (fun _ => by omega_arith) id⟩
    · exact earlyNil fun _ _ h =>
        h.mono fun _ _ ⟨hi,hz⟩ => ⟨a+1,by omega_using [],by omega_using [],hi,.inr hz⟩

theorem lazyPairedChecks_tr {p : Params} {S : Nat} (hp : Ok3 p) (hc : ksChk p=true)
    {t : Nat} {E : State → State → Prop}
    (hC : ∀σ τ,E σ τ → CTv p σ (p.ℓ*t)=CTv p τ (p.ℓ*t))
    (hE : ∀σ τ,E σ τ → (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ*t))).isSome →
      (sampleInBall p.τ maxBounds.ball (CTv p τ (p.ℓ*t))).isSome → PrefixChecksAgree p t σ τ) :
    RelCT isa (RootRS p S E fun σ s=>LazyIB p S σ t s ∧ (s.gpr .x0).setWidth 32=1)
      (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)
      (RootRS p S E fun σ s=>LazyEP p S σ t s ∨ LazyEF p S σ t s) := by
  refine liftRootR (fun _ _ _ h=>lazyPairedChecks_ok hp hc h.1 h.2) ?_
  unfold Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks
  refine RelCT.seq (RelCT.seq (lazyChallenge_tr hp hC)
    (RelCT.seq (lazyChecksInit_tr hp hc) (seqOk_tr (I:=fun r σ s=>LazyIZ p S σ t r s) p.ℓ 0
      (fun r _ hr x y h=>by
        obtain ⟨σ,τ,_,_,_,he,hx,hy⟩:=h.1
        rw [hx.2.1,hy.2.1]
        exact congrArg (BitVec.setWidth 32) (bit_congr ((hE σ τ he hx.1.b.sampled hy.1.b.sampled).1 r (by omega_using [hr]))))
      (fun r _ hr=>optimizedZ_tr hp (by omega_using [hr]) hC)))) ?_
  refine earlyIf_tr (fun x y h=>?_) ?_ ?_
  · obtain ⟨σ,τ,_,_,_,he,⟨i,_,hi,hx,hdx⟩,⟨j,_,hj,hy,hdy⟩⟩:=h.1
    rw [Nat.zero_add] at hi hdx hj hdy
    rw [LazyIZ.done hi hx hdx,LazyIZ.done hj hy hdy]
    exact congrArg (BitVec.setWidth 32) (bit_congr ((hE σ τ he hx.1.b.sampled hy.1.b.sampled).1 p.ℓ (Nat.le_refl _)))
  · refine RelCT.mono (RelCT.seq
      (seqOk_tr (I:=fun i σ s=>LazyIR p S σ t i s) p.k 0
        (fun i _ hi x y h=>by
          obtain ⟨σ,τ,_,_,_,he,hx,hy⟩:=h.1
          rw [hx.2.1,hy.2.1]
          exact congrArg (BitVec.setWidth 32) (bit_congr ((hE σ τ he hx.1.b.sampled hy.1.b.sampled).2.1 i (by omega_using [hi]))))
        (fun i _ hi=>optimizedR0_tr hp (by omega_using [hi]) hC)) ?_)
      (fun _ _ h=>h.mono fun σ s ⟨⟨i,_,hi,h,hd⟩,hn⟩=>by
        rw [Nat.zero_add] at hi hd
        have he:i=p.ℓ:=hd.resolve_right hn
        subst he
        exact lazyIR_of_IZ h) (fun _ _ h=>h)
    refine earlyIf_tr (fun x y h=>?_) ?_ ?_
    · obtain ⟨σ,τ,_,_,_,he,⟨i,_,hi,hx,hdx⟩,⟨j,_,hj,hy,hdy⟩⟩:=h.1
      rw [Nat.zero_add] at hi hdx hj hdy
      rw [LazyIR.done hi hx hdx,LazyIR.done hj hy hdy]
      exact congrArg (BitVec.setWidth 32) (bit_congr ((hE σ τ he hx.1.b.sampled hy.1.b.sampled).2.1 p.k (Nat.le_refl _)))
    · refine RelCT.mono (RelCT.seq (hintVector_tr hp hC)
        (RelCT.seq (lazyOnesOk_tr hc) (lazyKBranch_tr hp hc
          (fun σ τ he hs ht=>(hE σ τ he hs ht).2.2))))
        (fun _ _ h=>h.mono fun σ s ⟨⟨i,_,hi,h,hd⟩,hn⟩=>by
          rw [Nat.zero_add] at hi hd
          have he:i=p.k:=hd.resolve_right hn
          subst he
          exact lazyIH_of_IR h) (fun _ _ _=>trivial)
    · exact lrel_tr (fun _ _ h=>h.1.lrel (fun _ _ ⟨⟨_,_,_,hi,_⟩,_⟩=>hi.1.b.l.st)) (kapAdd_taint p)
  · exact lrel_tr (fun _ _ h=>h.1.lrel (fun _ _ ⟨⟨_,_,_,hi,_⟩,_⟩=>hi.1.b.l.st)) (kapAdd_taint p)

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `OptimizedPairedLoopTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
variable {keccak : Proof.Sha3.AArch64.Permutation}

def PairedChecksCT (p : Params) (S : Nat) (checks : Prog isa) : Prop :=
  ∀t,t<814 → RelCT isa
    (RootRS p S (LeakEq p t) fun σ s=>LazyIB p S σ t s ∧ (s.gpr .x0).setWidth 32=1)
    checks (RootRS p S (LeakEq p t) fun σ s=>LazyEP p S σ t s ∨ LazyEF p S σ t s)

theorem pairedIter_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) {checks : Prog isa} (hchecks : PairedChecksCT p S checks)
    {t : Nat} (ht : t<814) :
    RelCT isa (RootRS p S (LeakEq p t) (LazyIL p S · t))
      (Impl.MlDsa.AArch64.Sign.Optimized.iterWith keccak.callee P p checks) (LazyIX p S t) := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.iterWith
  refine RelCT.seq (lazyCommit_tr hP hp) (RelCT.seq (lazyBall_step_tr hP hp ht) ?_)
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

theorem pairedSignLoop_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) {checks : Prog isa} (hchecks : PairedChecksCT p S checks) :
    RelCT isa (RootRS p S (LeakEq p 0) (LazyIK p S))
      (Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith keccak.callee P p checks) (LazyOX p S) := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith
  refine RelCT.seq (liftRootR (J:=fun σ s=>LazyIL p S σ 0 s)
    (fun _ _ _ h=>lazyLoopInit_ok (lChk_ok hp) h)
    (lrel_tr (fun _ _ h=>h.1.lrel (fun _ _ h=>h.d.im.st)) (by taint_decide))) ?_
  refine RelCT.mono (RelCT.loop (M:=isa)
    (fun n x y=>∃t,n=814-t ∧ RootRS p S (LeakEq p t) (LazyIL p S · t) x y)
    (fun n=>?_) 814) (fun _ _ h=>⟨0,rfl,h⟩) (fun _ _ h=>h)
  intro x y tx ty x' y' ⟨t,hn,hr⟩ ex ey
  have ht : t<814 := by obtain ⟨_,_,_,_,_,_,hx,_⟩ := hr.1; exact hx.t_lt
  obtain ⟨htr,hi⟩ := pairedIter_tr hP hp hchecks ht _ _ _ _ _ _ hr ex ey
  exact ⟨htr,by rw [eval_x9,eval_x9,hi.1],fun h=>hi.2.2 (x9_zero h),
    fun h=>⟨814-(t+1),by omega_using [hn, ht],t+1,rfl,hi.2.1 (x9_ne h)⟩⟩

end VG.Proof.MlDsa.AArch64.Sign

end

end

end
