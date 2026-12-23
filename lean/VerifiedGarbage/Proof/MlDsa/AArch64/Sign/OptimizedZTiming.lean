module
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedResponse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecodeTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedResponseState

import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZ
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZCheck
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecodeTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedResponseState
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZ
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZCheck
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc seqR)
open VG.Proof.MlDsa.AArch64.Optimized

private theorem inB_bases {p : Params} {a : Ptr} {n : Nat} (h : inB (sgB p) a n=true) :
    a.1∈bases := by
  obtain ⟨len,hm,_⟩ := inB_spec h
  exact sgB_bases p (a.1,len) hm

private theorem inB_argOk {p : Params} {a : Ptr} {n : Nat} (h : inB (sgB p) a n=true) :
    (VG.Impl.MlDsa.AArch64.Call.Arg.ptr a).Ok :=
  ptr_ok (bases_kept _ (inB_bases h))

/-- Trace equality uses only the public layout and the public challenge. -/
theorem optimizedZ_trace {p : Params} {S : Nat} (hp : Ok3 p) {t r : Nat} (hr : r<p.ℓ)
    {E : State → State → Prop} (hE : ∀σ τ,E σ τ → CTv p σ (p.ℓ*t)=CTv p τ (p.ℓ*t)) :
    RelCT isa (RootRS p S E (PositiveIZ p S · t r))
      (Impl.MlDsa.AArch64.Sign.Optimized.zR p r) fun _ _=>True := by
  have hc := optimizedZChk_ok hp r hr
  simp only [optimizedZChk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyr,hcr⟩,hyw⟩,hsep⟩,hb⟩,zp⟩,yp⟩,_⟩,_⟩,_⟩,_⟩,hwp⟩,hcs⟩ := hc
  let I := fun c s => ∃σ,PositiveIZ p S σ t r s ∧ cV p σ (p.ℓ*t)=c
  let J := fun s => (∃σ,PositiveIZb p S σ t r s) ∧ RawReduced s.mem (pa s t1P)
  have ht (c : IPoly) : RelCT isa (fun x y=>LRel S (sgR p) (sgW p) x y ∧ I c x ∧ I c y)
      (Impl.MlDsa.AArch64.Sign.Optimized.zR p r) fun _ _=>True := by
    unfold Impl.MlDsa.AArch64.Sign.Optimized.zR
    refine seqL (I := I c) (J := J) ?_ ?_ (seqL (J := fun _=>True) ?_ ?_ ?_)
    · apply challengeProduct_tr (t := t) hcs
      intro x y ⟨L,⟨σ,hx,ex⟩,⟨τ,hy,ey⟩⟩
      exact ⟨L,σ,τ,hx.1.b,hy.1.b,ex.trans ey.symm,⟨_,hx.1.b.l.k.d.s1 r hr⟩,_,hy.1.b.l.k.d.s1 r hr⟩
    · rintro x L ⟨σ,hx,_⟩
      refine WP.mono_syms (challengeProduct_ok hx.1.b hcs (hx.1.b.l.k.d.s1 r hr)) fun a ⟨hpa,_,hprod,_⟩ hsa => ?_
      refine ⟨⟨_,hpa⟩,⟨σ,hx.1.step hpa hsa zp yp hwp⟩,?_⟩
      rw [hpa.pa (by decide)]
      exact hprod.1
    · apply Response.addNormAt_tr (S := S) (inB_argOk hyr) (inB_argOk hcr)
      intro x y ⟨L,⟨⟨σ,hx⟩,rx⟩,⟨⟨τ,hy⟩,ry⟩⟩
      have fx : Reduced x.mem (pa x (yP p r)) := by
        have h := (hx.y 0 (by omega_using [hr])).1
        simpa only [Nat.add_zero] using h
      have fy : Reduced y.mem (pa y (yP p r)) := by
        have h := (hy.y 0 (by omega_using [hr])).1
        simpa only [Nat.add_zero] using h
      exact ⟨addNormReady_layout L.lx hyr hcr hyw hsep fx rx hb.1 hb.2,
        addNormReady_layout L.ly hyr hcr hyw hsep fy ry hb.1 hb.2,
        L.pa (inB_bases hyr),L.pa (inB_bases hcr),L.sp⟩
    · rintro x L ⟨⟨σ,hx⟩,rx⟩
      have fx : Reduced x.mem (pa x (yP p r)) := by
        have h := (hx.y 0 (by omega_using [hr])).1
        simpa only [Nat.add_zero] using h
      exact WP.mono (addNormAt_layout L hyr hcr (addNormReady_layout L hyr hcr hyw hsep fx rx hb.1 hb.2))
        fun _ h=>⟨⟨_,h.1⟩,trivial⟩
    · exact lrel_tr (fun _ _ h=>h.1) (by taint_decide)
  apply RelCT.mono (RelCT.exists_ ht) ?_ (fun _ _ h=>h)
  intro x y h
  have L := h.1.lrel (fun _ _ h=>h.1.b.l.st)
  obtain ⟨σ,τ,_,_,_,he,hx,hy⟩ := h.1
  exact ⟨_,L,⟨σ,hx,rfl⟩,⟨τ,hy,by rw [cV,← hE σ τ he]⟩⟩

theorem optimizedZ_tr {p : Params} {S : Nat} (hp : Ok3 p) {t r : Nat} (hr : r<p.ℓ)
    {E : State → State → Prop} (hE : ∀σ τ,E σ τ → CTv p σ (p.ℓ*t)=CTv p τ (p.ℓ*t)) :
    RelCT isa (RootRS p S E (PositiveIZ p S · t r))
      (Impl.MlDsa.AArch64.Sign.Optimized.zR p r) (RootRS p S E (PositiveIZ p S · t (r+1))) :=
  liftRootR (fun _ _ _ h=>optimizedZ_ok hp hr h) (optimizedZ_trace hp hr hE)

end VG.Proof.MlDsa.AArch64.Sign
