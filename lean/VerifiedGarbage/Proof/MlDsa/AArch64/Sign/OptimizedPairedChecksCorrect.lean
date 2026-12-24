module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZ
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedHints
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsExec
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedHintState
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedLowCorrect
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedHintFinish
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedResponse
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLow
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedHintState
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedLowCorrect
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsExec
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedHintFinish
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedResponse
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLow
import Mathlib.Tactic.FinCases
import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRoots
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import Mathlib.Tactic.FinCases
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecodeTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseKCT
import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecodeTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseKCT
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedResponseState
import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedResponseState
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZ
meta import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowCall
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowWord
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowCall
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowWord
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZCheck
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZCheck

/-! ### `MlDsa.AArch64.Sign.OptimizedHintEnd`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- Apply the final public hint-count bound after all strict norm checks. -/
theorem positiveOnesOk_ok {D : Nat} {p : Params} (hc : ksChk p = true)
    {σ : State} {t : Nat} {s : State} (h : PositiveIH p D σ t p.k s) :
    WP isa (.block (onesOk p)) s (PositiveKO p D σ t) := by
  refine ksChk_spec hc fun _ _ _ _ c8 _ _ c13 _ _ c16 c17 _ _ _ _ hω _ hk _ _ _ => ?_
  obtain ⟨J6,h156⟩ := h
  have L6 := J6.b.l.st.lay
  have hS := onesSum_le (Hv p σ (p.ℓ*t)) p.k
  refine WP.mono_syms (onesOk_run p hω s (L6.inR c8)) fun s7 ⟨⟨h157,hm7⟩,k7⟩ hy => ?_
  rw [J6.ones,sign_bit (by omega_using [hk, hS]) (by omega_arith),h156,bit_and',bit_congr passV_iff] at h157
  have hP7 : PPostB D s s7 [] := postB_of_keep k7 (by decide) (by rw [hm7]; exact Frame.refl _ _)
  exact ⟨J6.b.step hP7 hy c13 (by simp),SignedFam.keep L6 hP7 c16 J6.z,
    HFam.keep L6 hP7 c17 J6.h,h157⟩

end VG.Proof.MlDsa.AArch64.Sign

end

end

/-! ### `MlDsa.AArch64.Sign.OptimizedPairedChecksPrefix`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Sign.OptimizedR0Timing`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.ResponseLowCallTiming`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Response
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Proof.MlDsa.Arith (polyRegion)

theorem subLowNormAt_tr {S : Nat} {nm : String} {w cs low : Ptr} {g B : Nat}
    (hw : (Arg.ptr w).Ok) (hc : (Arg.ptr cs).Ok) (hl : (Arg.ptr low).Ok)
    {Q : State → State → Prop}
    (hQ : ∀x y,Q x y → SubLowNormReady w cs low g B x ∧ SubLowNormReady w cs low g B y ∧
      pa x w=pa y w ∧ pa x cs=pa y cs ∧ pa x low=pa y low ∧ x.sp=y.sp) :
    RelCT isa Q (callAt nm VG.Impl.MlDsa.AArch64.Optimized.Response.subLowNorm
      (subLowNormArgs w cs low g B)) fun _ _=>True := by
  refine callAt_tr (subLowNorm_callee S) (subLowNormArgs_ok hw hc hl) (by simp)
    fun x y x1 y1 hp h1 h2 => ?_
  obtain ⟨rx,ry,ew,ec,el,esp⟩ := hQ x y hp
  refine ⟨[polyRegion (pa x cs)],[polyRegion (pa x w),polyRegion (pa x low)],subLowNormAt_pre rx h1,?_,?_,
    rx.readable,rx.writable,?_,?_⟩
  · rw [ew,ec,el]; exact subLowNormAt_pre ry h2
  · sig_pub [subLowNormContract,subLowNormSig,abi,argRegs]
    rw [Args.r0 h1,Args.r1 h1,Args.r2 h1,Args.r3 h1,
      Args.r0 h2,Args.r1 h2,Args.r2 h2,Args.r3 h2,Args.sp h1,Args.sp h2]
    exact ⟨esp,ew,ec,el,rfl⟩
  · rw [ew,ec,el]; exact ry.readable
  · rw [ew,el]; exact ry.writable

end VG.Proof.MlDsa.AArch64.Optimized.Response

end

end

/-! ### `MlDsa.AArch64.Sign.OptimizedR0`, which this module and modules that import it used -/

section

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/ResponseLowField.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Response
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem responseDifference_poly (m : Mem) (w cs : Addr) {i : Nat} (hi : i<n) :
    responseDifference m w cs i=(sub (polyAt m w) (signedPolyAt m cs))[i]! := by
  rw [responseDifference,ofInt_sub,sub_get _ _ hi,polyAt_get _ _ hi]
  have hn (v : Nat) : ofInt (v:Int)=ofNat v := by
    apply Fin.ext
    change ((v:Int) % (q:Int)).toNat%q=v%q
    rw [← Int.natCast_emod,Int.toNat_natCast,Nat.mod_mod]
  rw [hn,getElem!_eq _ hi]
  simp only [signedPolyAt,Vector.getElem_ofFn]

theorem responseLowPass_poly (m : Mem) (w cs : Addr) (g B : Nat) :
    responseLowPass m w cs g B ↔ normRq [(sub (polyAt m w) (signedPolyAt m cs)).map
      (fun c=>ofInt (lowBits g c))]<B := by
  rw [VG.Proof.MlDsa.Round.normRq_lt]
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  rw [responseDifference_poly _ _ _ hi,
    getElem!_eq ((sub (polyAt m w) (signedPolyAt m cs)).map (fun c=>ofInt (lowBits g c))) hi,
    Vector.getElem_map,getElem!_eq _ hi]

theorem SubLowNormPost.field {g B : Nat} {m m' : Mem} {w cs low : Addr} {r : BitVec 32} {f h : Poly}
    (hp : SubLowNormPost g B m m' w cs low r) (hg : VG.Proof.MlDsa.AArch64.Round.IsG g)
    (hf : PolyIs m w f) (hh : RawPolyIs m cs h) :
    NatPolyIs m' w ((sub f h).map fun c=>(highBits g c).toNat) ∧
    SignedPolyIs m' low ((sub f h).map fun c=>ofInt (lowBits g c)) (-(g:Int)) g ∧
    r=if normRq [((sub f h).map fun c=>ofInt (lowBits g c))]<B then 1 else 0 := by
  have he (i : Nat) (hi : i<n) : responseDifference m w cs i=(sub f h)[i]! := by
    rw [responseDifference_poly _ _ _ hi,hf.2,hh.2]
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · apply Vector.ext
    intro i hi
    simp only [natPolyAt,Vector.getElem_ofFn,Vector.getElem_map]
    rw [hp.1 i hi,he i hi,getElem!_eq _ hi]
  · intro i hi
    rw [hp.2.1 i hi]
    exact lowBits_bounds hg _
  · intro i hi
    rw [hp.2.1 i hi,he i hi,
      getElem!_eq ((sub f h).map (fun c=>ofInt (lowBits g c))) hi,Vector.getElem_map,getElem!_eq _ hi]
  · rw [hp.2.2]
    have hiff := responseLowPass_poly m w cs g B
    rw [hf.2,hh.2] at hiff
    simp only [hiff]

end VG.Proof.MlDsa.AArch64.Optimized.Response
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Sign/OptimizedLowCheck.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Proof.MlDsa.AArch64.Optimized

/-- Construct the fused r0 check's independent canonical/raw input contract
from the signer's existing disjoint scratch layout. -/
theorem subLowNormReady_layout {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State}
    (L : Lay S rbs wbs s) {w cs low : Ptr} {g B : Nat}
    (hw : inB (rbs++wbs) w 1024=true) (hc : inB (rbs++wbs) cs 1024=true)
    (hl : inB (rbs++wbs) low 1024=true)
    (hww : inB wbs w 1024=true) (hwl : inB wbs low 1024=true)
    (hwc : sepB rbs wbs w 1024 cs 1024=true)
    (hwo : sepB rbs wbs w 1024 low 1024=true)
    (hco : sepB rbs wbs cs 1024 low 1024=true)
    (hcan : Reduced s.mem (pa s w)) (hraw : ChallengeProduct s.mem (pa s cs))
    (hg : g∈gamma2s) (hB : 1≤B) (hB' : B≤524288) :
    Response.SubLowNormReady w cs low g B s := by
  refine ⟨L.nwp hw,L.nwp hc,L.nwp hl,L.disj hwc,L.disj hwo,L.disj hco,hcan,hraw,hg,hB,hB',?_,?_⟩
  · exact Covers.cons (L.cR hc) (Covers.cons (L.cR hw) (L.cR hl))
  · exact Covers.cons (L.cW hww) (L.cW hwl)

theorem subLowNormAt_layout {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State}
    (L : Lay S rbs wbs s) {w cs low : Ptr} {g B : Nat}
    (hw : inB (rbs++wbs) w 1024=true) (hc : inB (rbs++wbs) cs 1024=true)
    (hl : inB (rbs++wbs) low 1024=true)
    (h : Response.SubLowNormReady w cs low g B s) :
    WP isa (callAt "vg_mldsa_signed_sub_low_norm"
      VG.Impl.MlDsa.AArch64.Optimized.Response.subLowNorm (Response.subLowNormArgs w cs low g B)) s fun t =>
      PPostB S s t [(w,1024),(low,1024)] ∧ t.gpr .x24=s.gpr .x24 ∧
      Response.SubLowNormPost g B s.mem t.mem (pa s w) (pa s cs) (pa s low) ((t.gpr .x0).setWidth 32) := by
  refine WP.mono (Response.subLowNormAt_ok L.s64 (ptr_ok (L.ptrBs hw)) (ptr_ok (L.ptrBs hc))
    (ptr_ok (L.ptrBs hl)) h) fun t ⟨hp,hv⟩ => ?_
  exact ⟨hp.b,hp.cs .x24 (by decide) (by decide),hv⟩

theorem subLowNormAt_field_layout {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State}
    (L : Lay S rbs wbs s) {w cs low : Ptr} {g B : Nat} {f h : Poly}
    (hw : inB (rbs++wbs) w 1024=true) (hc : inB (rbs++wbs) cs 1024=true)
    (hl : inB (rbs++wbs) low 1024=true)
    (hr : Response.SubLowNormReady w cs low g B s)
    (hf : PolyIs s.mem (pa s w) f) (hh : RawPolyIs s.mem (pa s cs) h) :
    WP isa (callAt "vg_mldsa_signed_sub_low_norm"
      VG.Impl.MlDsa.AArch64.Optimized.Response.subLowNorm (Response.subLowNormArgs w cs low g B)) s fun t =>
      PPostB S s t [(w,1024),(low,1024)] ∧ t.gpr .x24=s.gpr .x24 ∧
      NatPolyIs t.mem (pa s w) ((sub f h).map fun c=>(highBits g c).toNat) ∧
      SignedPolyIs t.mem (pa s low) ((sub f h).map fun c=>ofInt (lowBits g c)) (-(g:Int)) g ∧
      (t.gpr .x0).setWidth 32=if normRq [((sub f h).map fun c=>ofInt (lowBits g c))]<B then 1 else 0 := by
  refine WP.mono (subLowNormAt_layout L hw hc hl hr) fun t ⟨hp,h24,hpost⟩ => ?_
  exact ⟨hp,h24,hpost.field (VG.Proof.MlDsa.AArch64.Round.isG_of_mem hr.gamma) hf hh⟩

open VG.Impl.MlDsa.AArch64.Sign

def subLowNormChk (p : Params) (i : Nat) : Bool :=
  inB (sgR p++sgW p) (wP p i) 1024 && inB (sgR p++sgW p) (prodP (p.ℓ+i)) 1024 &&
  inB (sgR p++sgW p) (hP i) 1024 && inB (sgW p) (wP p i) 1024 && inB (sgW p) (hP i) 1024 &&
  sepB (sgR p) (sgW p) (wP p i) 1024 (prodP (p.ℓ+i)) 1024 &&
  sepB (sgR p) (sgW p) (wP p i) 1024 (hP i) 1024 &&
  sepB (sgR p) (sgW p) (prodP (p.ℓ+i)) 1024 (hP i) 1024 && stChk p [(wP p i,1024),(hP i,1024)]

end VG.Proof.MlDsa.AArch64.Sign
end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
open VG.Proof.MlDsa.AArch64.Optimized

def optimizedR0Chk (p : Params) (i : Nat) : Bool :=
  let wp := [(t1P,2048)]
  let wr := [(wP p i,1024),(hP i,1024)]
  subLowNormChk p i && decide (p.γ₂∈gamma2s ∧ 1≤p.γ₂-p.β ∧ p.γ₂-p.β≤524288) &&
  positiveRfam p wp i && famChk (sgR p) (sgW p) wp (wBase p+i) (p.k-i) &&
  positiveRfam p wr i && famChk (sgR p) (sgW p) wr (wBase p+(i+1)) (p.k-(i+1)) &&
  positiveRfam p [] (i+1) && famChk (sgR p) (sgW p) [] (wBase p+(i+1)) (p.k-(i+1)) &&
  wp.all (fun w=>inB (sgW p) w.1 w.2) && prodChk p (p.ℓ+i) &&
  keepB (sgR p) (sgW p) wr (pS 2) 1024 && keepB (sgR p) (sgW p) [] (pS 2) 1024

theorem optimizedR0Chk_ok {p : Params} (hp : Ok3 p) : ∀i<p.k,optimizedR0Chk p i=true := by
  rcases hp with rfl|rfl|rfl <;> decide

theorem optimizedR0_ok {p : Params} {S : Nat} {σ s : State} {t i : Nat}
    (hp : Ok3 p) (hi : i<p.k) (h : PositiveIR p S σ t i s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.r0R p i) s (PositiveIR p S σ t (i+1)) := by
  have hc := optimizedR0Chk_ok hp i hi
  simp only [optimizedR0Chk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cl,hgb⟩,rp⟩,wp⟩,rr⟩,wr⟩,re⟩,we⟩,hwp⟩,hcs⟩,ho1⟩,ho2⟩ := hc
  simp only [subLowNormChk,Bool.and_eq_true] at cl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwr,hcr⟩,hlr⟩,hww⟩,hwl⟩,hwc⟩,hwo⟩,hco⟩,_⟩ := cl
  obtain ⟨h,hflag,hodd⟩ := h
  unfold Impl.MlDsa.AArch64.Sign.Optimized.r0R
  refine WP.seq (WP.mono_syms (challengeProduct_ok h.b (by omega_using [hi]) hcs hodd) fun a ⟨hpa,h24a,hprod,ha'⟩ hsa => ?_)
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
  have high' : NatPl b (wBase p+i) (WHighv p σ (p.ℓ*t) i) := by
    change NatPolyIs b.mem (pa b (wP p i)) _
    rw [hpb.pa (ha.b.l.st.lay.ptrBs hwr)]
    exact hhigh
  have low' : SignedPl b (5+i) (R0v p σ (p.ℓ*t) i) (-(p.γ₂:Int)) p.γ₂ := by
    change SignedPolyIs b.mem (pa b (hP i)) _ _ _
    rw [hpb.pa (ha.b.l.st.lay.ptrBs hlr)]
    exact hlow
  simp only [positiveRfam,Bool.and_eq_true] at rr
  have hbstate : PositiveIRb p S σ t (i+1) b :=
    ⟨ha.b.step hpb hsb rr.1.1.1.1 (by simpa using And.intro hww hwl),
      ha.z.keep ha.b.l.st.lay hpb rr.1.1.1.2,
      (ha.high.keep ha.b.l.st.lay hpb rr.1.1.2).snoc high',
      (ha.low.keep ha.b.l.st.lay hpb rr.1.2).snoc low',
      (ha.w.shift hi).keep ha.b.l.st.lay hpb wr,(ha.b.l.st.lay.keepW hpb rr.2).trans ha.ones⟩
  refine WP.mono_syms (and24_ok b) fun c ⟨hkc,hflagc⟩ hsc => ?_
  have hpc : PPostB S b c [] := postB24 hkc []
  refine ⟨hbstate.step hpc hsc re we (by simp),?_,
    (ha'.keep ha.b.l.st.lay hpb ho1).keep hbstate.b.l.st.lay hpc ho2⟩
  rw [hflagc,bit_and (h24b.trans (h24a.trans hflag)) hret]
  exact bit_congr ⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,forall_lt_succ.mp ⟨b,c⟩⟩,
    fun ⟨a,b⟩=>⟨⟨a,(forall_lt_succ.mpr b).1⟩,(forall_lt_succ.mpr b).2⟩⟩

end VG.Proof.MlDsa.AArch64.Sign

end

end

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
    (VG.Impl.MlDsa.AArch64.Call.Arg.ptr a).Ok := ptr_ok (bases_kept _ (inB_bases h))

/-- Trace equality uses only the public layout and the public challenge. -/
theorem optimizedR0_trace {p : Params} {S : Nat} (hp : Ok3 p) {t r : Nat} (hr : r<p.k)
    {E : State → State → Prop} (hE : ∀σ τ,E σ τ → CTv p σ (p.ℓ*t)=CTv p τ (p.ℓ*t)) :
    RelCT isa (RootRS p S E (PositiveIR p S · t r))
      (Impl.MlDsa.AArch64.Sign.Optimized.r0R p r) fun _ _=>True := by
  have hc := optimizedR0Chk_ok hp r hr
  simp only [optimizedR0Chk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cl,hgb⟩,rp⟩,wp⟩,_⟩,_⟩,_⟩,_⟩,hwp⟩,hcs⟩,_⟩,_⟩ := hc
  simp only [subLowNormChk,Bool.and_eq_true] at cl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwr,hcr⟩,hlr⟩,hww⟩,hwl⟩,hwc⟩,hwo⟩,hco⟩,_⟩ := cl
  let I := fun c s => ∃σ,PositiveIR p S σ t r s ∧ cV p σ (p.ℓ*t)=c
  let J := fun s => (∃σ,PositiveIRb p S σ t r s) ∧ ChallengeProduct s.mem (pa s (prodP (p.ℓ+r)))
  have ht (c : IPoly) : RelCT isa (fun x y=>LRel S (sgR p) (sgW p) x y ∧ I c x ∧ I c y)
      (Impl.MlDsa.AArch64.Sign.Optimized.r0R p r) fun _ _=>True := by
    unfold Impl.MlDsa.AArch64.Sign.Optimized.r0R
    refine seqL (I := I c) (J := J) ?_ ?_ (seqL (J := fun _=>True) ?_ ?_ ?_)
    · apply challengeProduct_tr (S := S) (t := t) (by omega_using [hr]) hcs
      intro x y ⟨L,⟨σ,hx,ex⟩,⟨τ,hy,ey⟩⟩
      exact ⟨L,σ,τ,hx.1.b,hy.1.b,ex.trans ey.symm⟩
    · rintro x L ⟨σ,hx,_⟩
      refine WP.mono_syms (challengeProduct_ok hx.1.b (by omega_using [hr]) hcs hx.2.2) fun a ⟨hpa,_,hprod,_⟩ hsa => ?_
      exact ⟨⟨_,hpa⟩,⟨σ,hx.1.step hpa hsa rp wp hwp⟩,hprod.small⟩
    · apply Response.subLowNormAt_tr (S := S) (inB_argOk hwr) (inB_argOk hcr) (inB_argOk hlr)
      intro x y ⟨L,⟨⟨σ,hx⟩,rx⟩,⟨⟨τ,hy⟩,ry⟩⟩
      have fx : Reduced x.mem (pa x (wP p r)) := by
        have h := (hx.w 0 (by omega_using [hr])).1
        simpa only [Nat.add_zero] using h
      have fy : Reduced y.mem (pa y (wP p r)) := by
        have h := (hy.w 0 (by omega_using [hr])).1
        simpa only [Nat.add_zero] using h
      exact ⟨subLowNormReady_layout L.lx hwr hcr hlr hww hwl hwc hwo hco fx rx hgb.1 hgb.2.1 hgb.2.2,
        subLowNormReady_layout L.ly hwr hcr hlr hww hwl hwc hwo hco fy ry hgb.1 hgb.2.1 hgb.2.2,
        L.pa (inB_bases hwr),L.pa (inB_bases hcr),L.pa (inB_bases hlr),L.sp⟩
    · rintro x L ⟨⟨σ,hx⟩,rx⟩
      have fx : Reduced x.mem (pa x (wP p r)) := by
        have h := (hx.w 0 (by omega_using [hr])).1
        simpa only [Nat.add_zero] using h
      exact WP.mono (subLowNormAt_layout L hwr hcr hlr
        (subLowNormReady_layout L hwr hcr hlr hww hwl hwc hwo hco fx rx hgb.1 hgb.2.1 hgb.2.2))
        fun _ h=>⟨⟨_,h.1⟩,trivial⟩
    · exact lrel_tr (fun _ _ h=>h.1) (by taint_decide)
  apply RelCT.mono (RelCT.exists_ ht) ?_ (fun _ _ h=>h)
  intro x y h
  have L := h.1.lrel (fun _ _ h=>h.1.b.l.st)
  obtain ⟨σ,τ,_,_,_,he,hx,hy⟩ := h.1
  exact ⟨_,L,⟨σ,hx,rfl⟩,⟨τ,hy,by rw [cV,← hE σ τ he]⟩⟩

theorem optimizedR0_tr {p : Params} {S : Nat} (hp : Ok3 p) {t r : Nat} (hr : r<p.k)
    {E : State → State → Prop} (hE : ∀σ τ,E σ τ → CTv p σ (p.ℓ*t)=CTv p τ (p.ℓ*t)) :
    RelCT isa (RootRS p S E (PositiveIR p S · t r))
      (Impl.MlDsa.AArch64.Sign.Optimized.r0R p r) (RootRS p S E (PositiveIR p S · t (r+1))) :=
  liftRootR (fun _ _ _ h=>optimizedR0_ok hp hr h) (optimizedR0_trace hp hr hE)

end VG.Proof.MlDsa.AArch64.Sign

end

end

/-! ### `MlDsa.AArch64.Sign.OptimizedChecksTiming`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Sign.OptimizedChecksInit`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
open VG.Proof.MlKem.AArch64 (Only wp_movz wp_nil)

/-- Reset only the accumulated acceptance flag, preserving memory and roots. -/
theorem positiveFlagInit (s : State) :
    WP isa (.block [.movz .x .x24 1 0]) s fun u => Only [.x24] s u ∧ u.gpr .x24=1 := by
  refine wp_movz fun u hu hv => wp_nil ⟨hu,hv⟩

def kwInitChk (p : Params) : Bool := kwChk p [] && kwChk p [(sc oONES,8)] && decide (p.τ≤60)

theorem kwInitChk_ok {p : Params} (hp : Ok3 p) : kwInitChk p=true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem positiveChecksInit_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (h : PositiveChallenge p S σ t s) :
    WP isa (.block kInit) s (PositiveIZ p S σ t 0) := by
  refine ksChk_spec hc fun c4 _ c6 c7 _ _ _ _ _ _ c16 _ _ _ _ _ _ _ _ _ c22 _ => ?_
  have hw : ∀w∈[(sc oONES,8)],inB (sgW p) w.1 w.2=true := by
    rcases hp with rfl | rfl | rfl <;> decide
  have hk := kwInitChk_ok hp
  simp only [kwInitChk,Bool.and_eq_true,decide_eq_true_eq] at hk
  have b : PositiveKW p S σ t s :=
    ⟨h.c.masks.l,h.ct,h.challenge,h.sampled,⟨chal_of hp h.sampled,hk.2⟩,h.win⟩
  have L := b.l.st.lay
  rw [WP.block_append_iff]
  refine WP.mono_syms (positiveFlagInit s) fun u ⟨hu,hflag⟩ hsu => ?_
  have hpu : PPostB S s u [] := postB24 hu []
  have bu := b.step hpu hsu hk.1.1 (by simp)
  refine WP.mono_syms (setQ_ok bu.l.st.lay (by decide) (by decide) c4 (by decide))
    fun v ⟨hpv,hkeep,hm⟩ huv => ?_
  have yv := (h.c.masks.y.keep L hpu c16).keep bu.l.st.lay hpv c6
  exact ⟨⟨bu.step hpv huv hk.1.2 hw,by intro j hj; omega,yv.zero,
    (h.c.w.keep L hpu c22).keep bu.l.st.lay hpv c7,
    by rw [hpv.pa (by decide),hm,Mem.readW_writeW_self64]; rfl⟩,
    by rw [hkeep.get .x24,hflag]; exact (bit_one.mpr fun _ hj => by omega).symm,
    fun h0 => by omega⟩

end VG.Proof.MlDsa.AArch64.Sign

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)

theorem positiveChecksInit_tr {p : Params} {S : Nat} (hp : Ok3 p) (hc : ksChk p=true)
    {t : Nat} {E : State → State → Prop} :
    RelCT isa (RootRS p S E (PositiveChallenge p S · t)) (.block kInit)
      (RootRS p S E (PositiveIZ p S · t 0)) :=
  liftRootT (fun _ _ h=>⟨h.c.masks.l.st,h.c.masks.l.k.d.roots⟩)
    (fun _ _ _ h=>positiveChecksInit_ok hp hc h)
    (lrel_tr (fun _ _ h=>h.1) (by taint_decide))

theorem positiveKBranch_tr {p : Params} {S : Nat} (hp : Ok3 p) (hc : ksChk p=true)
    {t : Nat} {E : State → State → Prop}
    (hE : ∀σ τ,E σ τ → (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ*t))).isSome →
      (sampleInBall p.τ maxBounds.ball (CTv p τ (p.ℓ*t))).isSome →
      (PassV p σ (p.ℓ*t) ↔ PassV p τ (p.ℓ*t))) :
    RelCT isa (RootRS p S E (PositiveKO p S · t))
      (ifOkElse (.block (setQ (sc oCNT) 1)) (.block (kapAdd p)))
      (RootRS p S E fun σ s=>PositiveEP p S σ t s ∨ PositiveEF p S σ t s) := by
  refine liftRootR (fun _ _ _ h=>positiveKBranch_ok hp hc h) ?_
  unfold ifOkElse
  refine RelCT.ite ?_ ?_ ?_
  · intro x y h
    obtain ⟨σ,τ,_,_,_,he,hx,hy⟩ := h.1
    have hv : x.gpr .x24=y.gpr .x24 := by
      rw [hx.x24,hy.x24]
      exact bit_congr (hE σ τ he hx.b.sampled hy.b.sampled)
    change some ((x.gpr .x24).setWidth 32 != 0) = some ((y.gpr .x24).setWidth 32 != 0)
    rw [hv]
  · exact lrel_tr (fun _ _ h=>h.1.1.lrel (fun _ _ h=>h.b.l.st)) (by taint_decide)
  · exact lrel_tr (fun _ _ h=>h.1.1.lrel (fun _ _ h=>h.b.l.st)) (kapAdd_taint p)

theorem positiveBallFailure_tr {p : Params} {S : Nat} (hp : Ok3 p) (hc : lChk p=true)
    {t : Nat} {E : State → State → Prop} :
    RelCT isa (RootRS p S E fun σ s=>PositiveIB p S σ t s ∧ (s.gpr .x0).setWidth 32=0)
      (.block (([.movz .x .x24 0 0] : List Instr)++setQ (sc oCNT) 1))
      (RootRS p S E (PositiveEB p S · t)) :=
  liftRootT (fun _ _ h=>⟨h.1.c.masks.l.st,h.1.c.masks.l.k.d.roots⟩)
    (fun _ _ _ h=>positiveBallFailure_ok hp hc h.1 h.2)
    (lrel_tr (fun _ _ h=>h.1) (by taint_decide))

end VG.Proof.MlDsa.AArch64.Sign

end

end

/-! ## From `OptimizedChecksPrefix.lean` -/

@[expose] public section

/-! ## From `OptimizedChecksPrefixTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (callAt)
open VG.Proof.MlDsa.AArch64.Optimized

theorem positiveChallenge_tr {p : Params} {S : Nat} (hp : Ok3 p)
    {t : Nat} {E : State → State → Prop} (hE : ∀σ τ,E σ τ → CTv p σ (p.ℓ*t)=CTv p τ (p.ℓ*t)) :
    RelCT isa (RootRS p S E fun σ s=>PositiveIB p S σ t s ∧ (s.gpr .x0).setWidth 32=1)
      (windowsAt p cP) (RootRS p S E (PositiveChallenge p S · t)) := by
  refine liftRootR (fun _ _ _ h=>positiveChallenge_ok hp h.1 h.2) ?_
  have hc := positiveChallengeChk_ok hp
  simp only [positiveChallengeChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hw,_⟩,_⟩,_⟩ := hc
  apply windowsAt_tr (S := S) hw (by decide)
  intro x y h
  obtain ⟨σ,τ,_,_,pub,he,hx,hy⟩ := h.1
  obtain ⟨fx,hs⟩ := hx.1.ok hx.2
  have fy := (hy.1.ok hy.2).1
  have hc : cV p σ (p.ℓ*t)=cV p τ (p.ℓ*t) := by rw [cV,hE σ τ he]
  rw [← hc] at fy
  exact ⟨lrel_of pub hx.1.c.masks.l.st hy.1.c.masks.l.st,_,chal_of hp hs,fx,fy⟩

/-- The transform of the challenge for the hints. -/
theorem hintChallenge_tr {p : Params} {S : Nat} (hp : Ok3 p) {t : Nat} {E : State → State → Prop} :
    RelCT isa (RootRS p S E (PositiveIR p S · t p.k))
      (callAt "vg_mldsa_ntt_positive" Impl.MlDsa.AArch64.Optimized.Ntt.staticNtt
        (positiveNttArgs cP)) (RootRS p S E (PositiveIH p S · t 0)) := by
  refine liftRootR (fun _ _ _ h=>hintChallenge_ok hp h) ?_
  have hc := hintChallengeChk_ok hp
  simp only [hintChallengeChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hr,hw⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hc
  apply positiveNttAt_tr (S := S) (ptr_ok (by decide))
  intro x y h
  obtain ⟨σ,τ,_,_,pub,_,hx,hy⟩ := h.1
  have L := lrel_of pub hx.1.b.l.st hy.1.b.l.st
  have ready (σ s : State) (hs : PositiveIR p S σ t p.k s) : NttCallReady cP s := by
    have ls := hs.1.b.l.st.lay
    have roots := hs.1.b.l.k.d.roots
    exact ⟨ls.nwp hr,roots.nttTableAt (ls.inW hw),hs.1.b.c.1,
      Covers.cons roots.forward.readable (ls.cR hr),ls.cW hw⟩
  exact ⟨ready σ x hx,ready τ y hy,L.pa (by decide),L.sp,h.2.1⟩

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `OptimizedPairedChecksPrefix.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (callAt)
open VG.Proof.MlDsa.AArch64.Optimized

theorem positivePairedChallenge_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (roots : PairedRoots S s)
    (h : PositiveIB p S σ t s) (h1 : (s.gpr .x0).setWidth 32=1) :
    WP isa (windowsAt p cP) s fun u=>PositiveChallenge p S σ t u ∧ PairedRoots S u := by
  apply WP.pairedRoots (positiveChallenge_ok hp h h1) roots _ h.c.masks.l.st.lay.s64
  have hd : (windowsAt p cP).aarch64Depth=0 := rfl
  rw [hd]
  exact Nat.zero_le _

theorem pairedHintChallenge_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hstk : 64 ≤ S) (roots : PairedRoots S s) (h : PositiveIR p S σ t p.k s) :
    WP isa (callAt "vg_mldsa_ntt_positive" Impl.MlDsa.AArch64.Optimized.Ntt.staticNtt
      (positiveNttArgs cP)) s fun u=>PositiveIH p S σ t 0 u ∧ PairedRoots S u := by
  apply WP.pairedRoots (hintChallenge_ok hp h) roots _ h.1.b.l.st.lay.s64
  exact le_trans (by decide +kernel) hstk

theorem positivePairedChecksInit_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (roots : PairedRoots S s)
    (h : PositiveChallenge p S σ t s) :
    WP isa (.block kInit) s fun u=>PositiveIZ p S σ t 0 u ∧ PairedRoots S u := by
  apply WP.pairedRoots (positiveChecksInit_ok hp hc h) roots _ h.c.masks.l.st.lay.s64
  change 0≤S
  exact Nat.zero_le _

end VG.Proof.MlDsa.AArch64.Sign

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- The checks stop at the first that fails. -/
theorem seqOk_ok {c : Nat → Prog isa} {I : Nat → State → Prop} :
    ∀ (n a : Nat),
      (∀ k, a≤k → k<a+n → ∀ s, I k s → WP isa (c k) s (I (k+1))) →
      ∀ s, I a s → WP isa (Impl.MlDsa.AArch64.Sign.Optimized.seqOk c a n) s
        fun u => ∃ k, a≤k ∧ k≤a+n ∧ I k u ∧ (k=a+n ∨ (u.gpr .x24).setWidth 32=0)
  | 0,a,_,_,h => WP.block_nil ⟨a,Nat.le_refl _,by omega_using [],h,.inl (by omega_using [])⟩
  | n+1,a,h,s,hs => by
    rw [Impl.MlDsa.AArch64.Sign.Optimized.seqOk]
    refine WP.seq (WP.mono (h a (Nat.le_refl _) (by omega_using []) s hs) fun u hu => ?_)
    refine ifOkElse_ok (fun _ => ?_) (fun hz => ?_)
    · refine WP.mono (seqOk_ok n (a+1) (fun k hk hk' => h k (by omega_using [hk]) (by omega_using [hk'])) u hu) ?_
      rintro v ⟨k,hk,hk',hi,hd⟩
      exact ⟨k,by omega_using [hk],by omega_using [hk'],hi,hd.imp (fun _ => by omega_arith) id⟩
    · exact WP.block_nil ⟨a+1,by omega_using [],by omega_using [],hu,.inr hz⟩

theorem prodAt_depth (p : Params) (g : Nat) : (prodAt p g).aarch64Depth=0 := by
  unfold prodAt
  split <;> rfl

theorem earlyZ_step {p:Params} {S:Nat} {σ s:State} {t r:Nat}
    (hp:Ok3 p) (hstk : 64 ≤ S) (hS:S<2^64) (hr:r<p.ℓ)
    (h:PositiveIZ p S σ t r s ∧ PairedRoots S s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.zR p r) s
      fun u=>PositiveIZ p S σ t (r+1) u ∧ PairedRoots S u := by
  have hd:(Impl.MlDsa.AArch64.Sign.Optimized.zR p r).aarch64Depth=0:=by
    rw [Impl.MlDsa.AArch64.Sign.Optimized.zR,Code.aarch64Depth,prodAt_depth]
    rfl
  exact WP.pairedRoots (optimizedZ_ok hp hr h.1) h.2 (by rw [hd];omega) hS

theorem earlyR0_step {p:Params} {S:Nat} {σ s:State} {t r:Nat}
    (hp:Ok3 p) (hstk : 64 ≤ S) (hS:S<2^64) (hr:r<p.k)
    (h:PositiveIR p S σ t r s ∧ PairedRoots S s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.r0R p r) s
      fun u=>PositiveIR p S σ t (r+1) u ∧ PairedRoots S u := by
  have hd:(Impl.MlDsa.AArch64.Sign.Optimized.r0R p r).aarch64Depth=0:=by
    rw [Impl.MlDsa.AArch64.Sign.Optimized.r0R,Code.aarch64Depth,prodAt_depth]
    rfl
  exact WP.pairedRoots (optimizedR0_ok hp hr h.1) h.2 (by rw [hd];omega) hS

theorem PositiveIZ.done {p:Params} {S:Nat} {σ s:State} {t k:Nat}
    (hk:k≤p.ℓ) (h:PositiveIZ p S σ t k s) (hd:k=p.ℓ ∨ (s.gpr .x24).setWidth 32=0) :
    s.gpr .x24=bit (ZOk p σ (p.ℓ*t)) := by
  rcases hd with rfl|hz
  · exact h.2.1
  · rw [h.2.1] at hz ⊢
    have hn:¬∀j<k,normRq [Zv p σ (p.ℓ*t) j]<p.γ₁-p.β:=fun ha=>(bit_ne.mpr ha) hz
    rw [bit_zero.mpr hn,bit_zero.mpr (fun ha=>hn fun j hj=>ha j (by omega_using [hk, hj]))]

theorem PositiveIR.done {p:Params} {S:Nat} {σ s:State} {t k:Nat}
    (hk:k≤p.k) (h:PositiveIR p S σ t k s) (hd:k=p.k ∨ (s.gpr .x24).setWidth 32=0) :
    s.gpr .x24=bit (ZOk p σ (p.ℓ*t) ∧ R0Ok p σ (p.ℓ*t)) := by
  rcases hd with rfl|hz
  · exact h.2.1
  · rw [h.2.1] at hz ⊢
    have hn:¬(ZOk p σ (p.ℓ*t) ∧ ∀j<k,normRq [R0v p σ (p.ℓ*t) j]<p.γ₂-p.β):=fun ha=>(bit_ne.mpr ha) hz
    rw [bit_zero.mpr hn,bit_zero.mpr (fun ha=>hn ⟨ha.1,fun j hj=>ha.2 j (by omega_using [hk, hj])⟩)]

theorem positivePairedChecks_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (hstk : 64 ≤ S) (hS : S<2^64)
    (roots : PairedRoots S s) (h : PositiveIB p S σ t s)
    (h1 : (s.gpr .x0).setWidth 32=1) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) s fun u=>
      (PositiveEP p S σ t u ∨ PositiveEF p S σ t u) ∧ PairedRoots S u := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks
  refine WP.seq (WP.seq (WP.mono (positivePairedChallenge_ok hp roots h h1) fun a ha=>?_))
  refine WP.seq (WP.mono (positivePairedChecksInit_ok hp hc ha.2 ha.1) fun b hb=>?_)
  refine WP.mono (seqOk_ok (I:=fun r u=>PositiveIZ p S σ t r u ∧ PairedRoots S u) p.ℓ 0
    (fun r _ hr s h=>earlyZ_step hp hstk hS (by omega_using [hr]) h) b hb) fun c ⟨nz,_,hnz,hz,hdz⟩=>?_
  rw [Nat.zero_add] at hnz hdz
  have zflag:=PositiveIZ.done hnz hz.1 hdz
  refine ifOkElse_ok (fun hzpass=>?_) fun hzfail=>?_
  · have he:nz=p.ℓ:=hdz.resolve_right hzpass
    subst he
    refine WP.seq (WP.mono (seqOk_ok (I:=fun r u=>PositiveIR p S σ t r u ∧ PairedRoots S u) p.k 0
      (fun r _ hr s h=>earlyR0_step hp hstk hS (by omega_using [hr]) h) c ⟨positiveIR_of_IZ hz.1,hz.2⟩)
      fun d ⟨nr,_,hnr,hr,hdr⟩=>?_)
    rw [Nat.zero_add] at hnr hdr
    have rflag:=PositiveIR.done hnr hr.1 hdr
    refine ifOkElse_ok (fun hrpass=>?_) fun hrfail=>?_
    · have he:nr=p.k:=hdr.resolve_right hrpass
      subst he
      refine WP.seq (WP.mono (pairedHintChallenge_ok hp hstk hr.2 hr.1) fun c' hc'=>?_)
      refine WP.seq (WP.mono (optimizedHint_paired_vector_ok hp hc'.2 hc'.1) fun e he=>?_)
      refine WP.seq (WP.mono (WP.pairedRoots (positiveOnesOk_ok hc he.1) he.2 (Nat.zero_le _) hS) fun f hf=>?_)
      exact WP.pairedRoots (positiveKBranch_ok hp hc hf.1) hf.2 (Nat.zero_le _) hS
    · have flag : d.gpr .x24=0 := by
        rw [rflag]; exact bit_zero.mpr (fun h=>(bit_ne.mpr h) (by rw [←rflag]; exact hrfail))
      have fail : ¬ PassV p σ (p.ℓ*t) := by
        intro hpass
        exact (bit_ne.mpr (show ZOk p σ (p.ℓ*t) ∧ R0Ok p σ (p.ℓ*t) from ⟨hpass.1,hpass.2.1⟩))
          (by rw [←rflag]; exact hrfail)
      exact WP.mono (WP.pairedRoots (positiveReject_ok hp hc hr.1.1.b.l hr.1.1.b.sampled fail flag)
        hr.2 (Nat.zero_le _) hS) fun _ hu=>⟨.inr hu.1,hu.2⟩
  · have flag : c.gpr .x24=0 := by
      rw [zflag]; exact bit_zero.mpr (fun h=>(bit_ne.mpr h) (by rw [←zflag]; exact hzfail))
    have fail : ¬ PassV p σ (p.ℓ*t) := by
      intro hpass
      exact (bit_ne.mpr hpass.1) (by rw [←zflag]; exact hzfail)
    exact WP.mono (WP.pairedRoots (positiveReject_ok hp hc hz.1.1.b.l hz.1.1.b.sampled fail flag)
      hz.2 (Nat.zero_le _) hS) fun _ hu=>⟨.inr hu.1,hu.2⟩

end VG.Proof.MlDsa.AArch64.Sign
