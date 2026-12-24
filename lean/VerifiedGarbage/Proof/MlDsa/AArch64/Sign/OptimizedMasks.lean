module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Optimized
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedInitialization
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedMasks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCallTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.LazyInv
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.MaskPairStep
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCalls
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecode
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlKem.Mem


/-! ## MlDsa.AArch64.Sign.OptimizedInitialization -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
open VG.Spec.Sha3 (bytesAt)

/-- The tables of the secret vectors, `t̂₀` and the mask seed `ρ″`. -/
structure LazyIK (p : Params) (S : Nat) (σ s : State) : Prop where
  d : LazyID p S σ (nTab p) p.k s
  rpp : bytesAt s.mem (pa s (sc oMS)) 64=rppOf p σ

theorem seedWrites_ok {p : Params} (hp : Ok3 p) :
    ∀ w∈[(sc 0,200),(sc 200,640),(sc oMS,64)],inB (sgW p) w.1 w.2=true := by
  rcases hp with rfl | rfl | rfl <;> decide

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

theorem lazySeed_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) {σ s : State} (hs : LazyID p S σ (nTab p) p.k s) :
    WP isa (maskSeed keccak.callee) s (LazyIK p S σ) := by
  obtain ⟨_,_,hc,hkeep,_,hsk⟩ := dChk_spec (dChk_ok hp)
  refine WP.mono_syms (shake_ok hP.stk hP.s64 hs.im.st.lay (by simp) hc)
    fun t ⟨hpt,_,hb⟩ hy => ⟨hs.step hpt hy hkeep (seedWrites_ok hp),?_⟩
  rw [hpt.pa (by decide),hb]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  show H (bytesAt s.mem (pa s (.x25,32)) 32 ++ (bytesAt s.mem (pa s (sc oRND)) 32 ++
    bytesAt s.mem (pa s (.x27,0)) 64)) 64 = _
  rw [sk_slice hs.im.st (o := 32) (len := 32) (by omega_using [hsk]),hs.im.st.rnd,hs.im.st.mu,← List.append_assoc]

end VG.Proof.MlDsa.AArch64.Sign

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Sign/OptimizedMaskVector.lean`, which only this module imported.
section

/-! ## From `OptimizedMask.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

/-- Check both slot permissions and preservation of the sampled mask. -/
def optimizedMaskChk (p : Params) (r : Nat) : Bool :=
  inB (sgR p++sgW p) (yhP p r) 1024 && inB (sgR p++sgW p) (yP p r) 1024 &&
  inB (sgW p) (yhP p r) 1024 && sepB (sgR p) (sgW p) (yhP p r) 1024 (yP p r) 1024 &&
  keepB (sgR p) (sgW p) [(yhP p r,1024)] (yP p r) 1024 &&
  stChk p [(yhP p r,1024)]

theorem optimizedMaskReady {p : Params} {S : Nat} {σ s : State} {r : Nat}
    (hc : optimizedMaskChk p r=true) (hs : RootedSt p S σ s)
    (hf : Reduced s.mem (pa s (yP p r))) : NttOutCallReady (yhP p r) (yP p r) s := by
  simp only [optimizedMaskChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨ho,hi⟩,hw⟩,hd⟩,_⟩,_⟩ := hc
  exact ⟨hs.1.lay.nwp ho,hs.1.lay.nwp hi,hs.2.nttTableAt (hs.1.lay.inW hw),hf,
    hs.1.lay.disj hd,Covers.cons (hs.1.lay.cR hi)
      (Covers.cons hs.2.forward.readable (hs.1.lay.cR ho)),hs.1.lay.cW hw⟩

/-- The direct-source transform leaks no mask coefficient values. -/
theorem optimizedMaskFinish_tr {p : Params} {S : Nat} {r : Nat}
    (hc : optimizedMaskChk p r=true) {Q : State → State → Prop}
    (hQ : ∀ x y,Q x y →
      (∃ σ,RootedSt p S σ x) ∧ (∃ σ,RootedSt p S σ y) ∧
      Reduced x.mem (pa x (yP p r)) ∧ Reduced y.mem (pa y (yP p r)) ∧
      x.gpr .x26=y.gpr .x26 ∧ x.sp=y.sp ∧
      x.syms "VG_MLDSA_NTT_EXPANDED"=y.syms "VG_MLDSA_NTT_EXPANDED") :
    RelCT isa Q (Impl.MlDsa.AArch64.Sign.Optimized.maskFinish p r) fun _ _ => True := by
  apply lazyNttOutAt_tr (S := S) (ptr_ok (by change Reg.x26∈keptRegs; decide)) (ptr_ok (by change Reg.x26∈keptRegs; decide))
  intro x y hxy
  obtain ⟨⟨σx,hx⟩,⟨σy,hy⟩,rx,ry,h28,hsp,ht⟩ := hQ x y hxy
  exact ⟨optimizedMaskReady hc hx rx,optimizedMaskReady hc hy ry,
    by simp only [pa,h28],by simp only [pa,h28],hsp,ht⟩

end VG.Proof.MlDsa.AArch64.Sign

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc seqR)
open VG.Proof.MlDsa.Sign
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.AArch64.Optimized

structure LazyIL (p : Params) (S : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  k : LazyIK p S σ s
  kap : s.mem.readW (pa s (sc oKAP)) 64=BitVec.ofNat 64 (p.ℓ*t)
  cnt : s.mem.readW (pa s (sc oCNT)) 64=BitVec.ofNat 64 (814-t)
  t_lt : t<814
  rej : RejT p σ t

theorem LazyIL.st {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (h : LazyIL p S σ t s) : St p S σ s := h.k.d.im.st

theorem LazyIL.step {p : Params} {S : Nat} {σ s u : State} {t : Nat}
    (h : LazyIL p S σ t s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s u ws) (hy : u.syms=s.syms) (hc : ilChk p ws=true)
    (hw : ∀w∈ws,inB (sgW p) w.1 w.2=true) : LazyIL p S σ t u := by
  simp only [ilChk,ikChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hd,hr⟩,hk⟩,hn⟩ := hc
  have L := h.st.lay
  exact ⟨⟨h.k.d.step hP hy hd hw,(L.keepBytes hP hr).trans h.k.rpp⟩,
    (L.keepW hP hk).trans h.kap,(L.keepW hP hn).trans h.cnt,h.t_lt,h.rej⟩

structure LazyICm (p : Params) (S : Nat) (σ : State) (t r : Nat) (s : State) : Prop where
  l : LazyIL p S σ t s
  y : Fam s (yBase p) r (Yv p σ (p.ℓ*t))
  yh : PosFam s (yhBase p) r (YHv p σ (p.ℓ*t))

def lazyIcmChk (p : Params) (ws : List (Ptr × Nat)) (r : Nat) : Bool :=
  icmChk p ws r && ws.all (fun w => inB (sgW p) w.1 w.2)

theorem LazyICm.step {p : Params} {S : Nat} {σ s u : State} {t r : Nat}
    (h : LazyICm p S σ t r s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s u ws) (hy : u.syms=s.syms) (hc : lazyIcmChk p ws r=true) :
    LazyICm p S σ t r u := by
  simp only [lazyIcmChk,icmChk,Bool.and_eq_true,List.all_eq_true] at hc
  obtain ⟨⟨⟨hl,hyc⟩,hyt⟩,hw⟩ := hc
  exact ⟨h.l.step hP hy hl hw,h.y.keep h.l.st.lay hP hyc,h.yh.keep h.l.st.lay hP hyt⟩

/-- What the seed of mask `x` at `d` needs, when `r` masks are ready. -/
def lazySeedChk (p : Params) (r d x : Nat) : Bool :=
  seedChk (sgR p) (sgW p) d && lazyIcmChk p (seedWrites d) r && decide (p.ℓ*813+x<2^16) && decide (x<4096)

theorem kappa_lt {p : Params} {t x : Nat} (ht : t<814) (hx : p.ℓ*813+x<2^16) : p.ℓ*t+x<2^16 := by
  have := Nat.mul_le_mul_left p.ℓ (show t≤813 by omega_using [ht])
  omega_using [hx, this]

/-- The standard 66-byte seed of mask `x` at `d`, preserving the earlier masks and signing state. -/
theorem lazySeedAt_ok {p : Params} {D : Nat} {σ s : State} {t r d x : Nat}
    (hc : lazySeedChk p r d x=true) (h : LazyICm p D σ t r s) :
    WP isa (maskSeedAt d x) s fun u => LazyICm p D σ t r u ∧ PPostB D s u (seedWrites d) ∧
      bytesAt u.mem (pa u (sc d)) 66=rppOf p σ++integerToBytes (p.ℓ*t+x) 2 := by
  simp only [lazySeedChk,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨cs,ci,hx,hr⟩ := hc
  exact WP.mono_syms (maskSeedAt_ok h.l.st.lay cs hr (kappa_lt h.l.t_lt hx) h.l.k.rpp h.l.kap)
    fun u ⟨hu,hb⟩ hy => ⟨h.step hu hy ci,hu,hb⟩

def lazyFinishChk (p : Params) (n r : Nat) : Bool :=
  optimizedMaskChk p r && lazyIcmChk p [(yhP p r,1024)] r &&
    famChk (sgR p) (sgW p) [(yhP p r,1024)] (yBase p) n

theorem lazyFinish_ok {p : Params} {S : Nat} {σ s : State} {t n r : Nat}
    (hr : r<n) (hc : lazyFinishChk p n r=true) (h : LazyICm p S σ t r s)
    (hy : Fam s (yBase p) n (Yv p σ (p.ℓ*t))) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.maskFinish p r) s fun u =>
      LazyICm p S σ t (r+1) u ∧ Fam u (yBase p) n (Yv p σ (p.ℓ*t)) := by
  simp only [lazyFinishChk,optimizedMaskChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨ho,hi⟩,hw⟩,hd⟩,_⟩,_⟩,hc⟩,hykeep⟩ := hc
  have hf : PolyIs s.mem (pa s (yP p r)) (Yv p σ (p.ℓ*t) r) := hy r hr
  have ht : ForwardRoots s (pa s (yhP p r)) :=
    ⟨h.l.k.d.roots.nttTableAt (h.l.st.lay.inW hw),h.l.k.d.roots.forward.readable⟩
  refine WP.mono_syms (lazyNttOutAt_layout h.l.st.lay ho hi hw hd ht hf.1)
    fun u ⟨hu,_,hqu⟩ hsym => ?_
  have H := h.step hu hsym hc
  have hyu := hy.keep h.l.st.lay hu hykeep
  refine ⟨⟨H.l,fun j hj => hyu j (by omega_using [hr, hj]),H.yh.snoc ?_⟩,hyu⟩
  change LazyPolyIs u.mem (pa u (yhP p r)) _
  rw [hu.pa (h.l.st.lay.ptrBs ho)]
  rw [hf.2] at hqu
  exact hqu

def lazyPairStepChk (p : Params) (r : Nat) : Bool :=
  lazySeedChk p r oMP r && lazySeedChk p r (oMP+66) (r+1) &&
  keepB (sgR p) (sgW p) (seedWrites (oMP+66)) (sc oMP) 66 &&
  maskPairChk (sgR p) (sgW p) (sc oMP) (yP p r) (yP p (r+1)) (sc (oR4 p)) &&
  lazyIcmChk p [(yP p r,1024),(yP p (r+1),1024),(sc (oR4 p),8192)] r &&
  lazyFinishChk p (r+2) r && lazyFinishChk p (r+2) (r+1) &&
  decide (p.γ₁=2^17 ∨ p.γ₁=2^19)

/-- Paired expansion advances the same canonical and transformed mask
invariants by two, with the original per-polynomial seeds. -/
theorem lazyPairR_ok {D : Nat}
    {nm : String} {cd : Prog isa} (C : CalleeOk D cd (expandMaskPairContract AArch64.abi D))
    {p : Params} {σ s : State} {t r : Nat} (hc : lazyPairStepChk p r=true)
    (h : LazyICm p D σ t r s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.maskPairR p nm cd r) s (LazyICm p D σ t (r+2)) := by
  simp only [lazyPairStepChk,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨cs0,cs1,ck,cm,ci,cf0,cf1,hg⟩ := hc
  unfold Impl.MlDsa.AArch64.Sign.Optimized.maskPairR
  refine WP.seq (WP.mono (lazySeedAt_ok cs0 h) fun a ⟨hA,_,ha⟩ => ?_)
  refine WP.seq (WP.mono (lazySeedAt_ok cs1 hA) fun b ⟨hB,hb,hseed1⟩ => ?_)
  have hseed0 : bytesAt b.mem (pa b (sc oMP)) 66=
      rppOf p σ++integerToBytes (p.ℓ*t+r) 2 := by
    have hkeep := hA.l.st.lay.keepBytes hb ck
    rw [hkeep]
    exact ha
  have hseed1' : bytesAt b.mem (pa b (sc oMP)+66) 66=
      rppOf p σ++integerToBytes (p.ℓ*t+(r+1)) 2 := by
    change bytesAt b.mem (pa b (sc (oMP+66))) 66=_ at hseed1
    rw [← pa_sc_add] at hseed1
    exact hseed1
  refine WP.seq (WP.mono_syms (maskPairAt_ok hB.l.st.lay.s64 C hB.l.st.lay cm hg)
    fun c ⟨hcP,_,hy0,hy1⟩ hsy => ?_)
  rw [hseed0] at hy0
  rw [hseed1'] at hy1
  have hC := hB.step hcP hsy ci
  have hy : Fam c (yBase p) (r+2) (Yv p σ (p.ℓ*t)) := by
    refine Fam.snoc (Fam.snoc hC.y ?_) ?_
    · show PolyIs _ _ _
      rw [hcP.pa (pS_bases _)]
      exact hy0
    · show PolyIs _ _ _
      rw [hcP.pa (pS_bases _)]
      exact hy1
  refine WP.seq (WP.mono (lazyFinish_ok (by omega_using []) cf0 hC hy) fun d ⟨hD,hyD⟩ => ?_)
  exact WP.mono (lazyFinish_ok (by omega_using []) cf1 hD hyD) fun _ hu => hu.1

def lazyMaskChk (p : Params) (r : Nat) : Bool :=
  lazyIcmChk p [(sc (oMS+64),2)] r && inB (sgB p) (sc oKAP) 8 &&
  inB (sgW p) (sc (oMS+64)) 2 && maskChkS (sgR p) (sgW p) (yP p r) &&
  lazyIcmChk p [(yP p r,1024),(sc oPS,2048)] r && lazyFinishChk p (r+1) r &&
  decide (p.ℓ*813+r<2^16) && decide (r<4096) && decide (p.γ₁=2^17 ∨ p.γ₁=2^19)

theorem lazyMaskR_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    {σ s : State} {t r : Nat} (hc : lazyMaskChk p r=true) (h : LazyICm p S σ t r s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.maskR P p r) s (LazyICm p S σ t (r+1)) := by
  simp only [lazyMaskChk,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨c1,k1,w1,cm,c2,cf,hx,hr,hγ⟩ := hc
  have ht := h.l.t_lt
  have hx' : p.ℓ*t+r<2^16 := by
    have := Nat.mul_le_mul_left p.ℓ (show t≤813 by omega_using [ht]); omega_using [hx, this]
  unfold Impl.MlDsa.AArch64.Sign.Optimized.maskR
  refine WP.seq (WP.mono_syms (setKappa_okB h.l.st.lay hr hx' k1 w1 h.l.kap)
    fun s1 ⟨hP1,_,hb1⟩ hy1 => ?_)
  have I1 := h.step hP1 hy1 c1
  have hms : bytesAt s1.mem (pa s1 (sc oMS)) 66=rppOf p σ++integerToBytes (p.ℓ*t+r) 2 := by
    rw [VG.Proof.MlKem.bytesAt_add _ _ 64 2,I1.l.k.rpp,pa_sc_add,hP1.pa (by decide),hb1]
  refine WP.seq (WP.mono_syms (maskAt_ok hP I1.l.st.lay hγ cm)
    fun s2 ⟨hP2,_,hq2⟩ hy2 => ?_)
  rw [hms] at hq2
  have I2 := I1.step hP2 hy2 c2
  have hy : Fam s2 (yBase p) (r+1) (Yv p σ (p.ℓ*t)) :=
    I2.y.snoc (by
      show PolyIs _ _ _
      rw [hP2.pa (pS_bases _)]; exact hq2)
  exact WP.mono (lazyFinish_ok (by omega_using []) cf I2 hy) fun _ hu => hu.1

def lazyMasksChk (p : Params) : Bool :=
  (List.range (p.ℓ/2)).all (fun j => lazyPairStepChk p (2*j)) &&
  (List.range p.ℓ).all (lazyMaskChk p)

theorem lazyMasksChk_ok {p : Params} (hp : Ok3 p) : lazyMasksChk p=true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem lazyMasksPaired_ok {P : Prims} {S : Nat} (hP : PrimsOk P S)
    {nm : String} {cd : Prog isa} (C : CalleeOk S cd (expandMaskPairContract AArch64.abi S))
    {p : Params} {σ s : State} {t : Nat} (hc : lazyMasksChk p=true)
    (h : LazyIL p S σ t s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.masksPaired P p nm cd) s (LazyICm p S σ t p.ℓ) := by
  simp only [lazyMasksChk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hc
  unfold Impl.MlDsa.AArch64.Sign.Optimized.masksPaired
  refine WP.seq (WP.mono (seqR_ok (I:=fun j => LazyICm p S σ t (2*j)) (p.ℓ/2) 0
    (fun j _ hj u hu => ?_) s ⟨h,fun _ h => by omega,fun _ h => by omega⟩) fun a ha => ?_)
  · simpa only [Nat.mul_add,Nat.mul_one] using lazyPairR_ok C (hc.1 j (by omega_using [hj])) hu
  · have he : 2*(p.ℓ/2)+p.ℓ%2=p.ℓ := by omega_using []
    rw [Nat.zero_add] at ha
    have hw := seqR_ok (I:=fun r => LazyICm p S σ t r) (p.ℓ%2) (2*(p.ℓ/2))
      (fun r _ hr u hu => lazyMaskR_ok hP (hc.2 r (by omega_using [hr])) hu) a ha
    simpa only [he] using hw

theorem lazyMasks_ok {P : Prims} {S : Nat} (hP : PrimsOk P S)
    {p : Params} {σ s : State} {t : Nat} (hc : lazyMasksChk p=true) (h : LazyIL p S σ t s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.masks P p) s (LazyICm p S σ t p.ℓ) := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.masks
  split
  · exact lazyMasksPaired_ok hP hP.expandMaskPair hc h
  · simp only [lazyMasksChk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hc
    simpa only [Nat.zero_add] using seqR_ok (I:=fun r => LazyICm p S σ t r) p.ℓ 0
      (fun r _ hr _ hh => lazyMaskR_ok hP (hc.2 r (by omega_using [hr])) hh) s
      ⟨h,fun _ h => by omega,fun _ h => by omega⟩

end VG.Proof.MlDsa.AArch64.Sign
