module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedMasks
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Optimized
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.DotCallTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.LazyInv
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseC
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseCBase
import VerifiedGarbage.Proof.MlKem.Mem

/-! ### `MlDsa.AArch64.Sign.OptimizedDot`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg sc)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.AArch64.Optimized.Inverse

abbrev dotWrites (p : Params) (i : Nat) : List (Ptr × Nat) := [(wP p i,1024),(sc oPS,1024)]

def optimizedDotChk (p : Params) (i : Nat) : Bool :=
  let o := wP p i; let b := yhP p 0; let z := sc oPS
  inB (sgR p++sgW p) o 1024 &&
  inB (sgR p++sgW p) b (1024*p.ℓ) && inB (sgR p++sgW p) z 1024 &&
  inB (sgW p) o 1024 && inB (sgW p) z 1024 &&
  sepB (sgR p) (sgW p) o 1024 b (1024*p.ℓ) &&
  sepB (sgR p) (sgW p) o 1024 z 1024 &&
  sepB (sgR p) (sgW p) b (1024*p.ℓ) z 1024 && stChk p (dotWrites p i)

theorem optimizedDotReady {p : Params} {S : Nat} {σ s : State} {i : Nat} {a : Ptr} {f : Nat → Poly}
    (hc : optimizedDotChk p i=true) (hs : RootedSt p S σ s)
    (ha : RowA p S a f s)
    (hb : ∀j<p.ℓ,LazyReduced s.mem (pa s (yhP p 0)+BitVec.ofNat 64 (1024*j))) :
    DotCallReady p.ℓ (wP p i) a (yhP p 0) (sc oPS) s := by
  simp only [optimizedDotChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ro,rb⟩,rz⟩,wo⟩,wz⟩,ob⟩,oz⟩,bz⟩,_⟩ := hc
  have L := hs.1.lay
  refine ⟨L.nwp ro,ha.fit,L.nwp rb,L.nwp rz,hs.2.inverse.held,hs.2.inverse.fit,?_,
    (ha.apart_in wo).symm,L.disj ob,L.disj oz,ha.apart_in wz,L.disj bz,rowReduced_of_canonical fun j hj => (ha.val j hj).1,hb,?_,?_,hs.2.inverse.aligned⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact hs.2.inverse.apart_write (L.inW wo)
    · exact hs.2.inverse.apart_write (L.inW wz)
  · exact Covers.cons (Covers.one ha.read) (Covers.cons (L.cR rb)
      (Covers.cons hs.2.inverse.readable (Covers.cons (L.cR ro) (L.cR rz))))
  · exact Covers.cons (L.cW wo) (L.cW wz)

/-- Fused row arithmetic preserves all polynomial families outside its two
write slots. The returned frame can be applied directly to Fam/PosFam. -/
theorem optimizedDot_ok {p : Params} {S : Nat} {σ s : State} {i : Nat} {a : Ptr} {f : Nat → Poly}
    (hp : Ok3 p) (hc : optimizedDotChk p i=true) (hs : RootedSt p S σ s)
    (ha : RowA p S a f s)
    (hb : ∀j<p.ℓ,LazyReduced s.mem (pa s (yhP p 0)+BitVec.ofNat 64 (1024*j))) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.rowAt p i a) s fun t =>
      RootedSt p S σ t ∧ t.gpr .x24=s.gpr .x24 ∧ PPostB S s t (dotWrites p i) ∧
      PolyIs t.mem (pa t (wP p i)) (nttInv (dotNTT
        (fun j => signedPolyAt s.mem (pa s a+BitVec.ofNat 64 (1024*j)))
        (fun j => signedPolyAt s.mem (pa s (yhP p 0)+BitVec.ofNat 64 (1024*j))) p.ℓ)) := by
  have ready := optimizedDotReady hc hs ha hb
  simp only [optimizedDotChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ro,rb⟩,rz⟩,wo⟩,wz⟩,_⟩,_⟩,_⟩,st⟩ := hc
  have hn : p.ℓ=4 ∨ p.ℓ=5 ∨ p.ℓ=7 := by rcases hp with rfl | rfl | rfl <;> decide
  have L := hs.1.lay
  refine WP.mono_syms (dotAt_ok L.s64 hn (ptr_ok (L.ptrBs ro)) (ptr_ok ha.kept)
    (ptr_ok (L.ptrBs rb)) (ptr_ok (L.ptrBs rz)) ready) fun t ⟨hP,hv⟩ hy => ?_
  have hpB : PPostB S s t (dotWrites p i) := hP.b
  refine ⟨hs.step hpB hy st ?_,hP.cs .x24 (by decide) (by decide),hpB,?_⟩
  · intro w hw
    simp only [dotWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact wo
    · exact wz
  · rw [hpB.pa (L.ptrBs ro)]; exact hv

theorem dot_pS_addr (s : State) (b j : Nat) :
    pa s (pS (b+j))=pa s (pS b)+BitVec.ofNat 64 (1024*j) := by
  simp only [pa,oP, Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

/-- Only public addresses and static table identity enter the call trace. -/
theorem optimizedDot_tr {p : Params} {S : Nat} {i : Nat} {a : Ptr} (hk : a.1 ∈ keptRegs) (hp : Ok3 p)
    (hc : optimizedDotChk p i=true) {Q : State → State → Prop}
    (hQ : ∀x y,Q x y → (∃σ,RootedSt p S σ x) ∧ (∃σ,RootedSt p S σ y) ∧
      (∃f,RowA p S a f x) ∧
      (∀j<p.ℓ,LazyReduced x.mem (pa x (yhP p 0)+BitVec.ofNat 64 (1024*j))) ∧
      (∃f,RowA p S a f y) ∧
      (∀j<p.ℓ,LazyReduced y.mem (pa y (yhP p 0)+BitVec.ofNat 64 (1024*j))) ∧
      pa x a=pa y a ∧ x.gpr .x26=y.gpr .x26 ∧ x.sp=y.sp ∧
      x.syms "VG_MLDSA_INV_FOLDED"=y.syms "VG_MLDSA_INV_FOLDED") :
    RelCT isa Q (Impl.MlDsa.AArch64.Sign.Optimized.rowAt p i a) fun _ _ => True := by
  have hn : p.ℓ=4 ∨ p.ℓ=5 ∨ p.ℓ=7 := by rcases hp with rfl | rfl | rfl <;> decide
  apply dotAt_tr (S:=S) hn
    (ptr_ok (by change Reg.x26∈keptRegs; decide))
    (ptr_ok hk)
    (ptr_ok (by change Reg.x26∈keptRegs; decide))
    (ptr_ok (by change Reg.x26∈keptRegs; decide))
  intro x y hxy
  obtain ⟨⟨σx,hx⟩,⟨σy,hy⟩,⟨_,ax⟩,bx,⟨_,ay⟩,by',ha,h28,hsp,ht⟩ := hQ x y hxy
  exact ⟨optimizedDotReady hc hx ax bx,optimizedDotReady hc hy ay by',
    by simp only [pa,h28],ha,by simp only [pa,h28],
    by simp only [pa,h28],hsp,ht⟩

end VG.Proof.MlDsa.AArch64.Sign

end

end


-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Sign/OptimizedCommitment.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

structure LazyICw (p : Params) (S : Nat) (σ : State) (t i : Nat) (s : State) : Prop where
  masks : LazyICm p S σ t p.ℓ s
  w : Fam s (wBase p) i (Wv p σ (p.ℓ*t))

def lazyRowChk (p : Params) (i : Nat) : Bool :=
  optimizedDotChk p i && lazyIcmChk p (dotWrites p i) p.ℓ &&
    famChk (sgR p) (sgW p) (dotWrites p i) (wBase p) i

theorem lazyRowChk_ok {p : Params} (hp : Ok3 p) : ∀i<p.k,lazyRowChk p i=true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- `rowW` runs `rowAt` of the row of `Â`, wherever it is. -/
theorem rowW_of {p : Params} {S : Nat} {σ s : State} {i : Nat} {Q : State → Prop} (h : IM p S σ s)
    (hw : WP isa (Impl.MlDsa.AArch64.Sign.Optimized.rowAt p i (rowPtr p σ i)) s Q) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.rowW p i) s Q := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.rowW
  refine WP.ite (M := isa) (s.gpr .x22 != 0) rfl (fun hn => ?_) (fun hn => ?_)
  · have h0 : ¬σ.gpr .x6 = 0 := by rw [← h.x22]; exact bne_iff_ne.mp hn
    rwa [rowPtr, ite_eq_right h0] at hw
  · have h0 : σ.gpr .x6 = 0 := by rw [← h.x22]; simpa using hn
    rwa [rowPtr, ite_eq_left h0] at hw

theorem lazyRowW_ok {p : Params} {S : Nat} {σ s : State} {t i : Nat}
    (hp : Ok3 p) (hi : i<p.k) (h : LazyICw p S σ t i s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.rowW p i) s (LazyICw p S σ t (i+1)) := by
  have hc := lazyRowChk_ok hp i hi
  simp only [lazyRowChk,Bool.and_eq_true] at hc
  obtain ⟨⟨hd,hm⟩,hw⟩ := hc
  have hR := h.masks.l.k.d.im.A i hi
  have hA j (hj : j<p.ℓ) : PolyIs s.mem
      (pa s (rowPtr p σ i)+BitVec.ofNat 64 (1024*j)) (Am p σ i j) := by
    rw [← aVal_ij hj]; exact hR.val j hj
  have hB j (hj : j<p.ℓ) : LazyPolyIs s.mem
      (pa s (yhP p 0)+BitVec.ofNat 64 (1024*j)) (YHv p σ (p.ℓ*t) j) := by
    have hv := h.masks.yh j hj
    change LazyPolyIs s.mem (pa s (pS (yhBase p+j))) _ at hv
    rw [dot_pS_addr] at hv
    simpa only [yhP,Nat.add_zero] using hv
  refine rowW_of h.masks.l.k.d.im (WP.mono_syms (optimizedDot_ok hp hd ⟨h.masks.l.st,h.masks.l.k.d.roots⟩ hR
    (fun j hj => (hB j hj).bound)) fun u ⟨_,_,hP,hv⟩ hy => ?_)
  refine ⟨h.masks.step hP hy hm,(h.w.keep h.masks.l.st.lay hP hw).snoc ?_⟩
  change PolyIs u.mem (pa u (wP p i)) _
  have he : dotNTT
      (fun j => signedPolyAt s.mem (pa s (rowPtr p σ i)+BitVec.ofNat 64 (1024*j)))
      (fun j => signedPolyAt s.mem (pa s (yhP p 0)+BitVec.ofNat 64 (1024*j))) p.ℓ =
      dotNTT (Am p σ i) (YHv p σ (p.ℓ*t)) p.ℓ := by
    unfold dotNTT
    apply congrArg (fun xs : List Poly => xs.foldl add zero)
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    dsimp only
    rw [(LazyPolyIs.of_canonical (hA j hj)).value,(hB j hj).value]
  rw [he] at hv
  exact hv

/-- All matrix rows use the fused dot/inverse kernel while preserving the
mask vectors and the secret transforms for the later response checks. -/
theorem lazyRows_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (h : LazyICm p S σ t p.ℓ s) :
    WP isa (VG.Impl.MlDsa.AArch64.Call.seqR
      (Impl.MlDsa.AArch64.Sign.Optimized.rowW p) 0 p.k) s (LazyICw p S σ t p.k) := by
  simpa only [Nat.zero_add] using seqR_ok (I := fun i s => LazyICw p S σ t i s) p.k 0
    (fun i _ hi s hs => lazyRowW_ok hp (by omega_using [hi]) hs) s ⟨h,by simp [Fam]⟩

end VG.Proof.MlDsa.AArch64.Sign
end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Spec.Sha3 (bytesAt)

theorem LazyICw.step {p : Params} {S : Nat} {σ s u : State} {t i : Nat}
    (h : LazyICw p S σ t i s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s u ws) (hy : u.syms=s.syms) (hc : icwChk p ws i=true)
    (hw : ∀w∈ws,inB (sgW p) w.1 w.2=true) : LazyICw p S σ t i u := by
  simp only [icwChk,Bool.and_eq_true] at hc
  have hm : lazyIcmChk p ws p.ℓ=true := by
    simp only [lazyIcmChk,Bool.and_eq_true,List.all_eq_true]
    exact ⟨hc.1,hw⟩
  exact ⟨h.masks.step hP hy hm,h.w.keep h.masks.l.st.lay hP hc.2⟩

structure LazyICh (p : Params) (S : Nat) (σ : State) (t i : Nat) (s : State) : Prop where
  c : LazyICw p S σ t p.k s
  w1 : bytesAt s.mem (pa s (sc oW1)) (w1Len p*i)=w1Enc p σ (p.ℓ*t) i

theorem packWrite_ok {p : Params} (hp : Ok3 p) : ∀i<p.k,
    inB (sgW p) (sc (oW1+w1Len p*i)) (w1Len p)=true := by
  rcases hp with rfl | rfl | rfl <;> decide

theorem lazyW1R_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) {σ s : State} {t i : Nat} (hi : i<p.k)
    (hc : hChk p i=true) (h : LazyICh p S σ t i s) :
    WP isa (w1R P p i) s (LazyICh p S σ t (i+1)) := by
  simp only [hChk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨cr,ck⟩,ce⟩,hg⟩ := hc
  unfold w1R
  refine WP.mono_syms (highPackAt_ok hP.s64 (hP.highPack p.γ₂ hg) h.c.masks.l.st.lay cr (h.c.w i hi).1)
    fun u ⟨hPu,_,hq⟩ hy => ?_
  have Iu := h.c.step hPu hy ck (by simpa using packWrite_ok hp i hi)
  rw [(h.c.w i hi).2] at hq
  refine ⟨Iu,?_⟩
  have b1 : bytesAt u.mem (pa u (sc oW1)) (w1Len p*i)=w1Enc p σ (p.ℓ*t) i := by
    rw [h.c.masks.l.st.lay.keepBytes hPu ce,h.w1]
  have b2 : bytesAt u.mem (pa u (sc (oW1+w1Len p*i))) (w1Len p)=
      simpleBitPack (VG.Proof.MlDsa.Sign.w1F p (Am p σ) (rppOf p σ) (p.ℓ*t) i) (w1Max p) := by
    rw [hPu.pa (sc_bases _),hq]
    rfl
  rw [Nat.mul_succ,VG.Proof.MlKem.bytesAt_add,pa_sc_add,b1,b2,w1Enc,w1Enc,
    List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem lazyPackRows_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) {σ s : State} {t : Nat} (h : LazyICw p S σ t p.k s) :
    WP isa (VG.Impl.MlDsa.AArch64.Call.seqR (w1R P p) 0 p.k) s (LazyICh p S σ t p.k) := by
  have hc := cChk_ok hp
  simp only [cChk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨hh,_⟩,_⟩ := hc
  simpa only [Nat.zero_add] using seqR_ok (I := fun i s => LazyICh p S σ t i s) p.k 0
    (fun i _ hi s hs => lazyW1R_ok hP hp (by omega_using [hi]) (hh i (by omega_using [hi])) hs) s
    ⟨h,by simp [w1Enc]; rfl⟩

end VG.Proof.MlDsa.AArch64.Sign
