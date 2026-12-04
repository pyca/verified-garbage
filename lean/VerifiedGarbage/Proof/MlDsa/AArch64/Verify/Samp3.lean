module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Call3
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MatrixMask
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Range

/-! Three-way matrix expansion during verification: preserve decoded hints and z, and mask failed batches without a branch. -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Bounds rejNTTPoly minBounds)
open VG.Proof.MlDsa (Reduced polyAt coeffAt poly4 seed4)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.KeyGen (masked_one masked_zero)

/-- `VA`, and `ρ` in the three seed slots. -/
structure VRs (p : Params) (σ : State) (e : Nat) (s : State) : Prop where
  va : VA p σ e s
  pre : ∀ k < 3,bytesAt s.mem (pa s (sc (oSA4+34*k))) 32 = (vPk p σ).take 32

structure VS (p : Params) (σ : State) (e j : Nat) (s : State) : Prop where
  vr : VRs p σ e s
  done : ∀ k < j,bytesAt s.mem (pa s (sc (oSA4+34*k))) 34 = seedOf p σ (e+k)

theorem VS.va {p : Params} {σ : State} {e j : Nat} {s : State} (h : VS p σ e j s) : VA p σ e s := h.vr.va

theorem VRs.keep {p : Params} (hF : VFacts p) {S : Nat} {σ : State} (hp : vPre p S σ) {e : Nat} {s t : State}
    (h : VRs p σ e s) {ws : List (Ptr × Nat)} (hP : PPostB S s t ws) (ha : VA p σ e t ∨ VAChk p e ws)
    (hc : ∀ k < 3,keepB (vR p) (vW p) ws (sc (oSA4+34*k)) 32 = true)
    (h24 : t.gpr .x24 = s.gpr .x24) : VRs p σ e t :=
  ⟨ha.elim id fun c => h.va.keep hF hp hP c h24,fun k hk => by
    rw [(h.va.vz.vc.lay hF hp).keepBytes hP (hc k hk)]; exact h.pre k hk⟩

/-- `ρ` in the seed slots below `j`. -/
structure VRho (p : Params) (σ : State) (j : Nat) (s : State) : Prop where
  va : VA p σ 0 s
  done : ∀ k < j,bytesAt s.mem (pa s (sc (oSA4+34*k))) 32 = (vPk p σ).take 32

theorem vrho_ok {p : Params} (hF : VFacts p) {S : Nat} {σ : State} (hp : vPre p S σ) {j : Nat} (hj : j < 3)
    {s : State} (h : VRho p σ j s) : WP isa (.block (copySeed j)) s (VRho p σ (j+1)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := scr_eq p
  have L := h.va.vz.vc.lay hF hp
  refine WP.mono (copySeed_generic L (by vlayd) (by vlayd) (by vlayd)) fun t ⟨hP,hk1,hb⟩ => ?_
  refine ⟨h.va.keep hF hp hP (by vachk hF) (hk1.get .x24),fun k hk => ?_⟩
  by_cases heq : k = j
  · subst k
    rw [sc_pa hP,hb,h.va.rho]
  · rw [L.keepBytes hP (by vlayd)]
    exact h.done k (by omega_using [hk, heq])

theorem vrhos_piece {p : Params} (hF : VFacts p) {S : Nat} :
    VPiece p S (VA p · 0) (VRs p · 0) (.block ((List.range 3).flatMap copySeed)) :=
  ⟨fun _ s hp h => WP.mono (wp_range_flatMap (M := isa) (N := 3) (fun j t => VRho p _ j t)
      (fun _ _ hj ht => vrho_ok hF hp hj ht) 3 (by omega_using []) s ⟨h,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩)
      fun _ ht => ⟨ht.va,ht.done⟩,
    vrel_of (Q := VTwo p S) (taintRel [.x28] (fun _ _ h => VTwo.x28 h)
      (show (taint.check (Taint.ofRegs [.x28]) (.block ((List.range 3).flatMap copySeed)) (.block [])).isSome = true
        from by with_unfolding_all rfl))
      fun _ _ _ _ hp hp' hq h h' => vc_two hF hp hp' hq h.vz.vc h'.vz.vc⟩

theorem vslots_ok {p : Params} (hF : VFacts p) {S : Nat} {σ : State} (hp : vPre p S σ)
    {e : Nat} (he : e < p.k*p.ℓ) {s : State} (h : VRs p σ e s) :
    WP isa (setIdx3 p.ℓ e) s (VS p σ e 3) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := scr_eq p
  have L := h.va.vz.vc.lay hF hp
  have hl' : p.ℓ ∈ [4,5,7] ∧ p.k*p.ℓ ≤ 56 := by vlayd
  refine WP.mono (setIdx3_ok L (by vlayd) p.ℓ e) fun t ⟨hP,hk2,hb⟩ => ?_
  have hr : VRs p σ e t := h.keep hF hp hP (.inr (by vachk hF)) (fun k hk => by vlayd) (hk2.get .x24)
  refine ⟨hr,fun k hk => ?_⟩
  have b := hb k hk
  rw [idxBytes_ok p.ℓ hl'.1 e (Nat.lt_of_lt_of_le he hl'.2) k hk,← sc_pa hP] at b
  rw [bytes34,hr.pre k hk,sc_add,seedOf,Proof.MlDsa.Verify.aSeed,integerToBytes_one,
    integerToBytes_one,List.append_assoc]
  exact congrArg (_ ++ ·) b

theorem vslots_piece {p : Params} (hF : VFacts p) {S e : Nat} (he : e < p.k*p.ℓ) :
    VPiece p S (VRs p · e) (VS p · e 3) (setIdx3 p.ℓ e) :=
  ⟨fun _ _ hp h => vslots_ok hF hp he h,
    vrel_of (Q := VTwo p S) (taintRel [.x28] (fun _ _ h => VTwo.x28 h) (slots_taint p.ℓ e))
      fun _ _ _ _ hp hp' hq h h' => vc_two hF hp hp' hq h.va.vz.vc h'.va.vz.vc⟩

theorem vseed3_eq {p : Params} {σ : State} {e : Nat} {s : State} (h : VS p σ e 3 s) {k : Nat} (hk : k < 3) :
    seed4 s.mem (pa s (sc oSA4)) k = seedOf p σ (e+k) := by
  unfold seed4
  rw [show pa s (sc oSA4)+BitVec.ofNat 64 (34*k) = pa s (sc (oSA4+34*k)) from sc_add _ _ _]
  exact h.done k hk

theorem VS.seeds {p : Params} {σ : State} {e : Nat} {s : State} (h : VS p σ e 3 s) :
    bytesAt s.mem (pa s (sc oSA4)) 102 = seedOf p σ (e+0) ++ seedOf p σ (e+1) ++ seedOf p σ (e+2) := by
  have b : ∀ k < 3,bytesAt s.mem (pa s (sc oSA4)+BitVec.ofNat 64 (34*k)) 34 = seedOf p σ (e+k) :=
    fun k hk => vseed3_eq h hk
  have b0 := b 0 (by decide)
  rw [show 34*0=0 from rfl,VG.Proof.MlKem.AArch64.ptr_zero] at b0
  rw [bytes102,b0,b 1 (by decide),b 2 (by decide)]

theorem vcall3_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {σ : State} (hp : vPre p S σ) {g : Nat} (hg : 3*g+3 ≤ p.k*p.ℓ) {s : State} (h : VS p σ (3*g) 3 s) :
    WP isa (.seq (rej3At P (sc (oR4 p)) (sc oSA4) (aP (3*g)))
      (.seq (.block and24) (mask3 (aP (3*g))))) s (VRs p σ (3*g+3)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := scr_eq p
  have L := h.va.vz.vc.lay hF hp
  refine WP.seq (WP.mono (rej3At_ok hP.s64 hP.rej3 L
    (seed := sc oSA4) (a := aP (3*g)) (ss := sc (oR4 p)) (by unfold rej3Chk; vlayd))
    fun s2 ⟨hP2,h24,hred,hout⟩ => ?_)
  have L2 := L.post hP2
  have hr01 : (s2.gpr .x0).setWidth 32 = 0 ∨ (s2.gpr .x0).setWidth 32 = 1 := by
    rcases hout with ⟨h1,_⟩ | ⟨h0,_⟩; exacts [.inr h1,.inl h0]
  refine WP.seq (WP.mono (and24_ok s2) fun s20 ⟨h20,e24⟩ => ?_)
  have hP20 : PPostB S s2 s20 [] := postB_of_keep h20.keep (by decide) (by rw [h20.mem]; exact Frame.refl _ _)
  have L20 := L2.post hP20
  have hr20 : (s20.gpr .x0).setWidth 32 = 0 ∨ (s20.gpr .x0).setWidth 32 = 1 := by rw [h20.get .x0]; exact hr01
  refine WP.mono (VG.Proof.MlDsa.AArch64.Optimized.MatrixMask.mask_ok L20 (a := aP (3*g)) (N := 48) (by decide) (by decide) (by vlayd) (by vlayd) hr20) fun s3 ⟨hP3,k3,hco⟩ => ?_
  have hP23 := PPostB.app hP20 hP3 (sc_bases _ (by simp))
  have hP13 := PPostB.app hP2 hP23 (sc_bases _ (by simp))
  have e2 : pa s2 (aP (3*g)) = pa s (aP (3*g)) := sc_pa hP2 _
  have e20 : pa s20 (aP (3*g)) = pa s2 (aP (3*g)) := sc_pa hP20 _
  rw [h20.get .x0,e20,e2,h20.mem] at hco
  have hco3 : ∀ k < 3,∀ i < 256,coeffAt s3.mem (poly4 (pa s (aP (3*g))) k) i =
      if (s2.gpr .x0).setWidth 32 = 1 then coeffAt s2.mem (poly4 (pa s (aP (3*g))) k) i else 0 :=
    fun k hk i hi => by rw [coeffAt_poly4,coeffAt_poly4]; exact hco _ (by omega_using [hk, hi])
  have e3 : ∀ k,pa s3 (aP (3*g+k)) = poly4 (pa s (aP (3*g))) k := fun k => by rw [pa_poly4,sc_pa hP13]
  obtain ⟨q,hq,h1,h0⟩ := h.va.ok
  have hA : ∀ e' < 3*g,polyAt s3.mem (pa s3 (aP e')) = polyAt s.mem (pa s (aP e')) := fun e' he' => L.keepPolyAt hP13 (by vlay)
  refine ⟨⟨h.va.vz.keep hF hp hP13 (by vzchk hF),h.va.nok,by rw [L.keepBytes hP13 (by vlayd)]; exact h.va.rho,
    fun e' he' => ?_,q && ((s2.gpr .x0).setWidth 32 == 1),?_,fun hq' e' he' => ?_,fun hq' => ?_⟩,
    fun k hk => by rw [L.keepBytes hP13 (by vlayd)]; exact h.vr.pre k hk⟩
  · by_cases hlt : e' < 3*g
    · exact L.keepRed hP13 (by vlay) (h.va.red e' hlt)
    · obtain ⟨k,rfl⟩ : ∃ k,e'=3*g+k := ⟨e'-3*g,by omega_using [hlt]⟩
      rw [e3]
      by_cases hret : (s2.gpr .x0).setWidth 32 = 1
      · exact (masked_one hret (hco3 k (by omega_using [he']))).2 (hred hret k (by omega_using [he']))
      · exact (masked_zero hret (hco3 k (by omega_using [he']))).1
  · rw [k3.get .x24,e24,h24,hq,and_flag _ (Q := (s2.gpr .x0).setWidth 32 = 1)
      (by rcases hr01 with h | h <;> rw [h] <;> decide)]
    exact flag_congr (by simp)
  · simp only [Bool.and_eq_true,beq_iff_eq] at hq'
    by_cases hlt : e' < 3*g
    · obtain ⟨b,hb⟩ := h1 hq'.1 e' hlt
      exact ⟨b,by rw [hb,hA e' hlt]⟩
    · obtain ⟨k,rfl⟩ : ∃ k,e'=3*g+k := ⟨e'-3*g,by omega_using [hlt]⟩
      rcases hout with ⟨_,hb⟩ | ⟨hret,_⟩
      · obtain ⟨b,hb⟩ := hb k (by omega_using [he'])
        exact ⟨b,by rw [e3,(masked_one hq'.2 (hco3 k (by omega_using [he']))).1,← vseed3_eq h (by omega_using [he'])]; exact hb⟩
      · rw [hq'.2] at hret; exact absurd hret (by decide)
  · cases hqq : q
    · obtain ⟨e',he',hn⟩ := h0 hqq; exact ⟨e',by omega_using [he'],hn⟩
    · rw [hqq] at hq'
      simp only [Bool.true_and,beq_eq_false_iff_ne,ne_eq] at hq'
      rcases hout with ⟨hret,_⟩ | ⟨_,k,hk,hn⟩
      · exact absurd hret hq'
      · exact ⟨3*g+k,by omega_using [hk],by rw [← vseed3_eq h hk]; exact hn⟩

end VG.Proof.MlDsa.AArch64.Verify

namespace VG.Proof.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params)
open VG.Spec.Sha3 (bytesAt)

theorem VTwo.step {p : Params} {S : Nat} {c : Prog isa} {Q : State → State → Prop}
    (hq : ∀ x y,Q x y → VTwo p S x y) (htr : RelCT isa Q c fun _ _ => True)
    (hok : ∀ x y,Q x y → (WP isa c x fun x' => ∃ W,PostB S x x' W) ∧
      (WP isa c y fun y' => ∃ W,PostB S y y' W)) : RelCT isa Q c (VTwo p S) :=
  RelCT.postDep htr (F := fun x x' => ∃ W,PostB S x x' W) hok
    fun x y x' y' h ⟨_,hx⟩ ⟨_,hy⟩ => ⟨(hq x y h).lx.post hx,(hq x y h).ly.post hy,
      fun r hr => by rw [hx.bs r (bases_kept r hr),hy.bs r (bases_kept r hr)]; exact (hq x y h).same.1 r hr,
      by rw [hx.sp,hy.sp]; exact (hq x y h).same.2⟩

theorem vcall3_piece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {g : Nat} (hg : 3*g+3 ≤ p.k*p.ℓ) : VPiece p S (VS p · (3*g) 3) (VRs p · (3*g+3))
      (.seq (rej3At P (sc (oR4 p)) (sc oSA4) (aP (3*g))) (.seq (.block and24) (mask3 (aP (3*g))))) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := scr_eq p
  refine ⟨fun _ _ hp h => vcall3_ok hP hF hp hg h,
    vrel_of (Q := fun x y => VTwo p S x y ∧ bytesAt x.mem (pa x (sc oSA4)) 102 = bytesAt y.mem (pa y (sc oSA4)) 102) ?_
      (fun _ _ _ _ hp hp' hq h h' => ⟨vc_two hF hp hp' hq h.va.vz.vc h'.va.vz.vc,by
        rw [h.seeds,h'.seeds]; simp only [seedOf,(vPub_eq hq).2.1]⟩)⟩
  have hc : rej3Chk (vR p) (vW p) (sc oSA4) (aP (3*g)) (sc (oR4 p)) = true := by unfold rej3Chk; vlayd
  have ok := fun x (L : Lay S (vR p) (vW p) x) => WP.mono (rej3At_ok hP.s64 hP.rej3 L hc)
    fun _ h => (⟨_,h.1⟩ : ∃ W,PostB S x _ W)
  have tail : RelCT isa (VTwo p S) (.seq (.block and24) (mask3 (aP (3*g)))) fun _ _ => True := by
    refine RelCT.seq (VTwo.step (fun _ _ h => h) (block_nomem_tr fun i hi _ => by
      simp only [and24,List.mem_singleton] at hi; subst hi; rfl) ?_)
      (taintRel [.x28] (fun _ _ h => VTwo.x28 h) (mask3_taint (3*g) (by omega_using [hg, hkl])))
    have f := fun z => WP.mono (and24_ok z) fun z' ⟨o,_⟩ =>
      (⟨[],postB_of_keep o.keep (by decide) (by rw [o.mem]; exact Frame.refl _ _)⟩ : ∃ W,PostB S z z' W)
    exact fun x y _ => ⟨f x,f y⟩
  exact RelCT.seq (VTwo.step (fun _ _ h => h.1)
    (rej3At_tr hP.rej3 (vOk p) hc (fun _ _ h => ⟨h.1.lx,h.1.ly,h.2,h.1.same⟩))
    (fun x y h => ⟨ok x h.1.lx,ok y h.1.ly⟩)) tail

end VG.Proof.MlDsa.AArch64.Verify

namespace VG.Proof.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params)

theorem expA3_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {g : Nat} (hg : 3*g+3 ≤ p.k*p.ℓ) : VPiece p S (VRs p · (3*g)) (VRs p · (3*g+3)) (expA3 P p g) := by
  unfold expA3
  exact VPiece.seq (vslots_piece hF (by omega_using [hg])) (vcall3_piece hP hF hg)

theorem expAll_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) :
    VPiece p S (VA p · 0) (VA p · (p.k*p.ℓ)) (expAll P p) := by
  unfold expAll
  refine (vrhos_piece hF).seq ?_
  have hB : VPiece p S (VRs p · 0) (VRs p · (3*(p.k*p.ℓ/3))) (seqR (expA3 P p) 0 (p.k*p.ℓ/3)) := by
    simpa only [Nat.zero_add,Nat.mul_zero] using
      (VPiece.seqR (I := fun g σ s => VRs p σ (3*g) s) (p.k*p.ℓ/3) 0 (fun g _ hg => expA3_vpiece hP hF (by omega_using [hg])))
  refine VPiece.mono (VPiece.seq (VPiece.mono hB (fun _ _ _ h => h) fun _ _ _ h => h.va)
    (VPiece.seqR (I := fun e σ s => VA p σ e s) (p.k*p.ℓ%3) (3*(p.k*p.ℓ/3))
      (fun e _ he => expA_vpiece hP hF (by omega_using [he])))) (fun _ _ _ h => h) (fun _ _ _ h => ?_)
  have he : 3*(p.k*p.ℓ/3)+p.k*p.ℓ%3 = p.k*p.ℓ := by omega_using []
  simpa only [he] using h

theorem samples_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) :
    VPiece p S (fun σ s => Z0 p p.ℓ σ s ∧ normOk p σ p.ℓ) (VB p) (samples P p) := by
  unfold samples sampled
  exact (copyRho_vpiece hF).seq ((expAll_vpiece hP hF).seq ((ballCall_vpiece hP hF).seq (ballTail_vpiece hF)))

end VG.Proof.MlDsa.AArch64.Verify
