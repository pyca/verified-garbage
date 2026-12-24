module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseD
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedMasks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseK
import VerifiedGarbage.Proof.MlDsa.Sign.Mem

/-! # ML-DSA signing on AArch64: what the checks of an iteration keep -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.Sha3 (bytesAt)

/-- Signed response storage remains explicit until accepted output. -/
def SignedFam (s : State) (b m : Nat) (f : Nat → Poly) (lo hi : Int) : Prop :=
  ∀j<m,SignedPl s (b+j) (f j) lo hi

theorem SignedFam.keep {S : Nat} {rbs wbs : List (Reg × Nat)} {s u : State}
    (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} {b m : Nat} {f : Nat → Poly} {lo hi : Int}
    (hP : PPostB S s u ws) (hc : famChk rbs wbs ws b m=true)
    (h : SignedFam s b m f lo hi) : SignedFam u b m f lo hi :=
  fun j hj => keepSignedPoly L hP (famChk_one hc hj) (h j hj)

theorem SignedFam.snoc {s : State} {b m : Nat} {f : Nat → Poly} {lo hi : Int}
    (h : SignedFam s b m f lo hi) (ht : SignedPl s (b+m) (f m) lo hi) :
    SignedFam s b (m+1) f lo hi := by
  intro j hj
  rcases (by omega_using [hj] : j<m ∨ j=m) with hj | rfl
  · exact h j hj
  · exact ht

/-- The challenge in the form the hints take it. -/
structure PositiveKB (p : Params) (S : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  l : PositiveIL p S σ t s
  ct : bytesAt s.mem (pa s (sc oCT)) (cLen p)=CTv p σ (p.ℓ*t)
  c : PosPl s 0 (VG.Proof.MlDsa.Sign.chF (cV p σ (p.ℓ*t)))
  sampled : (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ*t))).isSome

theorem PositiveKB.step {p : Params} {S : Nat} {σ s u : State} {t : Nat}
    (h : PositiveKB p S σ t s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s u ws) (hy : u.syms=s.syms) (hc : kbChk p ws=true)
    (hw : ∀w∈ws,inB (sgW p) w.1 w.2=true) : PositiveKB p S σ t u := by
  simp only [kbChk,Bool.and_eq_true] at hc
  exact ⟨h.l.step hP hy hc.1.1 hw,(h.l.st.lay.keepBytes hP hc.1.2).trans h.ct,
    h.c.keep h.l.st.lay hP hc.2,h.sampled⟩

/-- The challenge and its windows, as `z` and `r₀` take them. -/
structure PositiveKW (p : Params) (S : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  l : PositiveIL p S σ t s
  ct : bytesAt s.mem (pa s (sc oCT)) (cLen p)=CTv p σ (p.ℓ*t)
  c : Pl s 0 (toRq (cV p σ (p.ℓ*t)))
  sampled : (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ*t))).isSome
  chal : Chal p.τ (cV p σ (p.ℓ*t)) ∧ p.τ≤60
  win : PairWin p.η p.τ s.mem (pa s (sc oPS)) (pa s (sc oWB)) (cV p σ (p.ℓ*t))

/-- The windows of the challenge are kept by what does not write them. -/
theorem keepWin {S η τ : Nat} {rbs wbs : List (Reg × Nat)} {s u : State} (L : Lay S rbs wbs s)
    {ws : List (Ptr × Nat)} {c : IPoly} (hP : PPostB S s u ws) (hk : keepB rbs wbs ws (sc oPS) 244=true)
    (hb : keepB rbs wbs ws (sc oWB) 512=true) (hc : Chal τ c ∧ τ≤60)
    (h : PairWin η τ s.mem (pa s (sc oPS)) (pa s (sc oWB)) c) : PairWin η τ u.mem (pa u (sc oPS)) (pa u (sc oWB)) c := by
  have h1 := L.keepBytes hP hk
  have h2 := L.keepBytes hP hb
  rw [hP.pa (L.keepBs hk)] at h1 ⊢
  rw [hP.pa (L.keepBs hb)] at h2 ⊢
  exact h.congr hc.1 hc.2 (VG.Proof.MlDsa.Sign.bytes_of_bytesAt h1) (VG.Proof.MlDsa.Sign.bytes_of_bytesAt h2)

theorem PositiveKW.step {p : Params} {S : Nat} {σ s u : State} {t : Nat}
    (h : PositiveKW p S σ t s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s u ws) (hy : u.syms=s.syms) (hc : kwChk p ws=true)
    (hw : ∀w∈ws,inB (sgW p) w.1 w.2=true) : PositiveKW p S σ t u := by
  simp only [kwChk,kbChk,Bool.and_eq_true] at hc
  have L := h.l.st.lay
  exact ⟨h.l.step hP hy hc.1.1.1.1 hw,(L.keepBytes hP hc.1.1.1.2).trans h.ct,
    L.keepPoly hP hc.1.1.2 h.c,h.sampled,h.chal,keepWin L hP hc.1.2 hc.2 h.chal h.win⟩

/-- The product of the challenge and polynomial `g` of `s₁ ‖ s₂` is at `a`. -/
structure ProdIs (p : Params) (σ : State) (t g : Nat) (s : State) (a : Ptr) : Prop where
  raw : RawPolyIs s.mem (pa s a) (nttInv (multiplyNTT (VG.Proof.MlDsa.Sign.chF (cV p σ (p.ℓ*t))) (SKv p σ g)))
  small : ChallengeProduct s.mem (pa s a)

/-- The product of an odd polynomial was written with that of the one before it. -/
def OddProd (p : Params) (σ : State) (t g : Nat) (s : State) : Prop :=
  g%2=1 → g<p.ℓ+p.k → ProdIs p σ t g s (pS 2)

theorem OddProd.keep {S : Nat} {rbs wbs : List (Reg × Nat)} {p : Params} {σ s u : State} {t g : Nat}
    (h : OddProd p σ t g s) (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} (hP : PPostB S s u ws)
    (hk : keepB rbs wbs ws (pS 2) 1024=true) : OddProd p σ t g u := fun h1 h2 => by
  have hb := VG.Proof.MlDsa.Sign.bytes_of_bytesAt (L.keepBytes hP hk)
  rw [hP.pa (L.keepBs hk)] at hb
  have e : ∀i<256,coeffAt u.mem (pa s (pS 2)) i=coeffAt s.mem (pa s (pS 2)) i := fun i hi =>
    Mem.readW_congr fun j hj => by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact hb _ (by omega_using [hi,hj])
  obtain ⟨⟨r,v⟩,c⟩ := h h1 h2
  have ev : signedPolyAt u.mem (pa s (pS 2))=signedPolyAt s.mem (pa s (pS 2)) := by
    apply Vector.ext
    intro i hi
    simp only [signedPolyAt,Vector.getElem_ofFn]
    rw [e i hi]
  refine ⟨?_,?_⟩ <;> rw [hP.pa (L.keepBs hk)]
  · exact ⟨fun i hi => by rw [e i hi]; exact r i hi,ev.trans v⟩
  · intro i hi
    rw [e i hi]; exact c i hi

/-- What the product for polynomial `g` needs of the layout. -/
def prodChk (p : Params) (g : Nat) : Bool :=
  decide (g%2=1) || csChk p (sgR p) (sgW p) (g/2)

/-- The product of the challenge and polynomial `g` of `s₁ ‖ s₂`. -/
theorem challengeProduct_ok {p : Params} {S : Nat} {σ s : State} {t g : Nat}
    (h : PositiveKW p S σ t s) (hg : g<p.ℓ+p.k) (hc : prodChk p g=true) (ho : OddProd p σ t g s) :
    WP isa (prodAt p g) s fun u => PPostB S s u [(t1P,2048)] ∧ u.gpr .x24=s.gpr .x24 ∧
      ProdIs p σ t g u (prodP g) ∧ OddProd p σ t (g+1) u := by
  unfold prodAt prodP
  rcases Nat.mod_two_eq_zero_or_one g with e | e
  · rw [ite_eq_left e,e]
    simp only [prodChk,Bool.or_eq_true,decide_eq_true_eq,e,Nat.zero_ne_one,false_or] at hc
    have hj : g/2<nTab p := by unfold nTab; omega_using [hg,e]
    have eg : 2*(g/2)=g := by omega_using [e]
    refine WP.mono (sumWindowsAt_ok h.l.st.lay hc h.chal.1 ⟨h.win,h.l.k.d.tabs _ hj⟩) fun u ⟨hP,h24,hq⟩ =>
      ⟨hP,h24,?_,fun _ h1 => ?_⟩
    · have h0 := hq 0 (by decide)
      rw [show tabIx p (g/2) 0=g by unfold tabIx; rw [Nat.add_zero,ite_self,eg]] at h0
      refine ⟨?_,?_⟩ <;> rw [hP.pa (by simp)]
      exacts [h0.1,h0.2]
    · have h2 := hq 1 (by decide)
      rw [show tabIx p (g/2) 1=g+1 by unfold tabIx; rw [eg,ite_eq_left h1]] at h2
      refine ⟨?_,?_⟩ <;> rw [hP.pa (by simp)]
      exacts [h2.1,h2.2]
  · rw [ite_eq_right (by omega_using [e]),e]
    refine WP.block_nil ?_
    exact ⟨postB24 (.refl _ s) _,rfl,ho e hg,fun h2 => by omega_using [e,h2]⟩

/-- It leaks the challenge, which is public. -/
theorem challengeProduct_tr {p : Params} {S t g : Nat} (hg : g<p.ℓ+p.k) (hc : prodChk p g=true)
    {Q : State → State → Prop}
    (hQ : ∀x y,Q x y → LRel S (sgR p) (sgW p) x y ∧ ∃σ τ,PositiveKW p S σ t x ∧ PositiveKW p S τ t y ∧
      cV p σ (p.ℓ*t)=cV p τ (p.ℓ*t)) :
    RelCT isa Q (prodAt p g) fun _ _=>True := by
  unfold prodAt
  rcases Nat.mod_two_eq_zero_or_one g with e | e
  · rw [ite_eq_left e]
    simp only [prodChk,Bool.or_eq_true,decide_eq_true_eq,e,Nat.zero_ne_one,false_or] at hc
    have hj : g/2<nTab p := by unfold nTab; omega_using [hg,e]
    refine sumWindowsAt_tr (S:=S) hc fun x y h => ?_
    obtain ⟨L,σ,τ,hx,hy,he⟩ := hQ x y h
    have hw := hy.win
    rw [← he] at hw
    exact ⟨L,cV p σ (p.ℓ*t),hx.chal.1,⟨_,⟨hx.win,hx.l.k.d.tabs _ hj⟩⟩,⟨_,⟨hw,hy.l.k.d.tabs _ hj⟩⟩⟩
  · rw [ite_eq_right (by omega_using [e])]
    exact RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial

structure PositiveIZb (p : Params) (S : Nat) (σ : State) (t r : Nat) (s : State) : Prop where
  b : PositiveKW p S σ t s
  z : SignedFam s (yBase p) r (Zv p σ (p.ℓ*t)) (-(q:Int)+1) ((q:Int)-1)
  y : Fam s (yBase p+r) (p.ℓ-r) fun j => Yv p σ (p.ℓ*t) (r+j)
  w : Fam s (wBase p) p.k (Wv p σ (p.ℓ*t))
  ones : s.mem.readW (pa s (sc oONES)) 64=0

def PositiveIZ (p : Params) (S : Nat) (σ : State) (t r : Nat) (s : State) : Prop :=
  PositiveIZb p S σ t r s ∧
    s.gpr .x24=bit (∀j<r,normRq [Zv p σ (p.ℓ*t) j]<p.γ₁-p.β) ∧ OddProd p σ t r s

theorem PositiveIZb.step {p : Params} {S : Nat} {σ s u : State} {t r : Nat}
    (h : PositiveIZb p S σ t r s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s u ws) (hy : u.syms=s.syms) (hc : zfam p ws r=true)
    (hys : famChk (sgR p) (sgW p) ws (yBase p+r) (p.ℓ-r)=true)
    (hw : ∀w∈ws,inB (sgW p) w.1 w.2=true) : PositiveIZb p S σ t r u := by
  simp only [zfam,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hc
  have L := h.b.l.st.lay
  exact ⟨h.b.step hP hy h1 hw,h.z.keep L hP h2,h.y.keep L hP hys,h.w.keep L hP h3,
    (L.keepW hP h4).trans h.ones⟩

end VG.Proof.MlDsa.AArch64.Sign
