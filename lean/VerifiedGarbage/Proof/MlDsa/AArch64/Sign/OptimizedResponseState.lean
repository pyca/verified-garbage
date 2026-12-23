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
  chal : Chal p.τ (cV p σ (p.ℓ*t)) ∧ p.τ≤61
  win : WinAt s.mem (pa s (sc oPS)) (cV p σ (p.ℓ*t))

/-- The windows of the challenge are kept by what does not write them. -/
theorem keepWin {S τ : Nat} {rbs wbs : List (Reg × Nat)} {s u : State} (L : Lay S rbs wbs s)
    {ws : List (Ptr × Nat)} {c : IPoly} (hP : PPostB S s u ws) (hk : keepB rbs wbs ws (sc oPS) 244=true)
    (hc : Chal τ c ∧ τ≤61) (h : WinAt s.mem (pa s (sc oPS)) c) : WinAt u.mem (pa u (sc oPS)) c := by
  have hb := L.keepBytes hP hk
  rw [hP.pa (L.keepBs hk)] at hb ⊢
  exact h.congr hc.1 hc.2 (VG.Proof.MlDsa.Sign.bytes_of_bytesAt hb)

theorem PositiveKW.step {p : Params} {S : Nat} {σ s u : State} {t : Nat}
    (h : PositiveKW p S σ t s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s u ws) (hy : u.syms=s.syms) (hc : kwChk p ws=true)
    (hw : ∀w∈ws,inB (sgW p) w.1 w.2=true) : PositiveKW p S σ t u := by
  simp only [kwChk,kbChk,Bool.and_eq_true] at hc
  have L := h.l.st.lay
  exact ⟨h.l.step hP hy hc.1.1.1 hw,(L.keepBytes hP hc.1.1.2).trans h.ct,
    L.keepPoly hP hc.1.2 h.c,h.sampled,h.chal,keepWin L hP hc.2 h.chal h.win⟩

/-- The product of the challenge and the secret polynomial of the table in slot `j`. -/
theorem challengeProduct_ok {p : Params} {S : Nat} {σ s : State} {t j : Nat} {l : List Byte}
    (h : PositiveKW p S σ t s) (hc : csChk p (sgR p) (sgW p) t1P (pS j)=true) (ht : TabAt s p.η j l) :
    WP isa (sumWindowsAt p t1P (pS j)) s fun u => PPostB S s u [(t1P,1024)] ∧ u.gpr .x24=s.gpr .x24 ∧
      RawPolyIs u.mem (pa s t1P) (nttInv (multiplyNTT (VG.Proof.MlDsa.Sign.chF (cV p σ (p.ℓ*t)))
        (ntt (toRq (bitUnpack l p.η p.η))))) ∧ ChallengeProduct u.mem (pa s t1P) :=
  sumWindowsAt_ok h.l.st.lay hc h.chal.1 ⟨h.win,ht⟩

/-- It leaks the challenge, which is public. -/
theorem challengeProduct_tr {p : Params} {S t j : Nat} (hc : csChk p (sgR p) (sgW p) t1P (pS j)=true)
    {Q : State → State → Prop}
    (hQ : ∀x y,Q x y → LRel S (sgR p) (sgW p) x y ∧ ∃σ τ,PositiveKW p S σ t x ∧ PositiveKW p S τ t y ∧
      cV p σ (p.ℓ*t)=cV p τ (p.ℓ*t) ∧ (∃l,TabAt x p.η j l) ∧ ∃l,TabAt y p.η j l) :
    RelCT isa Q (sumWindowsAt p t1P (pS j)) fun _ _=>True :=
  sumWindowsAt_tr hc ⟨by change Reg.x26∈bases; decide,by change Reg.x26∈bases; decide⟩ fun x y h => by
    obtain ⟨L,σ,τ,hx,hy,he,⟨l,hl⟩,l',hl'⟩ := hQ x y h
    have hw := hy.win
    rw [← he] at hw
    exact ⟨L,cV p σ (p.ℓ*t),hx.chal.1,⟨l,⟨hx.win,hl⟩⟩,⟨l',⟨hw,hl'⟩⟩⟩

structure PositiveIZb (p : Params) (S : Nat) (σ : State) (t r : Nat) (s : State) : Prop where
  b : PositiveKW p S σ t s
  z : SignedFam s (yBase p) r (Zv p σ (p.ℓ*t)) (-(q:Int)+1) ((q:Int)-1)
  y : Fam s (yBase p+r) (p.ℓ-r) fun j => Yv p σ (p.ℓ*t) (r+j)
  w : Fam s (wBase p) p.k (Wv p σ (p.ℓ*t))
  ones : s.mem.readW (pa s (sc oONES)) 64=0

def PositiveIZ (p : Params) (S : Nat) (σ : State) (t r : Nat) (s : State) : Prop :=
  PositiveIZb p S σ t r s ∧
    s.gpr .x24=bit (∀j<r,normRq [Zv p σ (p.ℓ*t) j]<p.γ₁-p.β)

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
