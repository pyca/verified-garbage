module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedHintFinish
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCalls
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedResponseState
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlKem.Arith


/-! ## MlDsa.AArch64.Sign.OptimizedLowState -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Proof.MlDsa.AArch64.Optimized

abbrev NatPl (s : State) (j : Nat) (f : Vector Nat n) : Prop := NatPolyIs s.mem (pa s (pS j)) f
def NatFam (s : State) (b m : Nat) (f : Nat → Vector Nat n) : Prop := ∀j<m,NatPl s (b+j) (f j)

theorem keepNatPoly {S : Nat} {rbs wbs : List (Reg × Nat)} {s u : State}
    (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} {p : Ptr} {f : Vector Nat n}
    (hP : PPostB S s u ws) (hc : keepB rbs wbs ws p 1024=true)
    (h : NatPolyIs s.mem (pa s p) f) : NatPolyIs u.mem (pa u p) f := by
  rw [← h]
  apply Vector.ext
  intro i hi
  simp only [natPolyAt,Vector.getElem_ofFn]
  rw [hP.pa (L.keepBs hc),VG.Proof.MlDsa.Arith.coeffAt_frame hP.frame (L.fdisj hc) hi]

theorem NatFam.keep {S : Nat} {rbs wbs : List (Reg × Nat)} {s u : State}
    (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} {b m : Nat} {f : Nat → Vector Nat n}
    (hP : PPostB S s u ws) (hc : famChk rbs wbs ws b m=true) (h : NatFam s b m f) : NatFam u b m f :=
  fun j hj=>keepNatPoly L hP (famChk_one hc hj) (h j hj)

theorem NatFam.snoc {s : State} {b m : Nat} {f : Nat → Vector Nat n}
    (h : NatFam s b m f) (ht : NatPl s (b+m) (f m)) : NatFam s b (m+1) f := by
  intro j hj
  rcases (show j<m∨j=m by omega_using [hj]) with hj|rfl
  · exact h j hj
  · exact ht

abbrev WHighv (p : Params) (σ : State) (κ i : Nat) : Vector Nat n :=
  (W'v p σ κ i).map fun c=>(highBits p.γ₂ c).toNat

structure PositiveIRb (p : Params) (S : Nat) (σ : State) (t i : Nat) (s : State) : Prop where
  b : PositiveKW p S σ t s
  z : SignedFam s (yBase p) p.ℓ (Zv p σ (p.ℓ*t)) (-(q:Int)+1) ((q:Int)-1)
  high : NatFam s (wBase p) i (WHighv p σ (p.ℓ*t))
  low : SignedFam s 5 i (R0v p σ (p.ℓ*t)) (-(p.γ₂:Int)) p.γ₂
  w : Fam s (wBase p+i) (p.k-i) fun j=>Wv p σ (p.ℓ*t) (i+j)
  ones : s.mem.readW (pa s (sc oONES)) 64=0

def PositiveIR (p : Params) (S : Nat) (σ : State) (t i : Nat) (s : State) : Prop :=
  PositiveIRb p S σ t i s ∧
    s.gpr .x24=bit (ZOk p σ (p.ℓ*t) ∧ ∀j<i,normRq [R0v p σ (p.ℓ*t) j]<p.γ₂-p.β) ∧ OddProd p σ t (p.ℓ+i) s

def positiveRfam (p : Params) (ws : List (Ptr × Nat)) (i : Nat) : Bool :=
  kwChk p ws && famChk (sgR p) (sgW p) ws (yBase p) p.ℓ &&
  famChk (sgR p) (sgW p) ws (wBase p) i && famChk (sgR p) (sgW p) ws 5 i &&
  keepB (sgR p) (sgW p) ws (sc oONES) 8

theorem PositiveIRb.step {p : Params} {S : Nat} {σ s u : State} {t i : Nat}
    (h : PositiveIRb p S σ t i s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s u ws) (hy : u.syms=s.syms) (hc : positiveRfam p ws i=true)
    (hw : famChk (sgR p) (sgW p) ws (wBase p+i) (p.k-i)=true)
    (hwr : ∀w∈ws,inB (sgW p) w.1 w.2=true) : PositiveIRb p S σ t i u := by
  simp only [positiveRfam,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hb,hz⟩,hh⟩,hl⟩,ho⟩ := hc
  have L := h.b.l.st.lay
  exact ⟨h.b.step hP hy hb hwr,h.z.keep L hP hz,h.high.keep L hP hh,h.low.keep L hP hl,
    h.w.keep L hP hw,(L.keepW hP ho).trans h.ones⟩

theorem positiveIR_of_IZ {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (h : PositiveIZ p S σ t p.ℓ s) : PositiveIR p S σ t 0 s := by
  refine ⟨⟨h.1.b,h.1.z,by intro j hj; omega,by intro j hj; omega,?_,h.1.ones⟩,?_,h.2.2⟩
  · simpa using h.1.w
  · rw [h.2.1]
    apply bit_congr
    simp [ZOk]

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `OptimizedHintFinish.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
open VG.Proof.MlKem.AArch64 (Only wp_lsr wp_nil)

theorem hintResultFlag_ok (s : State) :
    WP isa (.block [.lsr .x .x0 .x0 32,.logic .and .w .x24 .x24 .x0]) s fun t =>
      Only [.x0,.x24] s t ∧
      t.gpr .x24=((s.gpr .x24).setWidth 32 &&& ((s.gpr .x0)>>>32).setWidth 32).setWidth 64 := by
  refine wp_lsr (by decide) fun a ha hv => wp_and32 fun t ht htval => wp_nil ?_
  refine ⟨(ha.trans ht).mono (by simp),?_⟩
  rw [htval,ha.get .x24,hv]

/-- Exact combined counter and acceptance update; no branch depends on either. -/
theorem hintFinish_ok {S : Nat} (s : State)
    (hr : InRegions (s.rd++s.wr) (pa s (sc oONES)) 8)
    (hw : InRegions s.wr (pa s (sc oONES)) 8) :
    WP isa (.block Impl.MlDsa.AArch64.Sign.Optimized.hintFinish) s fun t =>
      PPostB S s t [(sc oONES,8)] ∧
      t.mem=s.mem.writeW (pa s (sc oONES))
        (((s.mem.readW (pa s (sc oONES)) 64).setWidth 32+(s.gpr .x0).setWidth 32).setWidth 64) ∧
      t.gpr .x24=((s.gpr .x24).setWidth 32 &&& ((s.gpr .x0)>>>32).setWidth 32).setWidth 64 := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.hintFinish
  rw [WP.block_append_iff]
  refine WP.mono (onesAdd_ok s hr hw) fun a ⟨hm,ha⟩ => ?_
  refine WP.mono (hintResultFlag_ok a) fun t ⟨ht,hv⟩ => ?_
  have hmem := ht.mem.trans hm
  have hf : Frame [⟨pa s (sc oONES),8⟩] s.mem t.mem := by
    rw [hmem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨postB_of_keep (ha.trans ht.keep) (by decide) hf,hmem,?_⟩
  rw [hv,ha.get .x24,ha.get .x0]

/-- The low word carries only the hint count. -/
theorem hintPacked_count (c : Nat) (b : Prop) [Decidable b] :
    (BitVec.ofNat 64 (c + if b then 4294967296 else 0)).setWidth 32 = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  by_cases hb : b <;> simp [hb, BitVec.toNat_ofNat]

/-- The high word carries exactly the norm acceptance bit. -/
theorem hintPacked_flag (c : Nat) (hc : c < 2^32) (b : Prop) [Decidable b] :
    ((BitVec.ofNat 64 (c + if b then 4294967296 else 0)) >>> 32).setWidth 32 =
      if b then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  by_cases hb : b <;>
    simp [hb, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> omega_using [hc]

/-- Fold one helper result into the total count and strict acceptance flag. -/
theorem hintFinish_semantic {S : Nat} (s : State) (total count : Nat)
    (a b : Prop) [Decidable a] [Decidable b]
    (hr : InRegions (s.rd++s.wr) (pa s (sc oONES)) 8)
    (hw : InRegions s.wr (pa s (sc oONES)) 8)
    (hcount : total + count < 2^32)
    (hones : s.mem.readW (pa s (sc oONES)) 64 = BitVec.ofNat 64 total)
    (hresult : s.gpr .x0 = BitVec.ofNat 64 (count + if b then 4294967296 else 0))
    (hflag : s.gpr .x24 = bit a) :
    WP isa (.block Impl.MlDsa.AArch64.Sign.Optimized.hintFinish) s fun t =>
      PPostB S s t [(sc oONES,8)] ∧
      t.mem = s.mem.writeW (pa s (sc oONES)) (BitVec.ofNat 64 (total+count)) ∧
      t.gpr .x24 = bit (a ∧ b) := by
  refine WP.mono (hintFinish_ok (S := S) s hr hw) fun t ⟨hp,hm,hf⟩ => ?_
  refine ⟨hp,?_,?_⟩
  · rw [hm,ones32 hones,hresult,hintPacked_count,← BitVec.ofNat_add,sw_ofNat hcount]
  · rw [hf]
    apply bit_and hflag
    rw [hresult]
    exact hintPacked_flag count (by omega_using [hcount]) b

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `OptimizedHintState.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc callAt)
open VG.Proof.MlDsa.AArch64.Optimized

/-- Completed hint rows replace signed low coefficients in place. -/
structure PositiveIHb (p : Params) (S : Nat) (σ : State) (t i : Nat) (s : State) : Prop where
  b : PositiveKB p S σ t s
  z : SignedFam s (yBase p) p.ℓ (Zv p σ (p.ℓ*t)) (-(q:Int)+1) ((q:Int)-1)
  high : NatFam s (wBase p) p.k (WHighv p σ (p.ℓ*t))
  low : SignedFam s (5+i) (p.k-i) (fun j=>R0v p σ (p.ℓ*t) (i+j)) (-(p.γ₂:Int)) p.γ₂
  h : HFam s 5 i (Hv p σ (p.ℓ*t))
  ones : s.mem.readW (pa s (sc oONES)) 64=BitVec.ofNat 64 (onesSum (Hv p σ (p.ℓ*t)) i)

def PositiveIH (p : Params) (S : Nat) (σ : State) (t i : Nat) (s : State) : Prop :=
  PositiveIHb p S σ t i s ∧
    s.gpr .x24=bit ((ZOk p σ (p.ℓ*t) ∧ R0Ok p σ (p.ℓ*t)) ∧
      ∀j<i,normRq [CT0v p σ (p.ℓ*t) j]<p.γ₂)

/-- What transforming the challenge for the hints needs of the layout. -/
def hintChallengeChk (p : Params) : Bool :=
  inB (sgB p) cP 1024 && inB (sgW p) cP 1024 && ilChk p [(cP,1024)] &&
  keepB (sgR p) (sgW p) [(cP,1024)] (sc oCT) (cLen p) && famChk (sgR p) (sgW p) [(cP,1024)] (yBase p) p.ℓ &&
  famChk (sgR p) (sgW p) [(cP,1024)] (wBase p) p.k && famChk (sgR p) (sgW p) [(cP,1024)] 5 p.k &&
  keepB (sgR p) (sgW p) [(cP,1024)] (sc oONES) 8

theorem hintChallengeChk_ok {p : Params} (hp : Ok3 p) : hintChallengeChk p=true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- Only the hints need the transform of the challenge. -/
theorem hintChallenge_ok {p : Params} {S : Nat} {σ s : State} {t : Nat} (hp : Ok3 p)
    (h : PositiveIR p S σ t p.k s) :
    WP isa (callAt "vg_mldsa_ntt_positive" VG.Impl.MlDsa.AArch64.Optimized.Ntt.staticNtt (positiveNttArgs cP)) s
      (PositiveIH p S σ t 0) := by
  have hc := hintChallengeChk_ok hp
  simp only [hintChallengeChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hr,hw⟩,hl⟩,hct⟩,hy⟩,hh⟩,hlow⟩,ho⟩ := hc
  obtain ⟨b,h24,_⟩ := h
  have L := b.b.l.st.lay
  have ht : ForwardRoots s (pa s cP) := ⟨b.b.l.k.d.roots.nttTableAt (L.inW hw),b.b.l.k.d.roots.forward.readable⟩
  refine WP.mono_syms (positiveNttAt_layout L hr hw ht b.b.c.1) fun u ⟨hP,h24u,hv⟩ hs => ?_
  have low : SignedFam u 5 p.k (R0v p σ (p.ℓ*t)) (-(p.γ₂:Int)) p.γ₂ := b.low.keep L hP hlow
  refine ⟨⟨⟨b.b.l.step hP hs hl (by simpa using hw),(L.keepBytes hP hct).trans b.b.ct,?_,b.b.sampled⟩,
    b.z.keep L hP hy,b.high.keep L hP hh,?_,by intro j hj; omega,?_⟩,?_⟩
  · change PosPolyIs u.mem (pa u cP) _
    rw [hP.pa (by decide)]
    rw [b.b.c.2] at hv
    exact hv
  · simpa using low
  · rw [L.keepW hP ho,b.ones]
    simp [onesSum]
  · rw [h24u,h24]
    apply bit_congr
    simp [R0Ok]

end VG.Proof.MlDsa.AArch64.Sign

end
