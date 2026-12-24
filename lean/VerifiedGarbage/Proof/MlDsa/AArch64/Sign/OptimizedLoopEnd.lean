module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentHash
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseK
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseL
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block


/-! ## MlDsa.AArch64.Sign.OptimizedChallenge -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc callAt)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.AArch64.Optimized

structure PositiveIB (p : Params) (S : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  c : PositiveICw p S σ t p.k s
  ct : bytesAt s.mem (pa s (sc oCT)) (cLen p)=CTv p σ (p.ℓ*t)
  r01 : (s.gpr .x0).setWidth 32=0 ∨ (s.gpr .x0).setWidth 32=1
  ok : (s.gpr .x0).setWidth 32=1 → Pl s 0 (toRq (cV p σ (p.ℓ*t))) ∧
    (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ*t))).isSome
  bad : (s.gpr .x0).setWidth 32=0 → sampleInBall p.τ minBounds.ball (CTv p σ (p.ℓ*t))=none

theorem challengeWrites_ok {p : Params} (hp : Ok3 p) :
    ∀w∈[(cP,1024),(sc oPS,2048)],inB (sgW p) w.1 w.2=true := by
  rcases hp with rfl | rfl | rfl <;> decide

theorem positiveBall_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) (hc : bChk p=true) {σ s : State} {t : Nat} (h : PositiveIC p S σ t s) :
    WP isa (ballAt P (cLen p) p.τ cP) s (PositiveIB p S σ t) := by
  simp only [bChk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1,c2⟩,c3⟩,hbp⟩ := hc
  refine WP.mono_syms (ballCall_ok hP h.c.masks.l.st.lay hbp c1)
    fun u ⟨hPu,_,hred,hout,hmax⟩ hy => ?_
  rw [h.ct] at hout hmax
  refine ⟨h.c.step hPu hy c2 (challengeWrites_ok hp),
    by rw [h.c.masks.l.st.lay.keepBytes hPu c3,h.ct],?_,fun h1 => ?_,fun h0 => ?_⟩
  · rcases hout with ⟨e,_⟩ | ⟨e,_⟩
    exacts [.inr e,.inl e]
  · refine ⟨?_,hmax h1⟩
    show PolyIs _ _ _
    rw [hPu.pa (by decide)]
    exact ⟨hred h1,ball_val hout h1 (hmax h1)⟩
  · rcases hout with ⟨e,_⟩ | ⟨_,hn⟩
    · rw [h0] at e; cases e
    · exact Option.map_eq_none_iff.mp hn

/-- The sampled challenge and its windows. -/
structure PositiveChallenge (p : Params) (S : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  c : PositiveICw p S σ t p.k s
  ct : bytesAt s.mem (pa s (sc oCT)) (cLen p)=CTv p σ (p.ℓ*t)
  challenge : Pl s 0 (toRq (cV p σ (p.ℓ*t)))
  sampled : (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ*t))).isSome
  win : PairWin p.η p.τ s.mem (pa s (sc oPS)) (pa s (sc oWB)) (cV p σ (p.ℓ*t))

def positiveChallengeChk (p : Params) : Bool :=
  let ws := [(sc oPS,244),(sc oWB,512)]
  winChk p (sgR p) (sgW p) cP && icwChk p ws p.k &&
  keepB (sgR p) (sgW p) ws (sc oCT) (cLen p) && keepB (sgR p) (sgW p) ws cP 1024

theorem positiveChallengeChk_ok {p : Params} (hp : Ok3 p) : positiveChallengeChk p=true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem positiveChallenge_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (h : PositiveIB p S σ t s) (h1 : (s.gpr .x0).setWidth 32=1) :
    WP isa (windowsAt p cP) s (PositiveChallenge p S σ t) := by
  have hc := positiveChallengeChk_ok hp
  simp only [positiveChallengeChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hw,hk⟩,hct⟩,hcP⟩ := hc
  obtain ⟨hf,hsampled⟩ := h.ok h1
  have L := h.c.masks.l.st.lay
  have hw' := hw
  simp only [winChk,Bool.and_eq_true] at hw'
  refine WP.mono_syms (windowsAt_ok L hw (chal_of hp hsampled) hf) fun u ⟨hP,_,hv⟩ hy => ?_
  refine ⟨h.c.step hP hy hk (by simpa using hw'.1.1.1.1.1.1.1),(L.keepBytes hP hct).trans h.ct,
    L.keepPoly hP hcP hf,hsampled,?_⟩
  rw [hP.pa (by decide),hP.pa (by decide)]
  exact hv

end VG.Proof.MlDsa.AArch64.Sign

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Sign

structure PositiveXS (p : Params) (D : Nat) (σ : State) (s : State) : Prop where
  k : PositiveIK p D σ s
  r01 : s.gpr .x24 = 0 ∨ s.gpr .x24 = 1
  pass : s.gpr .x24 = 1 → ∃ t < 814, RejT p σ t ∧
    (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ * t))).isSome ∧ PassV p σ (p.ℓ * t) ∧
    bytesAt s.mem (pa s (sc oCT)) (cLen p) = CTv p σ (p.ℓ * t) ∧ SignedFam s (yBase p) p.ℓ (Zv p σ (p.ℓ * t)) (-(q:Int)+1) ((q:Int)-1) ∧
    HFam s 5 p.k (Hv p σ (p.ℓ * t))
  fail : s.gpr .x24 = 0 → loopF p σ minBounds minBounds.sign 0 = none

/-- `SampleInBall` did not finish within `minBounds`: `x24 = 0`, `CNT = 1`. -/
structure PositiveEB (p : Params) (D : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  k : PositiveIK p D σ s
  none : sampleInBall p.τ minBounds.ball (CTv p σ (p.ℓ * t)) = none
  x24 : s.gpr .x24 = 0
  cnt : s.mem.readW (pa s (sc oCNT)) 64 = 1
  t_lt : t < 814
  rej : RejT p σ t

def PositiveLP (p : Params) (D : Nat) (σ : State) (t : Nat) (s : State) : Prop :=
  (s.gpr .x9 ≠ 0 ∧ PositiveIL p D σ (t + 1) s) ∨ (s.gpr .x9 = 0 ∧ PositiveXS p D σ s)

theorem positiveDecEnd {D : Nat} {p : Params} (h3 : Ok3 p) (hp : ParamsOk p) (hc : lChk p = true) {σ : State} {t : Nat} {s : State}
    (h : PositiveEP p D σ t s ∨ PositiveEF p D σ t s ∨ PositiveEB p D σ t s) : WP isa (.block cntDec) s (PositiveLP p D σ t) := by
  simp only [lChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, r1⟩, k1⟩, k2⟩, k3⟩, f1⟩, f2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  have hk : PositiveIK p D σ s := by rcases h with h | h | h <;> exact h.k
  have L := hk.d.im.st.lay
  refine WP.mono_syms (cntDec_ok s (L.inW w1) (L.inR r1)) fun s' ⟨⟨hm, hz⟩, k⟩ hy => ?_
  have hf : Frame [⟨pa s (sc oCNT), 8⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hP : PPostB D s s' [(sc oCNT, 8)] := postB_of_keep k (by decide) hf
  have K := hk.step hP hy k1 (by rcases h3 with rfl | rfl | rfl <;> decide)
  have e15 : s'.gpr .x24 = s.gpr .x24 := k.get .x24
  rcases h with h | h | h
  · -- passed
    rw [h.cnt, one_sub_one] at hz
    refine .inr ⟨hz, K, .inr (e15.trans h.x24), fun _ => ⟨t, h.t_lt, h.rej, h.some, h.pass,
      by rw [L.keepBytes hP k3, h.ct], SignedFam.keep L hP f1 h.z, HFam.keep L hP f2 h.h⟩,
      fun h0 => absurd (h0.symm.trans (e15.trans h.x24)) (by decide)⟩
  · -- rejected
    have hr : RejT p σ (t + 1) := Rej.succ _ _ _ _ _ _ _ h.rej (by rw [Nat.zero_add]; exact iter_rej hp h.some h.fail)
    rw [h.cnt, ofNat_sub_one h.t_lt] at hz
    by_cases ht : t = 813
    · subst ht
      refine .inr ⟨hz, K, .inl (e15.trans h.x24),
        fun h1 => absurd (h1.symm.trans (e15.trans h.x24)) (by decide), fun _ => loop_none_exh hr⟩
    · refine .inl ⟨by
        have hne : (BitVec.ofNat 64 (814 - (t + 1))).toNat ≠ 0 := by
          have := h.t_lt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [])]; omega_using [ht, this]
        rw [hz]; intro h0; rw [h0] at hne; exact hne rfl, K, by rw [L.keepW hP k2, h.kap], ?_, by have := h.t_lt; omega_using [ht, this], hr⟩
      rw [hP.pa (by decide), hm, Mem.readW_writeW_self64, h.cnt, ofNat_sub_one h.t_lt]
  · -- `SampleInBall` failed
    rw [h.cnt, one_sub_one] at hz
    exact .inr ⟨hz, K, .inl (e15.trans h.x24),
      fun h1 => absurd (h1.symm.trans (e15.trans h.x24)) (by decide), fun _ => loop_none_ball h.rej h.none⟩

theorem positiveBallFailure_ok {S : Nat} {p : Params} (hp : Ok3 p) (hc : lChk p=true)
    {σ s : State} {t : Nat} (h : PositiveIB p S σ t s) (h0 : (s.gpr .x0).setWidth 32=0) :
    WP isa (.block (([.movz .x .x24 0 0] : List Instr)++setQ (sc oCNT) 1)) s (PositiveEB p S σ t) := by
  simp only [lChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1,_⟩,k1⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,k0⟩,_⟩,_⟩,_⟩ := hc
  have hz : WP isa (.block [.movz .x .x24 0 0]) s fun u =>
      VG.Proof.MlKem.AArch64.Only [.x24] s u ∧ u.gpr .x24=0 := by
    refine VG.Proof.MlKem.AArch64.wp_movz fun u hu hv => VG.Proof.MlKem.AArch64.wp_nil ⟨hu,hv⟩
  rw [WP.block_append_iff]
  refine WP.mono_syms hz fun u ⟨hu,hflag⟩ hy => ?_
  have hpu : PPostB S s u [] := postB24 hu []
  have ku := h.c.masks.l.k.step hpu hy k0 (by simp)
  refine WP.mono_syms (setQ_ok ku.d.im.st.lay (by decide) (by decide) w1 (by decide))
    fun v ⟨hpv,hv,hm⟩ hyv => ?_
  exact ⟨ku.step hpv hyv k1 (by rcases hp with rfl | rfl | rfl <;> decide),h.bad h0,
    by rw [hv.get .x24,hflag],
    by rw [hpv.pa (by decide),hm,Mem.readW_writeW_self64]; rfl,h.c.masks.l.t_lt,h.c.masks.l.rej⟩

end VG.Proof.MlDsa.AArch64.Sign
