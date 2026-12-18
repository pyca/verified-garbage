module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGen
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGen
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
public meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT
public meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

/-!
# SLH-DSA (SHAKE) on PPC64LE: key generation is constant time

Its two blocks by the taint analysis, with the pointers public, and the call
of `xmssTree` by its contract (`RelCT.call`), whose public data are pointers
too (`keyGen_ct`); then `keyGen_verified`, against `keyGenContract`. As
AArch64's (`Proof/SlhDsa/AArch64/KeyGenCT.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.KeyGen

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (taintR relSeq)

/-- The six SHAKE parameter sets. -/
abbrev Shake6 (p : Params) : Prop :=
  p = shake_128s ∨ p = shake_128f ∨ p = shake_192s ∨ p = shake_192f ∨ p = shake_256s ∨ p = shake_256f

theorem Shake6.sz {p : Params} (h : Shake6 p) : Sz p := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, .inl rfl⟩

theorem Shake6.shake {p : Params} (h : Shake6 p) : p.family = .shake := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Shake6.hps {p : Params} (h : Shake6 p) : Hps p.hp := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Shake6.d {p : Params} (h : Shake6 p) : p.d - 1 < 2 ^ 15 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The parameter sets on PPC64LE: the six SHAKE ones and SLH-DSA-SHA2-128s. -/
abbrev Set7 (p : Params) : Prop := Shake6 p ∨ p = sha2_128s

theorem Set7.sz {p : Params} (h : Set7 p) : Sz p := by
  rcases h with h | rfl
  · exact h.sz
  · exact ⟨by decide, by decide, by decide, .inr rfl⟩

theorem Set7.hps {p : Params} (h : Set7 p) : Hps p.hp := by
  rcases h with h | rfl
  · exact h.hps
  · decide

theorem Set7.d {p : Params} (h : Set7 p) : p.d - 1 < 2 ^ 15 := by
  rcases h with h | rfl
  · exact h.d
  · decide

section
variable {P : State → State → Prop}

theorem ct_pro {p : Params} (hp : Set7 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r3, .r4, .r5, .r6], x.gpr r = y.gpr r) :
    RelCT isa P (.block (proCode p)) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_tail {p : Params} (hp : Set7 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r19, .r20, .r21], x.gpr r = y.gpr r) :
    RelCT isa P (.block (tailCode p)) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

end

/-- After the call, in one run. -/
structure After (σ : State) (S : Addr) (w : State) : Prop where
  r19 : w.gpr .r19 = S
  r20 : w.gpr .r20 = σ.gpr .r4
  r21 : w.gpr .r21 = σ.gpr .r5
  sp : w.sp = σ.sp

theorem call_after {p : Params} (hz : Sz p) (hh : Hps p.hp) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    {σ : State} {S X : Addr} (hK : KG p σ) (hS : σ.gpr .r6 = S) {u : State} (hu : KPro p σ S X u) :
    WP isa (.call f.xmssName (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f)) u (After σ S) := by
  obtain ⟨hpre, hc, hw⟩ := call_pre hz hh hK hS hu
  exact WP.call hx.1 hpre hc hw (fun s' _ _ hsp _ hpres _ _ =>
    ⟨by rw [hpres _ (by decide), hu.r19], by rw [hpres _ (by decide), hu.r20],
      by rw [hpres _ (by decide), hu.r21], by rw [hsp, hu.sp]⟩) hxn

/-- `keyGen` is constant time: its timing depends only on the pointers. -/
theorem keyGen_ct {p : Params} (hp : Set7 p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true) :
    ConstantTime isa (kgK p).pre (kgK p).pub (Impl.SlhDsa.PPC64LE.Shake.keyGen p f) := by
  have hz := hp.sz
  have hh := hp.hps
  have hd := hp.d
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨p3, p4, p5, p6, psp⟩ := hpub
  have hK₁ : KG p s₁ := h₁
  have hK₂ : KG p s₂ := h₂
  obtain ⟨S, hS₁⟩ : ∃ S, s₁.gpr .r6 = S := ⟨_, rfl⟩
  have hS₂ : s₂.gpr .r6 = S := by rw [← p6, hS₁]
  have ent : ∀ {σ : State}, KG p σ → σ.gpr .r6 = S →
      WP isa (.block (proCode p)) σ (KPro p σ S (σ.gpr .r3)) := fun {σ} hK hS =>
    pro_ok hz hd hS rfl (by rw [hK.wr, hS]; simp) (by rw [hK.rd]; simp) hK.f_seed (by rw [← hS]; exact hK.f_scr)
      (by rw [← hS]; exact hK.d_seed_scr)
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.PPC64LE.Shake.keyGen p f) fun _ _ => True := by
    rw [keyGen_eq]
    refine relSeq (ct_pro hp fun x y ⟨hx, hy⟩ => ⟨by rw [hx, hy, psp], fun r hr => ?_⟩)
      (fun x hx => by rw [hx]; exact ent hK₁ hS₁) (fun y hy => by rw [hy]; exact ent hK₂ hS₂) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hx, hy, p3]
      · rw [hx, hy, p4]
      · rw [hx, hy, p5]
      · rw [hx, hy, p6]
    refine relSeq (RelCT.call hx.1 hx.2.1 [] (callW p S) fun x y ⟨hx', hy'⟩ => ?_)
      (fun x hx' => call_after hz hh hx hxn hK₁ hS₁ hx') (fun y hy' => call_after hz hh hx hxn hK₂ hS₂ hy')
      (ct_tail hp fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.sp, hy'.sp, psp], fun r hr => ?_⟩)
    · obtain ⟨q₁, c₁, w₁⟩ := call_pre hz hh hK₁ hS₁ hx'
      obtain ⟨q₂, c₂, w₂⟩ := call_pre hz hh hK₂ hS₂ hy'
      refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
      simp only [xmssContract, State.withRegions_gpr]
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        State.callEntry_gpr _ (by decide), hx'.r3, hy'.r3, hx'.r5, hy'.r5]
      exact ⟨rfl, rfl, by simp only [State.withRegions, State.callEntry]; rw [hx'.sp, hy'.sp, psp]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hx'.r19, hy'.r19]
      · rw [hx'.r20, hy'.r20, p4]
      · rw [hx'.r21, hy'.r21, p5]
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## The contract -/

/-- A state of `keyGenContract`'s precondition. -/
def kgSat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x3000 | .r6 => 0x10000 | _ => 0
  lr := 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, 3 * p.n⟩]
  wr := [⟨0x2000, p.skLen⟩, ⟨0x3000, p.pkLen⟩, ⟨0x10000, scratchWords * 8⟩]

theorem kg_implies {p : Params} (hz : Sz p) :
    (kgK p).Implies (Spec.SlhDsa.keyGenContract p PPC64LE.abi 0) := by
  have hn := hz.n32
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨kgSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, PPC64LE.abi, VG.PPC64LE.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, h⟩
  · sig_post [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, PPC64LE.abi, VG.PPC64LE.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, PPC64LE.abi, VG.PPC64LE.argRegs] at h
    obtain ⟨hsp, -, h3, h4, h5, h6⟩ := h
    exact ⟨h3, h4, h5, h6, hsp⟩
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; omega
    have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; omega
    sig_pre [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, PPC64LE.abi, VG.PPC64LE.argRegs, kgSat]
    sig_and_intros
    all_goals first
      | rfl
      | omega
      | (simp only [BitVec.reduceToNat]; omega)
      | (simp only [scratchWords, BitVec.reduceToNat]; omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [scratchWords, BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)

/-! ## `Verified` -/

/-- `vg_slhdsa_*_keygen` for a parameter set `p` of the seven, over any
`xmssTree` verified against its contract (and without frames), meets
`keyGenContract` in constant time. -/
theorem keyGen_verified {p : Params} (hp : Set7 p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.keyGen p f) (Spec.SlhDsa.keyGenContract p PPC64LE.abi 0) :=
  Verified.of_correct (fun _ h => keyGen_wp hp.sz hp.hps hp.d hx hxn h) (keyGen_ct hp hx hxn) (kg_implies hp.sz)

end VG.Proof.SlhDsa.PPC64LE.KeyGen
