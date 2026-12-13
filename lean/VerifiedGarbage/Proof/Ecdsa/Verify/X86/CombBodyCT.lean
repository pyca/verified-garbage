module

public import VerifiedGarbage.Impl.Ecdsa.P256.X86Comb
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombPointTail
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafCallerKeep
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafMulReady
public import VerifiedGarbage.Proof.Ecdsa.X86.CombTaint
public import VerifiedGarbage.Proof.Weierstrass.X86.CallOps
public import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P256
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombFinalCT
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombFrontCT
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombMain
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombMidCT
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombTailCT
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafLayout
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafWindowChecks
import VerifiedGarbage.Proof.Ecdsa.X86.CombFacts
import VerifiedGarbage.Proof.Ecdsa.X86.CombMain
import VerifiedGarbage.Proof.Ecdsa.X86.SCombWCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! ## Ecdsa.Verify.X86.NafMulTiming -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86
open VG VG.X86 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86
open VG.Impl.Ecdsa.X86 VG.Impl.Ecdsa.Verify.X86
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass
open VG.Proof.Ecdsa.X86 Spec.Weierstrass

theorem windowMulQ_relCT (hc : CfgOk p256Comb) (hC : Law p256Comb.C) (ha : AM3 p256Comb.C)
    {base : Addr} {P : Point p256Comb.C} {k : Nat} {x y : Fe p256Comb.C}
    (hk : k<2^256) (hP : onCurve p256Comb.C P=true) :
    RelCT isa (fun s t => NafMulInput p256Comb base P k x y s ∧ NafMulInput p256Comb base P k x y t ∧ NafPublic s t)
      (Cfg.windowMulQ p256Comb) (fun _ _ => True) := by
  have setup := (nafSetup_relCT (base:=base) hc).mono
    (P':=fun s t => NafMulInput p256Comb base P k x y s ∧ NafMulInput p256Comb base P k x y t ∧ NafPublic s t)
    (fun _ _ ⟨hs,ht,hp⟩ => ⟨hs.scr,ht.scr,hp,by
      have e := hs.scalar.trans ht.scalar.symm
      change wordsVal _ _ _ 4=wordsVal _ _ _ 4 at e
      simpa only [wordsVal_eq_val32] using e⟩) (fun _ _ h => h)
  have setup' := setup.wpDep (fun _ _ ⟨hs,ht,_⟩ => ⟨nafMulReady_ok hc hC hs,nafMulReady_ok hc hC ht⟩)
  have after : RelCT isa (fun s t => True ∧ ∃ a b,
      (NafMulInput p256Comb base P k x y a ∧ NafMulInput p256Comb base P k x y b ∧ NafPublic a b) ∧
      (Keeps powClob a s ∧ NafMulReady base P k x y s) ∧
      (Keeps powClob b t ∧ NafMulReady base P k x y t))
      (.seq (Naf.window nafK p256Comb.SP) (Naf.finish nafK p256Comb.SP)) (fun _ _ => True) := by
    intro s t ts tt u v ⟨_,_,_,⟨_,_,pub⟩,⟨ks,hs⟩,⟨kt,ht⟩⟩ es et
    have pair := nafMulReady_pair hs ht (pub.keep ks kt (by decide) (by decide))
    have win := nafWindow_relCT (base:=base) (E:=tmv p256Comb.C p256Comb.n base s) (counter:=257)
      (nafQLay rfl) rfl (nafQWk hc rfl) (by decide)
      (unitMod_pow_two hc.p_odd _) hC ha (by decide) hk hP nafWindow_checks
    have finish : RelCT isa (NafRunPair nafK p256Comb.C base size P (Naf5.byte k) k 0)
        (Naf.finish nafK p256Comb.SP) (fun _ _ => True) := by
      intro a b ta tb a' b' ⟨⟨_,hp⟩,_⟩ ea eb
      exact scratch_relCT nafWindow_checks.finish _ _ _ _ _ _ hp ea eb
    exact (win.seq finish) _ _ _ _ _ _ ⟨pair,hs.input,ht.input⟩ es et
  unfold Cfg.windowMulQ
  apply RelCT.assoc
  exact setup'.seq after

end VG.Proof.Ecdsa.Verify.X86

end

/-! ## Ecdsa.Verify.X86.NafCallerCT -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Impl.Ecdsa.Verify.X86
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Ecdsa.X86 VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass
open Spec.Weierstrass

theorem vNaf_rel (hc : CfgOk p256Comb) (hC : Law p256Comb.C) (ham3 : AM3 p256Comb.C)
    {s₀ t₀ : State} {extra₁ extra₂ : List Region}
    (hp : VPre p256Comb s₀ extra₁) (hq : VPre p256Comb t₀ extra₂)
    (he : s₀.gpr .esp=t₀.gpr .esp) (ha : ∀ j<4,arg s₀ j=arg t₀ j)
    (hv : VInputEq p256Comb s₀ t₀) :
    RelCT isa (fun s t => VPointInput s₀ (ptr s₀ 3) s ∧ VPointInput t₀ (ptr t₀ 3) t)
      vNafCode (fun _ _ => True) := by
  intro s t ts tt u v ⟨hs,ht⟩ es et
  have pub := vKeepNafPublic hp hq hs.1 ht.1 he ha
  have hb : ptr s₀ 3=ptr t₀ 3 := congrArg (BitVec.setWidth 64) (ha 3 (by decide))
  have ht' := ht
  rw [←hb] at ht'
  have si := vPointInput_naf hc hC hs
  have ti := vValues_naf hc hC ht'.1 (ht'.2.rebase hv)
  have hk : vScalar p256Comb s₀<2^256 := by
    rw [←si.scalar]
    exact wordsVal_lt s.mem (ptr s₀ 3) (p256Comb.sl V) 4
  exact windowMulQ_relCT hc hC ham3 hk (Ecdh.X86.peerPt_onCurve hc _ _ _)
    _ _ _ _ _ _ ⟨si,ti,pub⟩ es et

theorem vPointTail_rel (hc : CfgOk p256Comb) (hC : Law p256Comb.C) (ham3 : AM3 p256Comb.C)
    {s₀ t₀ : State} {extra₁ extra₂ : List Region}
    (hp : VPre p256Comb s₀ extra₁) (hq : VPre p256Comb t₀ extra₂)
    (he : s₀.gpr .esp=t₀.gpr .esp) (ha : ∀ j<4,arg s₀ j=arg t₀ j)
    (hv : VInputEq p256Comb s₀ t₀) :
    RelCT isa (fun s t => VPointInput s₀ (ptr s₀ 3) s ∧ VPointInput t₀ (ptr t₀ 3) t)
      vPointTailCode (fun _ _ => True) := by
  have save := vSave_rel.mono
    (P':=fun s t => VPointInput s₀ (ptr s₀ 3) s ∧ VPointInput t₀ (ptr t₀ 3) t)
    (fun _ _ ⟨hs,ht⟩ => scratchArgAgree_room (vKeepScratchAgree hp hq hs.1 ht.1 he ha) (Cfg.stk_ge _))
    (fun _ _ h => h)
  have save' := save.wp (fun _ _ ⟨hs,ht⟩ => ⟨vSave_input hc hs,vSave_input hc ht⟩)
  have mult := (vNaf_rel hc hC ham3 hp hq he ha hv).mono
    (P':=fun s t => True ∧ VPointInput s₀ (ptr s₀ 3) s ∧ VPointInput t₀ (ptr t₀ 3) t)
    (fun _ _ h => h.2) (fun _ _ h => h)
  have mult' := mult.wp (fun _ _ ⟨_,hs,ht⟩ => ⟨vNaf_keep hc hC ham3 hs,vNaf_keep hc hC ham3 ht⟩)
  exact save'.seq (mult'.seq (vSum_rel.mono
    (fun _ _ h => scratchArgAgree_room (vKeepScratchAgree hp hq h.2.1 h.2.2 he ha) (Cfg.stk_ge _))
    (fun _ _ _ => trivial)))

end VG.Proof.Ecdsa.Verify.X86

end

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86

theorem vPoints_rel (hc : CfgOk p256Comb) (hC : Law p256Comb.C)
    (hT : CombTbls p256Comb) (hd : CombOk p256Comb p256d) (ham3 : AM3 p256Comb.C)
    {s₀ t₀ : State} {extra₁ extra₂ : List Region}
    (hp : VPre p256Comb s₀ extra₁) (hq : VPre p256Comb t₀ extra₂)
    (ht₁ : VCombTables p256Comb p256d s₀) (ht₂ : VCombTables p256Comb p256d t₀)
    (he : s₀.gpr .esp = t₀.gpr .esp) (ha : ∀ j < 4, arg s₀ j = arg t₀ j)
    (hv : VInputEq p256Comb s₀ t₀)
    (hg : s₀.gpr .eax = t₀.gpr .eax) (hspG : SpOk p256Comb.gMul p256Comb.stk) :
    RelCT isa (fun s t => Mid p256Comb s₀ (ptr s₀ 3) s ∧ Mid p256Comb t₀ (ptr t₀ 3) t)
      (Impl.Ecdsa.Verify.X86.Cfg.pointsComb p256Comb) (fun _ _ => True) := by
  have hspG' : SpOk p256Comb.gMul p256Comb.stk := hspG
  have hsp20 : ∀ {u₀ u : State} {extra : List Region}, VPre p256Comb u₀ extra →
      Keep p256Comb u₀ (ptr u₀ 3) u → p256Comb.stk ≤ (u.gpr .esp).toNat := fun hp k => by
    rw [k.esp]; exact hp.sp_lo
  have hstw : ∀ {u₀ u : State} {extra : List Region}, VPre p256Comb u₀ extra →
      Keep p256Comb u₀ (ptr u₀ 3) u → ∀ r ∈ u.wr, Region.Disjoint (below (u.gpr .esp) p256Comb.stk) r :=
    fun hp k r hr => by rw [k.wr] at hr; rw [k.esp]; exact hp.stk_wr r hr
  have hG : GMulRel p256Comb p256d false := GMulRel.of_body (d := p256d) hc rfl
    (gMulSL_rel hc hC hT rfl rfl combCT)
  have bits := vBits_rel.mono
    (P' := fun s t => Mid p256Comb s₀ (ptr s₀ 3) s ∧ Mid p256Comb t₀ (ptr t₀ 3) t)
    (fun _ _ h => argAgree_room (vKeepArgAgree hp hq h.1.keep h.2.keep he ha) (Cfg.stk_ge _))
    (fun _ _ _ => trivial)
  have bits' := bits.wp (F₁ := VCombInput p256Comb s₀ (ptr s₀ 3))
    (F₂ := VCombInput p256Comb t₀ (ptr t₀ 3)) (by
      intro s t h
      change WP isa vBitsCode s (VCombInput p256Comb s₀ (ptr s₀ 3)) ∧
        WP isa vBitsCode t (VCombInput p256Comb t₀ (ptr t₀ 3))
      exact ⟨vBits_ok hc h.1, vBits_ok hc h.2⟩)
  have hCo : ∀ d, p256Comb.comb = some d → CombOk p256Comb d := by
    intro d h; have e : p256d = d := Option.some.inj h; rw [← e]; exact hd
  have multCT : RelCT isa (fun s t => True ∧
      VCombInput p256Comb s₀ (ptr s₀ 3) s ∧ VCombInput p256Comb t₀ (ptr t₀ 3) t)
      p256Comb.gMul (fun _ _ => True) := by
    intro s t tr₁ tr₂ s' t' h e₁ e₂
    obtain ⟨_, S, T⟩ := h
    obtain ⟨tb₁, ap₁⟩ := vTables_keep ht₁ S.toKeep
    obtain ⟨tb₂, ap₂⟩ := vTables_keep ht₂ T.toKeep
    have hb : ptr s₀ 3 = ptr t₀ 3 := congrArg (BitVec.setWidth 64) (ha 3 (by decide))
    have T' := T
    rw [← hb] at T'
    obtain ⟨k₁, hk₁, b₁⟩ := S.scalar
    obtain ⟨k₂, hk₂, b₂⟩ := T'.scalar
    exact hG S.scr T'.scr S.fixed T'.fixed
      hk₁ hk₂ b₁ b₂ tb₁ tb₂ ht₁.2.1 ap₁ ap₂ (hstw hp S.toKeep) (hstw hq T.toKeep)
      (hsp20 hp S.toKeep) (hsp20 hq T.toKeep) hg
      (vKeepCombWf hp S.toKeep) (vKeepCombWf hq T.toKeep)
      (by rw [S.wr, T.wr, hp.wr, hq.wr]; simp only [ptr, ha 3 (by decide)])
      (by rw [S.esp, T.esp, he])
      _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  have functional : ∀ {u₀ u : State} {extra : List Region}, VPre p256Comb u₀ extra → VCombTables p256Comb p256d u₀ →
      VCombInput p256Comb u₀ (ptr u₀ 3) u →
      WP isa p256Comb.gMul u (VPointInput u₀ (ptr u₀ 3)) := by
    intro u₀ u extra hp ht S
    obtain ⟨k, hk, b⟩ := S.scalar
    refine S.toKeep.withSp hspG' (WP.mono (gMul_ok' hc hC hT hCo S.scr S.fixed
      hk S.rx S.ry S.rz b ?_ (hstw hp S.toKeep) (hsp20 hp S.toKeep) hspG) fun t h f => ⟨S.toKeep.gMul hc h.1 h.2.1 f,S.values.transfer (by
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl <;>
          exact sv_unch h.2.1 hc.n10 S.scr.nowrap (by decide) (apart_gW (by decide) (by decide)))⟩)
    intro d h
    have e : p256d = d := Option.some.inj h
    subst d
    obtain ⟨tb, ap⟩ := vTables_keep ht S.toKeep
    exact ⟨tb, ht.2.1, ap⟩
  have mult := multCT.wp (F₁ := VPointInput s₀ (ptr s₀ 3))
    (F₂ := VPointInput t₀ (ptr t₀ 3))
    (fun _ _ h => ⟨functional hp ht₁ h.2.1, functional hq ht₂ h.2.2⟩)
  exact bits'.seq (mult.seq ((vPointTail_rel hc hC ham3 hp hq he ha hv).mono
    (fun _ _ h => h.2) (fun _ _ _ => trivial)))

/-- The taint checks of the stages of P-256's verification. -/
theorem p256VerifyCT : VerifyStagesCT p256Comb :=
  ⟨vFront_rel, vMid_rel.mono (fun _ _ h => scratchArgAgree_room h (Cfg.stk_ge24 _)) (fun _ _ _ => trivial),
    vFinal_rel.mono (fun _ _ h => scratchArgAgree_room h (Cfg.stk_ge _)) (fun _ _ _ => trivial)⟩

end VG.Proof.Ecdsa.Verify.X86
