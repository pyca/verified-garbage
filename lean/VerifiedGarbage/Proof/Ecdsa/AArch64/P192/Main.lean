module

import VerifiedGarbage.Proof.Ecdsa.AArch64.P192.GMul
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Impl.Ecdsa.P192.AArch64

/-! # p192 signing with the general ladder -/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P192

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.AArch64.P192
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

theorem stage₂ (hc : BaseCfgOk p192) (hC : Law p192.C)
    {s₀ : State} {base : Addr} {hs : Option Nat} {s : State} (hS : St₁ p192 hs s₀ base s)
    {rest : Prog isa} {Q : State → Prop} (h : ∀ s', St₂ p192 hs s₀ base s' → WP isa rest s' Q) :
    WP isa (.seq gMul (.seq p192.pPow rest)) s Q :=
  ladderStage₂ hc kit hC "vg_p192_mul" hS h

theorem sign_ok (hc : BaseCfgOk p192) (hC : Law p192.C)
    {s₀ : State} (hp : SetupPre p192 s₀) (ho : SignOutput p192 s₀) :
    WP isa signP192 s₀ fun s' =>
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost p192 s₀ s' := by
  exact stage₁ hc (.inr (.inr rfl)) hp fun _ S₁ =>
    stage₂ hc hC S₁ fun _ S₂ => stage₃ hc S₂ fun _ S₃ => stage₄ hc hC ho rfl S₃

end VG.Proof.Ecdsa.AArch64.P192
