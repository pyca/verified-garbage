module

public import VerifiedGarbage.Impl.X25519.AArch64.Fn
public meta import VerifiedGarbage.Impl.X25519.AArch64.Fn
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.X25519.AArch64.Base.Verified
public meta import VerifiedGarbage.Proof.X25519.AArch64.Base.Verified
public import VerifiedGarbage.Impl.Scrub.AArch64
public meta import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.TCB.AArch64.Residue
public meta import VerifiedGarbage.TCB.AArch64.Residue
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.X25519.Local
import VerifiedGarbage.Proof.Framework.AArch64.Clears
meta import VerifiedGarbage.Proof.Framework.AArch64.Clears
public import VerifiedGarbage.Proof.Framework.AArch64.ResidueCT
public meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueCT
import VerifiedGarbage.Proof.X25519.AArch64.Lit
meta import VerifiedGarbage.Proof.X25519.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.X25519.AArch64.Base.Lit
meta import VerifiedGarbage.Proof.X25519.AArch64.Base.Lit

-- separate module: only the registration needs it, and it imports the proof of the base-point multiplication, which the residue analysis would otherwise be built with

/-!
# X25519 on AArch64: the base-point multiplication returns without secret residue

`x25519BaseCleared` is `x25519Base`, then what it leaves secret cleared: the
registers that held the field elements and the comb's lookups, and the flags,
from `x1`. The residue analysis for two runs that leak the same
(`noResidue_of_verified`) proves it leaves nothing secret, the
registers the calling convention preserves, which it restores, aside.
-/

@[expose] public section

namespace VG.Proof.X25519.AArch64.Base

open VG VG.AArch64

/-! ## The residue analysis through the call of the inversion -/

/-- `τ` after a call: the return address, `x16`, `x17` and the flags are public. -/
def callT (τ : RTaintL.T) : RTaintL.T :=
  ((((((τ.1.1.1.insert .x30).insert .x16).insert .x17), τ.1.1.2), true, τ.1.2.2), τ.2)

theorem agree_call {τ : RTaintL.T} {s₁ s₂ t₁ t₂ : State} (h : RTaintL.Agree τ s₁ s₂)
    (e₁ : call s₁ = some t₁) (e₂ : call s₂ = some t₂) : RTaintL.Agree (callT τ) t₁ t₂ := by
  obtain ⟨⟨⟨⟨hsp, hgr⟩, hvr⟩, -, hx0, hrd, hwr, hd, hu, hm⟩, hq⟩ := h
  simp only [call, Option.some.injEq] at e₁ e₂
  subst e₁ e₂
  refine ⟨⟨⟨⟨hsp, fun q hq' => ?_⟩, hvr⟩, fun _ => ?_, ?_, hrd, hwr, hd, by simp only [hu], hm⟩, hq⟩
  · simp only
    by_cases h30 : q = .x30
    · simp only [h30, ↓reduceIte, hu]
    by_cases h16 : q = .x16
    · simp only [h16, reduceCtorEq, ↓reduceIte, hu]
    by_cases h17 : q = .x17
    · simp only [h17, reduceCtorEq, ↓reduceIte, hu]
    simp only [h30, h16, h17, ↓reduceIte]
    rcases RegSet.mem_insert.mp hq' with rfl | hq'
    · exact absurd rfl h17
    rcases RegSet.mem_insert.mp hq' with rfl | hq'
    · exact absurd rfl h16
    rcases RegSet.mem_insert.mp hq' with rfl | hq'
    · exact absurd rfl h30
    exact hgr q hq'
  · simp only [RTaint.Flags, hu, and_self]
  · show (_ : BitVec 64) >>> τ.1.2.2 = (_ : BitVec 64) >>> τ.1.2.2
    simpa using hx0

/-- `rtaintCT` through calls and returns. -/
def rtaintCalls : VG.TaintCT isa :=
  { rtaintCT with
    call := fun τ => some (callT τ)
    call_sound := fun ha hs e₁ e₂ _ => by
      obtain rfl := Option.some.inj hs
      exact agree_call ha e₁ e₂
    ret := fun τ => some τ
    ret_sound := fun ha hs e₁ e₂ _ => by
      obtain rfl := Option.some.inj hs
      simp only [isa, ret] at e₁ e₂
      split at e₁ <;> [skip; cases e₁]
      split at e₂ <;> [skip; cases e₂]
      obtain rfl := Option.some.inj e₁
      obtain rfl := Option.some.inj e₂
      exact ha }

/-- `RTaintCT.noResidue_of_verified`, with `rtaintCalls`. -/
theorem noResidue_of_verified {c : Prog isa} {k : Contract isa} {r : Nat} (hv : Verified target c k)
    (h : ∃ hc, (rtaintCalls.check RTaintL.init c hc).any (RTaintCT.donePres r) = true) : NoResidue c k r := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂
  obtain ⟨hc, h⟩ := h
  cases hτ : rtaintCalls.check RTaintL.init c hc with
  | none => rw [hτ] at h; cases h
  | some τ' =>
    rw [hτ] at h
    obtain ⟨_, u₁, f₁, hp₁, -⟩ := hv.1 s₁ h₁
    obtain ⟨_, u₂, f₂, hp₂, -⟩ := hv.1 s₂ h₂
    obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
    obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
    exact RTaintCT.outside_of_donePres
      (TaintCT.agree_of_check (A := rtaintCalls) hv.2.1 hτ h₁ h₂ hp (RTaintL.agree_init ho hu) e₁ e₂) h ho hp₁ hp₂

/-! ## The function -/

abbrev x25519BaseCleared : Prog isa := Impl.X25519.AArch64.Fn.x25519Base.body

theorem x25519BaseCleared_verified [VG.Proof.Ed25519.AArch64.Divstep.Sound] :
    Verified AArch64.target x25519BaseCleared
      (Spec.X25519.x25519BaseContract (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts)) :=
  Clears.Verified.withClears_of x25519Base_verified
    (fun {s u u'} h hm hx => by
      have hm' : (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts).mem u' =
          (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts).mem u := hm
      have hx' : (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts).ret u' =
          (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts).ret u := hx
      revert h
      simp only [Spec.X25519.x25519BaseContract, Sig.contract]
      split
      · exact id
      · rw [hm', hx']; exact id)
    (by decide)

theorem x25519BaseCleared_written.body [VG.Proof.Ed25519.AArch64.Divstep.Sound] (s : State)
    (t : List Leak) (s' : State)
    (hs : (Spec.X25519.x25519BaseContract (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts)).pre s)
    (he : Exec isa x25519BaseCleared s t s') :
    Sig.writtenWithin (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts) Spec.X25519.x25519BaseSig
      [("scratch", 1024)] s s' := by
  obtain ⟨_, _, he', hm⟩ := Clears.exec_withClears (by decide) he
  exact Clears.writtenWithin_congr (fun _ => rfl) hm (x25519Base_written s _ _ hs he')

theorem x25519BaseCleared_noResidue [VG.Proof.Ed25519.AArch64.Divstep.Sound] :
    NoResidue x25519BaseCleared
      (Spec.X25519.x25519BaseContract (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts)) 0 :=
  noResidue_of_verified x25519BaseCleared_verified ⟨_, by taint_decide_ct⟩

/-- `x25519BaseCleared_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.X25519.AArch64.Base.x25519BaseCleared_scrubbed.body [Ed25519.AArch64.Divstep.Sound] :
    VerifiedScrubbed _root_.VG.AArch64.target Impl.X25519.AArch64.Fn.x25519Base.body
      (Spec.X25519.x25519BaseContract (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts)) 0 :=
  ⟨Proof.X25519.AArch64.Base.x25519BaseCleared_verified,
    Proof.X25519.AArch64.Base.x25519BaseCleared_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.X25519.AArch64.Base.x25519BaseCleared_scrubbed [Ed25519.AArch64.Divstep.Sound] :
    VerifiedScrubbed _root_.VG.AArch64.target Impl.X25519.AArch64.Fn.x25519Base
      (Spec.X25519.x25519BaseContract (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts) (16 * 2 + 16)) 0 :=
  AArch64.framed_recorded (d := 2) (.withConsts .abi _) (.withConsts .abi _) (x25519Base_local _)
    x25519BaseCleared_scrubbed.body (by lit_decide) (by decide)
    (AArch64.sat_constsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (AArch64.tablesOk_one Proof.Ed25519.AArch64.combWords_length (by decide)) trivial)

theorem x25519BaseCleared_written [VG.Proof.Ed25519.AArch64.Divstep.Sound] (s : State)
    (t : List Leak) (s' : State)
    (hs : (Spec.X25519.x25519BaseContract (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts) (16 * 2 + 16)).pre s)
    (he : Exec isa Impl.X25519.AArch64.Fn.x25519Base s t s') :
    Sig.writtenWithin (AArch64.abi.withConsts Impl.Ed25519.AArch64.combConsts) Spec.X25519.x25519BaseSig
      [("scratch", 1024)] s s' :=
  AArch64.framed_recorded_written (d := 2) (.withConsts .abi _) (.withConsts .abi _) (x25519Base_local _)
    x25519BaseCleared_scrubbed.body (by lit_decide) (by decide)
    (AArch64.sat_constsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (AArch64.tablesOk_one Proof.Ed25519.AArch64.combWords_length (by decide)) trivial)
    x25519BaseCleared_written.body s t s' hs he

end VG.Proof.X25519.AArch64.Base
