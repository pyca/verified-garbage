module

public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseOCT
import VerifiedGarbage.Proof.MlKem.Arm.CallsCT
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseKCT
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseCCT
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.BlockTr
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseOCT
meta import VerifiedGarbage.Proof.MlKem.Arm.CallsCT
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseKCT
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseCCT
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.BlockTr
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseDCT
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseDCT
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-DSA signing on ARMv7: constant time

Two runs whose entry states agree on `signK`'s public data (`signLeak` among
them) leak the same: the prologue, the load of the key's flag and the return
only the pointers, and the rest, which runs if the flag is 1, what `signLeak`
says after `ρ`, on which they agree then (`pub_leq`, `rest_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

theorem relStart {Pre : State → Prop} {Pub : State → State → Prop} {c : Prog isa} {Q : State → State → Prop}
    (h : RelCT isa (Rel2 Pre Pub fun σ s => s = σ) c Q) : ConstantTime isa Pre Pub c :=
  RelCT.constantTime (RelCT.mono h (fun s₁ s₂ ⟨p₁, p₂, hp⟩ => ⟨s₁, s₂, p₁, p₂, hp, rfl, rfl⟩) fun _ _ h => h)

theorem ldrSp_one {s u : State} {a : List Leak} (h : execBlock isa [.ldrSp .r12 0] s = some (u, a)) :
    a = [Leak.addr (State.addr (s.sp + BitVec.ofNat 32 0))] ∧ u.gpr .r12 = stackArg s 0 := by
  simp only [execBlock] at h
  split at h
  · cases h
  · rename_i s' hs
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [isa, exec, State.load32, show (0 : Nat) < 4096 from by decide, ite_true] at hs
    split at hs
    · simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      simp [State.setReg, stackArg, stackArgAddr]
    · cases hs

/-- A load from the stack leaks only its address. -/
theorem ldrSp_leak {r : Reg} {off : Nat} {s u : State} {a : List Leak}
    (h : execBlock isa [.ldrSp r off] s = some (u, a)) :
    a = [Leak.addr (State.addr (s.sp + BitVec.ofNat 32 off))] := by
  simp only [execBlock] at h
  split at h
  · cases h
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil] at h
    exact h.2.symm

/-- The prologue leaks only the stack pointer and the pointer to `scratch` it loads. -/
theorem pro_tr {P : State → State → Prop} (hP : ∀ x y, P x y → x.sp = y.sp ∧ stackArg x 0 = stackArg y 0) :
    RelCT isa P (.block pro) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨hsp, harg⟩ := hP _ _ hp
  rw [Exec.block_iff, pro_eq, List.append_assoc, execBlock_append] at e₁ e₂
  obtain ⟨⟨u₁, a₁⟩, h₁, g₁⟩ := Option.bind_eq_some_iff.mp e₁
  obtain ⟨⟨u₂, a₂⟩, h₂, g₂⟩ := Option.bind_eq_some_iff.mp e₂
  obtain ⟨⟨v₁, b₁⟩, f₁, k₁⟩ := Option.map_eq_some_iff.mp g₁
  obtain ⟨⟨v₂, b₂⟩, f₂, k₂⟩ := Option.map_eq_some_iff.mp g₂
  simp only [Prod.mk.injEq] at k₁ k₂
  obtain ⟨ea₁, r₁⟩ := ldrSp_one h₁
  obtain ⟨ea₂, r₂⟩ := ldrSp_one h₂
  refine ⟨?_, trivial⟩
  rw [← k₁.2, ← k₂.2, ea₁, ea₂, hsp, execBlock_tr (rs := [.r12]) (by decide) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [r₁, r₂, harg]) f₁ f₂]

/-- The load of the key's flag leaks only the pointer to the key. -/
theorem setFlag_tr {p : Params} (h3 : Ok3 p) {P : State → State → Prop} (hP : ∀ x y, P x y → x.gpr .r4 = y.gpr .r4) :
    RelCT isa P (.block (setFlag p)) fun _ _ => True := by
  rcases h3 with rfl | rfl | rfl <;>
    exact VG.Proof.MlKem.Arm.taint_prog [.r4] (fun x y h r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hP x y h) (by native_taint_decide)

/-- Two runs with the key's flag in `r11`, the same in both. -/
abbrev RAEnd (p : Params) (D : Nat) : State → State → Prop := RR p D (AEnd p D) fun x y => x.gpr .r11 = y.gpr .r11

section
variable {p : Params} {D : Nat}

/-- Two runs whose keys have their rows agree on what their loops leak. -/
theorem pub_leq {σ₁ σ₂ : State} (hpub : (signK p D).pub σ₁ σ₂)
    (hA₁ : expandA p maxBounds (rhoOf p σ₁) = some (amat p (Am p σ₁)))
    (hA₂ : expandA p maxBounds (rhoOf p σ₂) = some (amat p (Am p σ₂))) : LeakEq p 0 σ₁ σ₂ := by
  have e := hpub.2.2.2.2.2.2.1
  rw [signLeak_eq hA₁, signLeak_eq hA₂] at e
  have hρ : (skOf p σ₁).take 32 = (skOf p σ₂).take 32 := pub_rho hpub
  rw [hρ] at e
  exact List.append_cancel_left e

theorem rr_rs {I E : State → State → Prop} {x y : State} (h : RR p D I E x y) : RS p D (fun _ _ => True) I x y := by
  obtain ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, _⟩ := h
  exact ⟨σ₁, σ₂, p₁, p₂, hpub, trivial, i₁, i₂⟩

theorem sign_ct {P : Prims} (hP : PrimsOk P D) (h3 : Ok3 p) :
    ConstantTime isa (signK p D).pre (signK p D).pub (Impl.MlDsa.Arm.Sign.core P p) := by
  have hc := allChk_ok h3
  simp only [allChk, Bool.and_eq_true] at hc
  have hf := hc.2
  have hf' := hf
  simp only [fChk, Bool.and_eq_true, decide_eq_true_eq] at hf'
  obtain ⟨⟨⟨⟨⟨⟨st0, -⟩, -⟩, -⟩, -⟩, -⟩, hsz⟩ := hf'
  refine relStart (Q := fun _ _ => True) ?_
  unfold Impl.MlDsa.Arm.Sign.core
  refine RelCT.seq (R := RAEnd p D) (RelCT.block_append (RelCT.seq (R := RR p D (St p D) fun _ _ => True)
    (RelCT.mono (relInvE (J := St p D) (E := fun _ _ => True)
      (fun σ s hp hs => by
        subst hs
        exact WP.mono (pro_ok hp) fun s₁ ⟨h₁, hf₁⟩ => entry_st h3 hp h₁ hf₁)
      (pro_tr fun x y ⟨⟨σ₁, σ₂, _, _, hpub, h₁, h₂⟩, _⟩ => by
        subst h₁ h₂
        exact ⟨hpub.2.2.2.2.2.1, hpub.2.2.2.2.1⟩)) (fun x y h => ⟨h, trivial⟩) fun _ _ h => h)
    (RelCT.mono (relInvE (J := AEnd p D) (fun σ s hp hs => flag_ok hp hs st0)
      (setFlag_tr h3 fun x y h => (h.lrel fun _ _ h => h).regs (.r4, keyLen p) (by simp [sgR, sgW])))
      (fun _ _ h => h) fun x y ⟨⟨σ₁, σ₂, p₁, p₂, hpub, h₁, h₂⟩, _⟩ =>
        ⟨⟨σ₁, σ₂, p₁, p₂, hpub, h₁, h₂⟩, by
          show x.gpr .r11 = y.gpr .r11
          rw [h₁.r11, h₂.r11]; exact congrArg (BitVec.setWidth 32) hpub.2.2.2.2.2.2.2⟩))) ?_
  refine RelCT.seq (Q := fun _ _ => True) (R := fun (x y : State) => ∀ r ∈ [Reg.r7], x.gpr r = y.gpr r) ?_
    (VG.Proof.MlKem.Arm.taint_prog [.r7] (fun x y h => h) (by native_taint_decide))
  unfold ifOk
  refine ifOkElse_tr (D := D) (P := RAEnd p D) (fun x y h => by rw [h.2]) (RelCT.mono (rest_tr hP h3)
    (fun x y ⟨x₀, y₀, ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, h15⟩, ⟨hPx, _, _⟩, ⟨hPy, _, _⟩, hne⟩ => ?_)
    fun x y h => lrel_r7 (h.lrel fun _ _ h => h.st))
    (RelCT.mono nil_tr (fun _ _ h => h) fun x y h =>
      ifOk_r7 (I := AEnd p D) (fun _ _ h => h.st) (E := fun _ _ => True)
        (C := fun x₀ => x₀.gpr .r11 = 0)
        (by obtain ⟨x₀, y₀, R, hx, hy, h0⟩ := h; exact ⟨x₀, y₀, rr_rs R, hx, hy, h0⟩))
  have e₁ := r11_one i₁.r01 hne
  have e₂ : y₀.gpr .r11 = 1 := h15 ▸ e₁
  have m₁ := i₁.im e₁
  have m₂ := i₂.im e₂
  exact ⟨σ₁, σ₂, p₁, p₂, hpub, pub_leq hpub (expandA_max m₁.ok) (expandA_max m₂.ok), m₁.step hPx st0, m₂.step hPy st0⟩

end

end VG.Proof.MlDsa.Arm.Sign
