module

public import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
public import VerifiedGarbage.Proof.Framework.Arm.ViaSlot
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Syms

/-! # The ARMv7 key stages: a call by the address in a stack slot

A body that its wrapper (`Impl/ICall/ArmWrap.lean`) calls with a function's
address in `r10`, which the body's own frame saves in a slot of its push,
calls that function by the slot (`callSlot`): `VP.callSlot` makes a call of
it, as a `VP`, one by the slot, at stages where the slot holds the
function's address and both runs have the same `sp` and address.
`VP.withK` carries a fact of the run's start and the address alongside any
piece, so that the stages need not say it.
-/

@[expose] public section

namespace VG.Proof.Rsa.Arm.Recover
open VG VG.Arm VG.Impl.Arm VG.Proof.Arm

/-- `ldr r12, [sp, #off]` from a state whose slot holds `n`'s address. -/
theorem execBlock_ldrSlotL {n : String} {off : Nat} (ho : off < 4096) {s : State}
    (hl : s.load32 (slotAddr off s) = some (s.syms n)) :
    execBlock isa [.ldrSp .r12 off] s = some (s.setReg .r12 (s.syms n), [Leak.addr (slotAddr off s)]) := by
  have hl' : s.load32 (State.addr (s.sp + BitVec.ofNat 32 off)) = some (s.syms n) := hl
  simp only [execBlock, isa, reduceExec, ho, ite_true, hl', Option.map_some, addrs, slotAddr,
    List.map_cons, List.map_nil, List.append_nil]

theorem Exec.callBySlotL {n : String} {off : Nat} (ho : off < 4096) {b : Prog isa} {s s₁ s₂ s' : State}
    {t : List Leak} (hl : s.load32 (slotAddr off s) = some (s.syms n)) (hc : isa.call s = some s₁)
    (e : Exec isa b s₁ t s₂) (hr : isa.ret s₁ s₂ = some s') :
    Exec isa (callSlot n off b) s ([Leak.addr (slotAddr off s)] ++ .addr ((s.syms n).setWidth 64) :: t) s' := by
  have e' := Exec.callByReg (regAt_ldrSlot (n := n) (s := s)) (by rw [call_setReg_r12]; exact hc) e hr
  rw [RegUpd.syms_setReg] at e'
  exact Exec.seq (Exec.block (execBlock_ldrSlotL ho hl)) e'

theorem Exec.callSlotL_inv {n : String} {off : Nat} (ho : off < 4096) {b : Prog isa} {s s' : State}
    {t : List Leak} (hl : s.load32 (slotAddr off s) = some (s.syms n)) (e : Exec isa (callSlot n off b) s t s') :
    ∃ s₁ s₂ tb, isa.call s = some s₁ ∧ Exec isa b s₁ tb s₂ ∧ isa.ret s₁ s₂ = some s' ∧
      t = [Leak.addr (slotAddr off s)] ++ .addr ((s.syms n).setWidth 64) :: tb := by
  unfold callSlot at e
  cases e with
  | seq e₁ e₂ =>
    cases e₁ with
    | block h =>
      rw [execBlock_ldrSlotL ho hl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨s₁, s₂, tb, hc, fb, hr, rfl⟩ := Exec.callReg_inv e₂
      rw [call_setReg_r12] at hc
      exact ⟨s₁, s₂, tb, hc, fb, hr, by rw [RegUpd.syms_setReg]⟩

namespace VP

variable {F G : State → State → Prop}

/-- A piece, at stages that also hold a fact `K σ` of the run's start, and
where `n`'s address is `a`. -/
theorem withK {c : Prog isa} (K : State → Prop) (n : String) (a : BitVec 32) (h : VP F c G) :
    VP (fun σ s => F σ s ∧ K σ ∧ s.syms n = a) c (fun σ s => G σ s ∧ K σ ∧ s.syms n = a) :=
  VP.of_ct (fun _ _ => h.ct.mono (fun _ _ hs => ⟨_, _, hs.1.1, hs.2.1⟩) fun _ _ _ => trivial)
    fun σ s ⟨hs, hk, ha⟩ => by
      obtain ⟨t, s', e, hq⟩ := h.wp σ s hs
      exact ⟨t, s', e, hq, hk, by rw [Exec.syms e]; exact ha⟩

/-- A call of `n` made a call by the slot at `sp + off`, at stages where it
holds `n`'s address, and two runs have the same `sp` and address. -/
theorem callSlot {n : String} {off : Nat} {b : Prog isa} (ho : off < 4096) (h : VP F (.call n b) G)
    (hl : ∀ σ s, F σ s → s.load32 (slotAddr off s) = some (s.syms n))
    (hy : ∀ σ₁ σ₂ s₁ s₂, F σ₁ s₁ → F σ₂ s₂ → s₁.sp = s₂.sp ∧ s₁.syms n = s₂.syms n) :
    VP F (callSlot n off b) G := by
  refine ⟨fun σ s hs => ?_, ?_⟩
  · obtain ⟨t, s', e, hq⟩ := h.wp σ s hs
    cases e with
    | call hc e hr => exact ⟨_, _, Exec.callBySlotL ho (hl σ s hs) hc e hr, hq⟩
  · intro s₁ s₂ t₁ t₂ s₁' s₂' hs e₁ e₂
    obtain ⟨σ₁, σ₂, h₁, h₂⟩ := hs
    obtain ⟨_, _, _, c₁, f₁, r₁, rfl⟩ := Exec.callSlotL_inv ho (hl _ _ h₁) e₁
    obtain ⟨_, _, _, c₂, f₂, r₂, rfl⟩ := Exec.callSlotL_inv ho (hl _ _ h₂) e₂
    obtain ⟨ht, hq⟩ := h.ct _ _ _ _ _ _ ⟨σ₁, σ₂, h₁, h₂⟩ (Exec.call c₁ f₁ r₁) (Exec.call c₂ f₂ r₂)
    obtain ⟨hsp, hn⟩ := hy _ _ _ _ h₁ h₂
    refine ⟨?_, hq⟩
    have ht' : _ = _ := ht
    simp only [List.map_nil, List.nil_append, List.append_nil] at ht'
    simp only [slotAddr, hsp, hn, ht']

end VP

end VG.Proof.Rsa.Arm.Recover
