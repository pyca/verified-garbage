module

public import VerifiedGarbage.Impl.Dsa.X86.GenerateKey
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CallPre
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.State
public import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Mont.X86.Instr


/-!
# The callee's arguments (x86)

`deriveArgs` copies the caller's arguments the callee takes, and the scalar's
address, to the frame's first nine words (`CallSlots`).
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

/-- One argument's copy. -/
theorem copyArg_ok {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) {j i : Nat} (hj : j < 11)
    (hi : 4 * i + 4 ≤ 36) {is : List Instr} {Q : State → Prop}
    (k : ∀ u, Ready s₀ u → u.mem = t.mem.writeW (off (rBase s₀) (4 * i)) (X86.arg s₀ j) →
      Keeps [.eax] t u → WP isa (.block is) u Q) :
    WP isa (.block (copyArg j i ++ is)) t Q := by
  unfold copyArg
  simp only [List.cons_append, List.nil_append]
  refine wp_movS (h.argSrc A hj) fun u₁ v₁ _ => ?_
  have h₁ := h.upd v₁ (by decide)
  refine wp_slot h₁.rf (by unfold KeyRandom.frameBytes; omega_using [hi]) v₁.gpr fun u₂ f₂ m₂ g₂ r₂ w₂ _ _ => ?_
  refine k u₂ (h₁.congr (rs := []) ⟨fun r _ => by rw [g₂], r₂, w₂⟩
    (by rw [m₂]; exact frame_store s₀ _ (by unfold KeyRandom.frameBytes; omega_using [hi]) _)) (by rw [m₂, v₁.mem])
    (v₁.keeps.trans ⟨fun r _ => by rw [g₂], r₂, w₂⟩)

/-- The memory after `deriveArgs`, from `m`, with the stack pointer `sp`. -/
def argsMem (s₀ : State) (m : Mem) (sp : BitVec 32) : Mem :=
  (((((((((m.writeW (off (rBase s₀) 0) (X86.arg s₀ 0)).writeW (off (rBase s₀) 4) (X86.arg s₀ 1)).writeW (off (rBase s₀) 8) (X86.arg s₀ 3)).writeW (off (rBase s₀) 12) (X86.arg s₀ 4)).writeW (off (rBase s₀) 16) (X86.arg s₀ 5)).writeW (off (rBase s₀) 20) (sp + BitVec.ofNat 32 oNonce)).writeW (off (rBase s₀) 24) (X86.arg s₀ 6)).writeW (off (rBase s₀) 28) (X86.arg s₀ 9)).writeW (off (rBase s₀) 32) (X86.arg s₀ 10))

theorem argsMem_slots (s₀ : State) (m : Mem) (sp : BitVec 32) :
    ∀ i < 9, slot (argsMem s₀ m sp) (rBase s₀) (4 * i) = callVal s₀ sp i := by
  intro i hi
  unfold argsMem
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
    simp (disch := decide) only [slot_write_self, slot_write_ne, Nat.reduceMul, callVal]

/-- A store within the range `(o, n)`. -/
theorem store_in (B : Addr) (m : Mem) {d o n : Nat} (v : BitVec 32) {rs : List (Nat × Nat)}
    (hm : (o, n) ∈ rs) (h₁ : o ≤ d) (h₂ : d + 4 ≤ o + n) (hb : d + 4 ≤ 2 ^ 64) :
    Outs B rs m (m.writeW (off B d) v) :=
  Outs.of_outside ((writeW32_outside m B v hb).mono h₁ h₂) hm

theorem argsMem_outs (s₀ : State) (m : Mem) (sp : BitVec 32) : Outs (rBase s₀) [(0, 36)] m (argsMem s₀ m sp) := by
  unfold argsMem
  have e := fun {m : Mem} {d : Nat} (v : BitVec 32) (h : d + 4 ≤ 36) =>
    store_in (rBase s₀) m (rs := [(0, 36)]) (o := 0) (n := 36) (d := d) v (List.mem_singleton_self _)
      (Nat.zero_le _) h (by omega_using [h])
  exact ((((((((e _ (by decide)).trans (e _ (by decide))).trans (e _ (by decide))).trans (e _ (by decide))).trans (e _ (by decide))).trans (e _ (by decide))).trans (e _ (by decide))).trans (e _ (by decide))).trans (e _ (by decide))

theorem deriveArgs_ok {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ u, Ready s₀ u → u.mem = argsMem s₀ t.mem (t.gpr .esp) → Keeps [.eax] t u → WP isa (.block is) u Q) :
    WP isa (.block (deriveArgs ++ is)) t Q := by
  unfold deriveArgs
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine copyArg_ok A h (by decide) (by decide) fun u₁ h₁ m₁ k₁ => ?_
  refine copyArg_ok A h₁ (by decide) (by decide) fun u₂ h₂ m₂ k₂ => ?_
  refine copyArg_ok A h₂ (by decide) (by decide) fun u₃ h₃ m₃ k₃ => ?_
  refine copyArg_ok A h₃ (by decide) (by decide) fun u₄ h₄ m₄ k₄ => ?_
  refine copyArg_ok A h₄ (by decide) (by decide) fun u₅ h₅ m₅ k₅ => ?_
  refine wp_movS rfl fun u₆ v₆ _ => wp_addi fun u₇ v₇ => ?_
  have h₇ := (h₅.upd v₆ (by decide)).upd v₇ (by decide)
  refine wp_slot h₇.rf (by decide) v₇.gpr fun u₈ f₈ m₈ g₈ r₈ w₈ _ _ => ?_
  have k₈ : Keeps [.eax] u₅ u₈ := ((v₆.keeps).trans v₇.keeps).trans ⟨fun r _ => by rw [g₈], r₈, w₈⟩
  have h₈ : Ready s₀ u₈ := h₅.congr k₈ (by
    rw [m₈, v₇.mem, v₆.mem]; exact frame_store s₀ _ (by decide) _)
  refine copyArg_ok A h₈ (by decide) (by decide) fun u₉ h₉ m₉ k₉ => ?_
  refine copyArg_ok A h₉ (by decide) (by decide) fun u₁₀ h₁₀ m₁₀ k₁₀ => ?_
  refine copyArg_ok A h₁₀ (by decide) (by decide) fun u₁₁ h₁₁ m₁₁ k₁₁ => ?_
  have kk : Keeps [.eax] t u₁₁ := (((((((k₁.trans k₂).trans k₃).trans k₄).trans k₅).trans k₈).trans k₉).trans k₁₀).trans k₁₁
  refine k u₁₁ h₁₁ ?_ kk
  have esp : u₅.gpr .esp = t.gpr .esp := ((((k₁.trans k₂).trans k₃).trans k₄).trans k₅).1 _ (by decide)
  rw [m₁₁, m₁₀, m₉, m₈, v₇.mem, v₆.mem, m₅, m₄, m₃, m₂, m₁, v₆.gpr, esp]
  rfl

end VG.Proof.Dsa.X86.KeyRandom

end

/-! # Save registers and initialize key-generation consumption and status -/

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

/-- Save the callee-saved registers, and start the counts. -/
theorem entry_ok {s₀ t : State} (h : Ready s₀ t) (hb : t.gpr .ebx = s₀.gpr .ebx) (hs : t.gpr .esi = s₀.gpr .esi)
    (hd : t.gpr .edi = s₀.gpr .edi) (hp : t.gpr .ebp = s₀.gpr .ebp) :
    WP isa (.block entry) t fun u => Ready s₀ u ∧ Saved s₀ u.mem ∧
      slot u.mem (rBase s₀) oUsed = 0 ∧ slot u.mem (rBase s₀) oStatus = 0 ∧
      Outs (rBase s₀) [(oSaveEbx, 44)] t.mem u.mem := by
  unfold entry
  refine wp_slot h.rf (by decide) hb fun t₁ f₁ m₁ g₁ r₁ w₁ _ _ => ?_
  refine wp_slot f₁ (by decide) (v := s₀.gpr .esi) (by rw [g₁]; exact hs) fun t₂ f₂ m₂ g₂ r₂ w₂ _ _ => ?_
  refine wp_slot f₂ (by decide) (v := s₀.gpr .edi) (by rw [g₂, g₁]; exact hd) fun t₃ f₃ m₃ g₃ r₃ w₃ _ _ => ?_
  refine wp_slot f₃ (by decide) (v := s₀.gpr .ebp) (by rw [g₃, g₂, g₁]; exact hp) fun t₄ f₄ m₄ g₄ r₄ w₄ _ _ => ?_
  refine wp_movS rfl fun t₅ u₅ _ => wp_slot (f₄.of_keeps u₅.keeps) (by decide) u₅.gpr
    fun t₆ f₆ m₆ g₆ r₆ w₆ _ _ => wp_slot f₆ (by decide) (v := (0 : BitVec 32)) (by rw [g₆]; exact u₅.gpr)
    fun t₈ f₈ m₈ g₈ r₈ w₈ _ _ => WP.block_nil ?_
  have hm : t₈.mem = (((((((t.mem.writeW (off (rBase s₀) oSaveEbx) (s₀.gpr .ebx)).writeW
      (off (rBase s₀) oSaveEsi) (s₀.gpr .esi)).writeW (off (rBase s₀) oSaveEdi) (s₀.gpr .edi)).writeW
      (off (rBase s₀) oSaveEbp) (s₀.gpr .ebp)).writeW (off (rBase s₀) oUsed) (0 : BitVec 32)).writeW
      (off (rBase s₀) oStatus) (0 : BitVec 32))) := by
    rw [m₈, m₆, u₅.mem, m₄, m₃, m₂, m₁]
  have kk : Keeps [.eax] t t₈ :=
    (((((Keeps.trans (⟨fun r _ => by rw [g₁], r₁, w₁⟩ : Keeps [.eax] t t₁) ⟨fun r _ => by rw [g₂], r₂, w₂⟩).trans
      ⟨fun r _ => by rw [g₃], r₃, w₃⟩).trans ⟨fun r _ => by rw [g₄], r₄, w₄⟩).trans u₅.keeps).trans
      ⟨fun r _ => by rw [g₆], r₆, w₆⟩).trans ⟨fun r _ => by rw [g₈], r₈, w₈⟩
  have e := fun {m : Mem} {d : Nat} (v : BitVec 32) (h₁ : oSaveEbx ≤ d) (h₂ : d + 4 ≤ oSaveEbx + 44) =>
    store_in (rBase s₀) m (rs := [(oSaveEbx, 44)]) v (List.mem_singleton_self _) h₁ h₂ (by unfold oSaveEbx at h₂; omega_using [h₂])
  refine ⟨h.congr kk (by
      rw [hm]
      exact (((((frame_store s₀ _ (by decide) _).trans (frame_store s₀ _ (by decide) _)).trans
        (frame_store s₀ _ (by decide) _)).trans (frame_store s₀ _ (by decide) _)).trans
        (frame_store s₀ _ (by decide) _)).trans (frame_store s₀ _ (by decide) _)),
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | (rw [hm]; simp (disch := decide) only [slot_write_self, slot_write_ne]; done)
    | (rw [hm]; exact (((((e _ (by decide) (by decide)).trans (e _ (by decide) (by decide))).trans
        (e _ (by decide) (by decide))).trans (e _ (by decide) (by decide))).trans
        (e _ (by decide) (by decide))).trans (e _ (by decide) (by decide)))

end VG.Proof.Dsa.X86.KeyRandom
