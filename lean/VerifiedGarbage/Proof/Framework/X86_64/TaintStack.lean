module

public import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintSym

/-!
# x86-64 taint tracking that keeps the public slots across calls

`taintSym L` forgets every public slot at a call (`Taint.callStep`): the call
stores its return address at `rsp - 8`, which it does not know to be outside
the writable regions. `taintSt L` is `taintSym L` with what it knows of the
stack: a window `[rsp - g.1, rsp + g.2)` that no writable region overlaps
(`SpOk g`), as a contract says of the stack its calls use and of the return
address (`Abi.reserved`). A call with at least 8 bytes of the window below
`rsp` keeps the slots, and the window, now `[rsp' - (g.1 - 8), rsp' + g.2 + 8)`
of the new `rsp'`, is the same bytes; a return moves it back. An instruction
that may write `rsp` (`!keepsSp`) forgets the window. Its taints are
`taintSym L`'s with the window; nothing else changes, so a check with it
proves the same `ConstantTime`.
-/

@[expose] public section

namespace VG.X86_64

namespace Taint

/-- No byte of a writable region is in the window `[rsp - g.1, rsp + g.2)`. -/
def SpOk (g : Nat × Nat) (s : State) : Prop :=
  g.1 + g.2 < 2 ^ 64 ∧
    ∀ r ∈ s.wr, ∀ k < r.len, ¬ (r.base + BitVec.ofNat 64 k - s.gpr .rsp + BitVec.ofNat 64 g.1).toNat < g.1 + g.2

theorem spOk_zero (s : State) : SpOk (0, 0) s := ⟨by decide, fun _ _ _ _ h => Nat.not_lt_zero _ h⟩

theorem SpOk.congr {g : Nat × Nat} {s s' : State} (h : SpOk g s) (hsp : s'.gpr .rsp = s.gpr .rsp) (hwr : s'.wr = s.wr) :
    SpOk g s' := ⟨h.1, fun r hr k hk => by rw [hsp]; exact h.2 r (hwr ▸ hr) k hk⟩

/-- A smaller window within a larger. -/
theorem win_mono {D : BitVec 64} {a b n m : Nat} (hb : b ≤ a) (hn : n + (a - b) ≤ m) (hm : m < 2 ^ 64)
    (h : ¬ (D + BitVec.ofNat 64 a).toNat < m) : ¬ (D + BitVec.ofNat 64 b).toNat < n := by
  intro ht
  apply h
  rw [show a = b + (a - b) by omega, ← Offset.add_ofNat_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem SpOk.mono {g g' : Nat × Nat} {s : State} (h : SpOk g s) (h1 : g'.1 ≤ g.1) (h2 : g'.2 ≤ g.2) : SpOk g' s :=
  ⟨by have := h.1; omega, fun r hr k hk => win_mono h1 (by omega) h.1 (h.2 r hr k hk)⟩

/-- The return address a call stores is in no writable region. -/
theorem SpOk.call_out {g : Nat × Nat} {s : State} (h : SpOk g s) (h8 : 8 ≤ g.1) {r : Region} (hr : r ∈ s.wr)
    {k : Nat} (hk : k < r.len) : ¬ (r.base + BitVec.ofNat 64 k - (s.gpr .rsp - 8)).toNat < 8 := by
  rw [Offset.sub_sub_eq]
  exact win_mono (n := 8) h8 (by omega) h.1 (h.2 r hr k hk)

theorem win_call (x sp : BitVec 64) {a : Nat} (ha : 8 ≤ a) :
    x - (sp - 8) + BitVec.ofNat 64 (a - 8) = x - sp + BitVec.ofNat 64 a := by
  rw [Offset.sub_sub_eq, BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat,
    show 8 + (a - 8) = a by omega]

theorem win_ret (x sp : BitVec 64) (a : Nat) : x - (sp + 8) + BitVec.ofNat 64 (a + 8) = x - sp + BitVec.ofNat 64 a := by
  rw [Offset.sub_add_eq, BitVec.ofNat_add, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl, BitVec.add_comm (BitVec.ofNat 64 a),
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A byte of a public slot is in a writable region. -/
theorem slot_mem {τ : T} {s : State} (hw : Wf τ s) (hok : SlotsOk τ) {sl : Nat × Nat × Nat} (hsl : sl ∈ τ.slots)
    {k : Nat} (h1 : sl.2.1 ≤ k) (h2 : k < sl.2.1 + sl.2.2) :
    region s sl.1 ∈ s.wr ∧ k < (region s sl.1).len := by
  have hle := hok sl hsl
  have hne := lens_ne (τ := τ) (i := sl.1) (n := k + 1) (by omega) (by omega)
  obtain ⟨hi, he⟩ := region_mem hw hne (i := sl.1) (by omega)
  have hl := region_len hw hne sl.1
  exact ⟨he ▸ List.getElem_mem hi, by omega⟩

/-- `callStep`, but keeping the slots where the window has room for the return address. -/
def callSt (τ : T × (Nat × Nat)) : Option (T × (Nat × Nat)) :=
  if pub τ.1 .rsp then
    some (if 8 ≤ τ.2.1 then ({ τ.1 with bases := kill τ.1 .rsp, lo := .empty }, (τ.2.1 - 8, τ.2.2 + 8))
      else ({ τ.1 with bases := kill τ.1 .rsp, slots := [], lo := .empty }, (0, 0)))
  else none

/-- `retStep`, with the window moved back. -/
def retSt (τ : T × (Nat × Nat)) : Option (T × (Nat × Nat)) :=
  if pub τ.1 .rsp then
    some ({ τ.1 with bases := kill τ.1 .rsp, lo := .empty }, if 8 ≤ τ.2.2 then (τ.2.1 + 8, τ.2.2 - 8) else (0, 0))
  else none

theorem callSt_sound {L : List String} {τ τ' : T × (Nat × Nat)} {s₁ s₂ s₁' s₂' : State}
    (ha : AgreeS L τ.1 s₁ s₂ ∧ SpOk τ.2 s₁ ∧ SpOk τ.2 s₂) (hs : callSt τ = some τ')
    (e₁ : isa.call s₁ = some s₁') (e₂ : isa.call s₂ = some s₂') :
    isa.callAddrs s₁ = isa.callAddrs s₂ ∧ (AgreeS L τ'.1 s₁' s₂' ∧ SpOk τ'.2 s₁' ∧ SpOk τ'.2 s₂') := by
  unfold callSt at hs
  split at hs <;> [rename_i hp; cases hs]
  have hc : (taintSym L).call τ.1 = some { τ.1 with bases := kill τ.1 .rsp, slots := [], lo := .empty } := by
    show callStep τ.1 = _
    unfold callStep; split
    · rfl
    · contradiction
  obtain ⟨hA, ⟨h, hsy⟩⟩ := (taintSym L).call_sound ha.1 hc e₁ e₂
  simp only [isa, call, Option.some.injEq] at e₁ e₂
  subst e₁ e₂
  obtain rfl := Option.some.inj hs
  split
  · rename_i h8
    have keep (s : State) (hW : Wf τ.1 s) (hS : SpOk τ.2 s) {sl : Nat × Nat × Nat} (hsl : sl ∈ τ.1.slots) {k : Nat}
        (h1 : sl.2.1 ≤ k) (h2 : k < sl.2.1 + sl.2.2) :
        (s.mem.writeW (s.gpr .rsp - 8) (s.unknowns 0)) (byteAddr s sl.1 k) = s.mem (byteAddr s sl.1 k) := by
      obtain ⟨hm, hk⟩ := slot_mem hW ha.1.1.ok hsl h1 h2
      exact Mem.write_apply (hS.call_out h8 hm hk)
    refine ⟨hA, ⟨⟨h.rf, h.wr, h.wf₁, h.wf₂, ha.1.1.ok, fun sl hsl k h1 h2 => ?_, h.lo, h.xr⟩, hsy⟩, ?_, ?_⟩
    · show (s₁.mem.writeW (s₁.gpr .rsp - 8) (s₁.unknowns 0)) (byteAddr s₁ sl.1 k) =
        (s₂.mem.writeW (s₂.gpr .rsp - 8) (s₂.unknowns 0)) (byteAddr s₂ sl.1 k)
      rw [keep s₁ ha.1.1.wf₁ ha.2.1 hsl h1 h2, keep s₂ ha.1.1.wf₂ ha.2.2 hsl h1 h2]
      exact ha.1.1.slots sl hsl k h1 h2
    · refine ⟨by have := ha.2.1.1; dsimp only; omega, fun r hr k hk => ?_⟩
      show ¬ (r.base + BitVec.ofNat 64 k - (s₁.gpr .rsp - 8) + BitVec.ofNat 64 (τ.2.1 - 8)).toNat < τ.2.1 - 8 + (τ.2.2 + 8)
      rw [win_call _ _ h8, show τ.2.1 - 8 + (τ.2.2 + 8) = τ.2.1 + τ.2.2 by omega]
      exact ha.2.1.2 r hr k hk
    · refine ⟨by have := ha.2.2.1; dsimp only; omega, fun r hr k hk => ?_⟩
      show ¬ (r.base + BitVec.ofNat 64 k - (s₂.gpr .rsp - 8) + BitVec.ofNat 64 (τ.2.1 - 8)).toNat < τ.2.1 - 8 + (τ.2.2 + 8)
      rw [win_call _ _ h8, show τ.2.1 - 8 + (τ.2.2 + 8) = τ.2.1 + τ.2.2 by omega]
      exact ha.2.2.2 r hr k hk
  · exact ⟨hA, ⟨h, hsy⟩, spOk_zero _, spOk_zero _⟩

theorem retSt_sound {L : List String} {τ τ' : T × (Nat × Nat)} {a₁ a₂ b₁ b₂ c₁ c₂ : State}
    (ha : AgreeS L τ.1 b₁ b₂ ∧ SpOk τ.2 b₁ ∧ SpOk τ.2 b₂) (hs : retSt τ = some τ')
    (e₁ : isa.ret a₁ b₁ = some c₁) (e₂ : isa.ret a₂ b₂ = some c₂) :
    isa.retAddrs b₁ = isa.retAddrs b₂ ∧ (AgreeS L τ'.1 c₁ c₂ ∧ SpOk τ'.2 c₁ ∧ SpOk τ'.2 c₂) := by
  unfold retSt at hs
  split at hs <;> [rename_i hp; cases hs]
  have hc : (taintSym L).ret τ.1 = some { τ.1 with bases := kill τ.1 .rsp, lo := .empty } := by
    show retStep τ.1 = _
    unfold retStep; split
    · rfl
    · contradiction
  obtain ⟨hA, hB⟩ := (taintSym L).ret_sound ha.1 hc e₁ e₂
  obtain rfl := Option.some.inj hs
  refine ⟨hA, hB, ?_⟩
  simp only [isa, ret] at e₁ e₂
  split at e₁ <;> [skip; cases e₁]
  split at e₂ <;> [skip; cases e₂]
  cases e₁; cases e₂
  have mv (b : State) (hS : SpOk τ.2 b) :
      SpOk (if 8 ≤ τ.2.2 then (τ.2.1 + 8, τ.2.2 - 8) else (0, 0)) (b.setReg .rsp (b.gpr .rsp + 8)) := by
    split
    · rename_i h8
      refine ⟨by have := hS.1; dsimp only; omega, fun r hr k hk => ?_⟩
      show ¬ (r.base + BitVec.ofNat 64 k - (b.gpr .rsp + 8) + BitVec.ofNat 64 (τ.2.1 + 8)).toNat < τ.2.1 + 8 + (τ.2.2 - 8)
      rw [win_ret, show τ.2.1 + 8 + (τ.2.2 - 8) = τ.2.1 + τ.2.2 by omega]
      exact hS.2 r hr k hk
    · exact spOk_zero _
  exact ⟨mv _ ha.2.1, mv _ ha.2.2⟩

end Taint

open _root_.VG.X86_64.Taint in
/-- `taintSym L`, with a window of the stack that no writable region overlaps, which keeps the public slots
across calls. -/
def taintSt (L : List String) : VG.Taint isa where
  T := Taint.T × (Nat × Nat)
  Agree τ s₁ s₂ := AgreeS L τ.1 s₁ s₂ ∧ SpOk τ.2 s₁ ∧ SpOk τ.2 s₂
  step τ i := (stepS L τ.1 i).map fun t => (t, if keepsSp i then τ.2 else (0, 0))
  step_sound {τ τ' i s₁ s₂ s₁' s₂'} ha hs e₁ e₂ := by
    cases h : stepS L τ.1 i with
    | none => rw [h] at hs; cases hs
    | some t =>
      rw [h] at hs; cases hs
      obtain ⟨hA, hB⟩ := stepS_sound ha.1 h e₁ e₂
      refine ⟨hA, hB, ?_⟩
      dsimp only
      split
      · rename_i hk
        have hw : isa.writesSp i = false := by rw [keepsSp_eq] at hk; simpa using hk
        exact ⟨ha.2.1.congr (exec_rsp hw e₁) (exec_regions e₁).2, ha.2.2.congr (exec_rsp hw e₂) (exec_regions e₂).2⟩
      · exact ⟨spOk_zero _, spOk_zero _⟩
  condPub τ c := (taintSym L).condPub τ.1 c
  cond_sound h hc := (taintSym L).cond_sound h.1 hc
  meet τ σ := ((taintSym L).meet τ.1 σ.1, (min τ.2.1 σ.2.1, min τ.2.2 σ.2.2))
  meet_left h := ⟨(taintSym L).meet_left h.1, h.2.1.mono (Nat.min_le_left _ _) (Nat.min_le_left _ _),
    h.2.2.mono (Nat.min_le_left _ _) (Nat.min_le_left _ _)⟩
  meet_right h := ⟨(taintSym L).meet_right h.1, h.2.1.mono (Nat.min_le_right _ _) (Nat.min_le_right _ _),
    h.2.2.mono (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩
  le τ σ := (taintSym L).le τ.1 σ.1 && Nat.ble τ.2.1 σ.2.1 && Nat.ble τ.2.2 σ.2.2
  le_sound {τ σ _ _} hle h := by
    simp only [Bool.and_eq_true, Nat.ble_eq] at hle
    exact ⟨(taintSym L).le_sound hle.1.1 h.1, h.2.1.mono hle.1.2 hle.2, h.2.2.mono hle.1.2 hle.2⟩
  call := callSt
  call_sound := callSt_sound
  ret := retSt
  ret_sound := retSt_sound
  push _ _ := none
  push_sound _ h := by cases h
  pop _ _ := none
  pop_sound _ h := by cases h

kernel_fn fun (L : List String) => VG.Taint.check (taintSt L)

/-- What a contract says of the stack: the `b` bytes below `rsp` and the `a` from it are in no
writable region. -/
theorem Taint.spOk_of {s : State} {b a : Nat} (hba : b + a < 2 ^ 64)
    (h : ∀ r ∈ s.wr, ∀ k < r.len, ¬ (r.base + BitVec.ofNat 64 k - s.gpr .rsp + BitVec.ofNat 64 b).toNat < b + a) :
    Taint.SpOk (b, a) s := ⟨hba, h⟩

end VG.X86_64
