module

public import VerifiedGarbage.Proof.Framework.X86_64.RegFree
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# States equal but for some registers (x86-64)

`Eqv D s v`: `v` is `s` but for the registers of `D`. Where an instruction
reads none of `D`, it runs from `v` as from `s`, and the registers of `D` that
it writes are equal again after it (`deadStep`).
-/

@[expose] public section

namespace VG.X86_64

/-- `v` is `s` with other values in the registers `D`. -/
def Eqv : List Reg → State → State → Prop
  | [], s, v => s = v
  | q :: D, s, v => ∃ x, Eqv D (s.setReg q x) v

/-- `i` writes `q`, all 64 bits, and does not read it. -/
def Instr.kills (q : Reg) : Instr → Bool
  | .mov d src | .mov32 d src => d == q && src.noReg q
  | .movImm64 d _ | .movqR d _ | .leaSym d _ => d == q
  | .lea d m | .movzx8 d m | .movzx16 d m => d == q && m.noReg q
  | .alu32 .xor d (.reg r) => d == q && r == q
  | .mul r => q == .rdx && r != .rdx
  | .mulx hi lo src => (hi == q || lo == q) && q != .rdx && src.noReg q
  | _ => false

/-- `i` neither reads nor writes `q`: `Instr.regFree` without what is unnamed, and with `neg`, `kmovw`, `vpblendmq`, `ekop` and `emem`. -/
def Instr.free (q : Reg) : Instr → Bool
  | .neg d => d != q
  | .kmovwK _ r => r != q
  | .emem _ _ m => m.noReg q
  | .vpblendmq .. | .ekop .. => true
  | i => i.regFree q && !i.implicit q

/-- The registers of `D` that still differ after `i`; none if it reads one. -/
def deadStep (i : Instr) : List Reg → Option (List Reg)
  | [] => some []
  | q :: D => if i.free q then (deadStep i D).map (q :: ·)
    else if i.kills q then deadStep i D else none

/-- `deadStep` of the instructions of `l` in turn. -/
def deadSteps : List Instr → List Reg → Option (List Reg)
  | [], D => some D
  | i :: l, D => (deadStep i D).bind (deadSteps l)

theorem setReg_setReg_same (s : State) (q : Reg) (x y : BitVec 64) : (s.setReg q x).setReg q y = s.setReg q y := by
  simp only [State.setReg, State.mk.injEq, and_true]
  funext r; by_cases h : r = q <;> simp [h]

theorem setReg_comm (s : State) {q r : Reg} (h : q ≠ r) (x y : BitVec 64) :
    (s.setReg q x).setReg r y = (s.setReg r y).setReg q x := by
  simp only [State.setReg, State.mk.injEq, and_true]
  funext a; by_cases h₁ : a = q <;> by_cases h₂ : a = r <;> simp_all

theorem exec_kills {q : Reg} {s : State} {x : BitVec 64} {i : Instr} (h : i.kills q = true) :
    exec i (s.setReg q x) = exec i s ∧ addrs i (s.setReg q x) = addrs i s := by
  cases i with
  | mov d src =>
    simp only [Instr.kills, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, by simp only [addrs]; rw [srcAddrs_setQ h]⟩
    simp only [reduceExec, readSrc_setQ h, setReg_setReg_same]
  | mov32 d src =>
    simp only [Instr.kills, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, by simp only [addrs]; rw [srcAddrs_setQ h]⟩
    simp only [reduceExec, readSrc32_setQ h, State.setReg32, setReg_setReg_same]
  | movImm64 d v =>
    simp only [Instr.kills, beq_iff_eq] at h
    subst h
    exact ⟨by simp only [reduceExec, setReg_setReg_same], rfl⟩
  | movqR d v =>
    simp only [Instr.kills, beq_iff_eq] at h
    subst h
    exact ⟨by simp only [reduceExec, setReg_setReg_same]; rfl, rfl⟩
  | leaSym d n =>
    simp only [Instr.kills, beq_iff_eq] at h
    subst h
    exact ⟨by simp only [reduceExec, setReg_setReg_same]; rfl, rfl⟩
  | lea d m =>
    simp only [Instr.kills, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨by simp only [reduceExec, ea_setQ h, setReg_setReg_same], rfl⟩
  | movzx8 d m =>
    simp only [Instr.kills, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, by simp only [addrs]; rw [ea_setQ h]⟩
    simp only [reduceExec]; rw [ea_setQ h]
    simp only [setReg_setReg_same]; rfl
  | movzx16 d m =>
    simp only [Instr.kills, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, by simp only [addrs]; rw [ea_setQ h]⟩
    simp only [reduceExec]; rw [ea_setQ h]
    simp only [setReg_setReg_same]; rfl
  | alu32 op d src =>
    cases op <;> cases src <;> simp only [Instr.kills, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    simp only [reduceExec, execAlu32, readSrc32, Option.bind_some, BitVec.xor_self, arithFlags_setQ, State.setReg32,
      setReg_setReg_same]
  | mul r =>
    simp only [Instr.kills, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, rfl⟩
    simp only [reduceExec, execMul, setQ_gpr h, setQ_gpr (show Reg.rax ≠ .rdx by decide), setFlags_setQ,
      setReg_setQ (show Reg.rax ≠ .rdx by decide), setReg_setReg_same]
  | mulx hi lo src =>
    simp only [Instr.kills, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h, hq⟩, hs⟩ := h
    refine ⟨?_, by simp only [addrs]; rw [srcAddrs_setQ hs]⟩
    simp only [reduceExec, execMulx]
    cases src with
    | imm _ => rfl
    | _ =>
      simp only [readSrc_setQ hs, setQ_gpr (Ne.symm hq)]
      congr 1; funext b
      by_cases e : lo = q
      · subst e
        by_cases e' : hi = lo
        · subst e'; simp only [setReg_setReg_same]
        · simp only [setReg_setReg_same]
      · obtain rfl := h.resolve_right e
        simp only [setReg_setQ e, setReg_setReg_same]
  | _ => simp only [Instr.kills, Bool.false_eq_true] at h

theorem exec_free {q : Reg} {s : State} {x : BitVec 64} {i : Instr} (h : i.free q = true) :
    exec i (s.setReg q x) = (exec i s).map (·.setReg q x) ∧ addrs i (s.setReg q x) = addrs i s := by
  have gen : (i.regFree q && !i.implicit q) = true →
      exec i (s.setReg q x) = (exec i s).map (·.setReg q x) ∧ addrs i (s.setReg q x) = addrs i s := fun h => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨exec_setFree h.2 h.1, addrs_setQ h.1⟩
  cases i with
  | neg d =>
    simp only [Instr.free, bne_iff_ne, ne_eq] at h
    refine ⟨?_, rfl⟩
    simp only [reduceExec, execNeg, Option.map_some, setQ_gpr h, arithFlags_setQ, setReg_setQ h]
  | kmovwK d r =>
    simp only [Instr.free, bne_iff_ne, ne_eq] at h
    refine ⟨?_, rfl⟩
    simp only [reduceExec, Option.map_some, setQ_gpr h]; rfl
  | emem op d m =>
    simp only [Instr.free] at h
    refine ⟨exec_emem_congr (s := s) (t := s.setReg q x) (·.setReg q x) (fun r _ => by cases r <;> rfl)
      (fun _ => rfl) (fun r _ _ _ _ => by cases r <;> rfl) _ (ea_setQ h), ?_⟩
    simp only [addrs]; rw [ea_setQ h]
  | vpblendmq d k a b =>
    refine ⟨?_, rfl⟩
    cases k
    · rfl
    all_goals simp only [reduceExec, Option.map_some, vz_setQ]; cases d <;> rfl
  | ekop op d k z =>
    exact ⟨exec_ekop_congr (s := s) (t := s.setReg q x) (·.setReg q x) (fun r _ => by cases r <;> rfl) rfl
      (fun r _ _ _ _ => by cases r <;> rfl) _ _ _ _, rfl⟩
  | _ => exact gen h

/-- `i` runs from a state equal but for `D` as from the state itself. -/
theorem exec_deadStep {i : Instr} : ∀ {D D' : List Reg} {s v s' : State}, deadStep i D = some D' → Eqv D s v →
    exec i s = some s' → ∃ v', exec i v = some v' ∧ addrs i v = addrs i s ∧ Eqv D' s' v'
  | [], D', s, v, s', hd, h, he => by
    cases hd; cases h; exact ⟨s', he, rfl, rfl⟩
  | q :: D, D', s, v, s', hd, ⟨x, h⟩, he => by
    simp only [deadStep] at hd
    split at hd
    · rename_i hf
      obtain ⟨f₁, f₂⟩ := exec_free (s := s) (x := x) hf
      simp only [Option.map_eq_some_iff] at hd
      obtain ⟨D₁, hd, rfl⟩ := hd
      obtain ⟨v', h₁, h₂, h₃⟩ := exec_deadStep hd h (by rw [f₁, he]; rfl)
      exact ⟨v', h₁, h₂.trans f₂, x, h₃⟩
    · split at hd
      · rename_i hk
        obtain ⟨e₁, e₂⟩ := exec_kills (s := s) (x := x) hk
        obtain ⟨v', h₁, h₂, h₃⟩ := exec_deadStep hd h (e₁.trans he)
        exact ⟨v', h₁, h₂.trans e₂, h₃⟩
      · cases hd

theorem execBlock_deadSteps : ∀ {l : List Instr} {D D' : List Reg} {s v s' : State} {t : List Leak},
    deadSteps l D = some D' → Eqv D s v → execBlock isa l s = some (s', t) →
    ∃ v', execBlock isa l v = some (v', t) ∧ Eqv D' s' v'
  | [], D, D', s, v, s', t, hd, h, he => by
    cases hd; cases he; exact ⟨v, rfl, h⟩
  | i :: l, D, D', s, v, s', t, hd, h, he => by
    simp only [deadSteps, Option.bind_eq_some_iff] at hd
    obtain ⟨D₁, hd₁, hd⟩ := hd
    simp only [execBlock] at he
    cases hx : exec i s with
    | none => rw [hx] at he; cases he
    | some s₁ =>
      rw [hx] at he
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨⟨s₂, t₂⟩, he, hp⟩ := he
      cases hp
      obtain ⟨v₁, h₁, h₂, h₃⟩ := exec_deadStep hd₁ h hx
      obtain ⟨v', h₄, h₅⟩ := execBlock_deadSteps hd h₃ he
      refine ⟨v', ?_, h₅⟩
      simp only [execBlock]
      rw [show exec i v = some v₁ from h₁]
      simp only [h₄, Option.map_some]
      rw [show addrs i v = addrs i s from h₂]

/-- States equal but for `D`, by their registers. -/
theorem eqv_iff : ∀ {D : List Reg} {s v : State},
    Eqv D s v ↔ (∀ r, r ∉ D → v.gpr r = s.gpr r) ∧ v = { s with gpr := v.gpr }
  | [], s, v => ⟨fun h => by cases h; exact ⟨fun _ _ => rfl, rfl⟩, fun ⟨h₁, h₂⟩ => by
      rw [h₂, show v.gpr = s.gpr from funext fun r => h₁ r List.not_mem_nil]; rfl⟩
  | q :: D, s, v => by
    simp only [Eqv, eqv_iff (D := D)]
    constructor
    · rintro ⟨x, h₁, h₂⟩
      refine ⟨fun r hr => ?_, h₂⟩
      rw [h₁ r fun h => hr (List.mem_cons_of_mem _ h)]
      exact setQ_gpr fun h => hr (h ▸ List.mem_cons_self)
    · rintro ⟨h₁, h₂⟩
      refine ⟨v.gpr q, fun r hr => ?_, h₂⟩
      by_cases h : r = q
      · subst h; simp [State.setReg]
      · rw [setQ_gpr h]; exact h₁ r (by simp [h, hr])

theorem Eqv.mono {D E : List Reg} (hs : D ⊆ E) {s v : State} (h : Eqv D s v) : Eqv E s v :=
  eqv_iff.mpr ⟨fun r hr => (eqv_iff.mp h).1 r fun hD => hr (hs hD), (eqv_iff.mp h).2⟩

theorem Eqv.trans {D E F : List Reg} (hD : D ⊆ F) (hE : E ⊆ F) {s u v : State} (h : Eqv D s u) (h' : Eqv E u v) :
    Eqv F s v := by
  obtain ⟨h₁, h₂⟩ := eqv_iff.mp h
  obtain ⟨h₃, h₄⟩ := eqv_iff.mp h'
  refine eqv_iff.mpr ⟨fun r hr => (h₃ r fun h => hr (hE h)).trans (h₁ r fun h => hr (hD h)), ?_⟩
  rw [h₂] at h₄; exact h₄

theorem Eqv.eval : ∀ {D : List Reg} {s v : State}, Eqv D s v → ∀ c, eval c v = eval c s
  | [], _, _, h, _ => by cases h; rfl
  | _ :: _, _, _, ⟨_, h⟩, c => (h.eval c).trans (eval_setQ c)

end VG.X86_64
