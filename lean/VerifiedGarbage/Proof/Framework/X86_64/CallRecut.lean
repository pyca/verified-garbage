module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.Framework.X86_64.StackScratchConsts
import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
import VerifiedGarbage.Proof.Framework.X86_64.FlagBranch

/-!
# Other calls in verified code (x86-64)

Two codes with the same code once every call is inlined (`Code.inlineAll`)
differ only in which parts of it are functions of their own: what is
verified of one holds of the other (`Verified.recut`, and
`Verified.recutScratch` of code whose last argument is a scratch buffer), if
the postcondition reads the memory on return only within the function's
buffers, and the stack is enough for the calls' return addresses. Neither
code is run again: a run of the first gives one of its inlined form
(`Exec.inlineN`, the converse of `Exec.uninlineN`), which gives one of the
second, and its leakage determines that of the inlined form (`LiftsN.inj`),
so that of the second.
-/

@[expose] public section

namespace VG.X86_64

/-! ## A run of the inlined code from a run with calls -/

theorem loop_inlineN {body : Prog isa} {kc : Cond} {sp : Addr} {F : String → Addr} {D k : Nat}
    (ih : ∀ {b a' : State} {ta : List Leak} (hv : Mem) (u : Nat → BitVec 64),
      Exec isa body (NestState sp D k hv u b) ta a' → Clear (holeN sp D) b → b.gpr .rsp = sp →
      ∃ b' hv' u' t, Exec isa body.inlineAll b t b' ∧ a' = NestState sp D k hv' u' b' ∧ b'.gpr .rsp = sp ∧
        LiftsN sp F k body ta t)
    {a a' : State} {ta : List Leak} (h : Exec isa (.loop body kc) a ta a') :
    ∀ (b : State) (hv : Mem) (u : Nat → BitVec 64), a = NestState sp D k hv u b → Clear (holeN sp D) b →
      b.gpr .rsp = sp →
      ∃ b' hv' u' t, Exec isa (.loop body.inlineAll kc) b t b' ∧ a' = NestState sp D k hv' u' b' ∧
        b'.gpr .rsp = sp ∧ LiftsN sp F k (.loop body kc) ta t := by
  generalize e : (Code.loop body kc : Prog isa) = L at h
  induction h with
  | block | seq | iteT | iteF | call | frame | icall | icallNext => cases e
  | loopExit h₁ hk _ =>
    cases e
    rintro b hv u rfl hb hsp
    obtain ⟨b', hv', u', t, hx, rfl, hs', ⟨N, hl⟩⟩ := ih hv u h₁ hb hsp
    refine ⟨b', hv', u', t ++ [.branch false],
      .loopExit hx (by simp only [NestState] at hk; rw [eval_setRsp, eval_patch] at hk; exact hk), rfl, hs', N + 1,
      fun f hf r => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega_arith⟩
    simp only [liftTN, List.append_assoc, List.cons_append, List.nil_append, hl f (by omega_arith), Option.bind_some]
  | loopNext h₁ hk _ _ ih₂ =>
    cases e
    rintro b hv u rfl hb hsp
    obtain ⟨b₁, hv₁, u₁, t₁, hx₁, rfl, hs₁, ⟨N₁, hl₁⟩⟩ := ih hv u h₁ hb hsp
    obtain ⟨b', hv', u', t₂, hx₂, rfl, hs', ⟨N₂, hl₂⟩⟩ := ih₂ rfl b₁ hv₁ u₁ rfl (hb.of_exec hx₁) hs₁
    refine ⟨b', hv', u', t₁ ++ .branch true :: t₂,
      .loopNext hx₁ (by simp only [NestState] at hk; rw [eval_setRsp, eval_patch] at hk; exact hk) hx₂, rfl, hs',
      max N₁ N₂ + 1, fun f hf r => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega_arith⟩
    simp only [liftTN, List.append_assoc, List.cons_append, hl₁ f (by omega_arith), Option.bind_some]
    rw [hl₂ f (by omega_arith) r]; rfl

/-- A run of `c` inside `k` calls (of the `D` the hole has room for), from
the real state of `b` (`NestState`), is that of a run of `c.inlineAll` from
`b`, with the leakage `liftTN` gives: the converse of `Exec.uninlineN`. -/
theorem Exec.inlineN {c : Prog isa} {d : Nat} {inner : Bool} (hc : c.OkN [] d inner = true) {D k : Nat}
    (hkD : k + d ≤ D) (hD : 8 * D < 2 ^ 64) (hin : inner = false → k = 0) {sp : Addr} {F : String → Addr}
    {b a' : State} {ta : List Leak} (hv : Mem) (u : Nat → BitVec 64)
    (h : Exec isa c (NestState sp D k hv u b) ta a') (hb : Clear (holeN sp D) b) (hsp : b.gpr .rsp = sp) :
    ∃ b' hv' u' t, Exec isa c.inlineAll b t b' ∧ a' = NestState sp D k hv' u' b' ∧ b'.gpr .rsp = sp ∧
      LiftsN sp F k c ta t := by
  induction c generalizing d inner k b a' ta hv u with
  | icall i n body nx ih =>
    obtain ⟨_, _, _, _, _, _, _, _, hm, _⟩ := Code.OkN_icall hc
    exact absurd hm List.not_mem_nil
  | frame => cases d <;> simp only [Code.OkN, Bool.false_eq_true] at hc
  | block l =>
    have hr := Code.rsp_inlineAll hc
    simp only [Code.inlineAll] at hr ⊢
    cases h with
    | block h =>
    cases inner with
    | false =>
      obtain rfl := hin rfl
      rw [NestState_zero hsp, execBlock_F (F := State.patch (holeN sp D) hv u) (H := holeN sp D)
        (fun i _ s hs => ⟨exec_patch hs i, fun _ => addrs_patch hs⟩) hb, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', t⟩, hx, he⟩ := h
      cases he
      have hrsp : b'.gpr .rsp = sp := by
        rw [Exec.gpr (c := .block l) (fun i hi => (hr i hi).2) (.block hx), hsp]
      exact ⟨b', hv, u, t, .block hx, (NestState_zero hrsp).symm, hrsp, Exec.liftsN_block (.block hx)⟩
    | true =>
      rw [execBlock_F (F := NestState sp D k hv u) (H := holeN sp D) (fun i hi s hs => ⟨by
        have hi' := (hr i hi).1 rfl
        simp only [NestState]; rw [exec_setRsp hi', exec_patch hs, Option.map_map]; rfl, fun _ he => by
        simp only [NestState]; rw [addrs_setRsp ((hr i hi).1 rfl), addrs_patch hs he]⟩) hb, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', t⟩, hx, he⟩ := h
      cases he
      have hrsp : b'.gpr .rsp = sp := by
        rw [Exec.gpr (c := .block l) (fun i hi => (hr i hi).2) (.block hx), hsp]
      exact ⟨b', hv, u, t, .block hx, rfl, hrsp, Exec.liftsN_block (.block hx)⟩
  | seq a c ih₁ ih₂ =>
    simp only [Code.OkN, Bool.and_eq_true] at hc
    obtain ⟨t₁, t₂, s₁, h₁, h₂, rfl⟩ := Exec.seq_inv h
    obtain ⟨b₁, hv₁, u₁, r₁, hx₁, rfl, hs₁, ⟨N₁, hl₁⟩⟩ := ih₁ hc.1 hkD hin hv u h₁ hb hsp
    obtain ⟨b', hv', u', r₂, hx₂, rfl, hs', ⟨N₂, hl₂⟩⟩ := ih₂ hc.2 hkD hin hv₁ u₁ h₂ (hb.of_exec hx₁) hs₁
    refine ⟨b', hv', u', r₁ ++ r₂, .seq hx₁ hx₂, rfl, hs', max N₁ N₂ + 1, fun f hf r => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega_arith⟩
    simp only [liftTN, List.append_assoc, hl₁ f (by omega_arith), Option.bind_some, hl₂ f (by omega_arith) r,
      Option.map_some]
  | ite kc th el ih₁ ih₂ =>
    simp only [Code.OkN, Bool.and_eq_true] at hc
    have hev : eval kc (NestState sp D k hv u b) = eval kc b := by
      simp only [NestState]; rw [eval_setRsp, eval_patch]
    rcases Exec.ite_inv h with ⟨t, rfl, hk, h₁⟩ | ⟨t, rfl, hk, h₁⟩
    · obtain ⟨b', hv', u', r₁, hx, rfl, hs', ⟨N, hl⟩⟩ := ih₁ hc.1 hkD hin hv u h₁ hb hsp
      refine ⟨b', hv', u', .branch true :: r₁, .iteT (hev.symm.trans hk) hx, rfl, hs', N + 1, fun f hf r => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega_arith⟩
      simp only [liftTN, List.cons_append, hl f (by omega_arith) r, Option.map_some]
    · obtain ⟨b', hv', u', r₁, hx, rfl, hs', ⟨N, hl⟩⟩ := ih₂ hc.2 hkD hin hv u h₁ hb hsp
      refine ⟨b', hv', u', .branch false :: r₁, .iteF (hev.symm.trans hk) hx, rfl, hs', N + 1, fun f hf r => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega_arith⟩
      simp only [liftTN, List.cons_append, hl f (by omega_arith) r, Option.map_some]
  | loop body kc ih =>
    simp only [Code.OkN] at hc
    exact loop_inlineN (fun hv₁ u₁ h₁ hb₁ hs₁ => ih hc hkD hin hv₁ u₁ h₁ hb₁ hs₁) h b hv u rfl hb hsp
  | call n body ih =>
    cases d with
    | zero => simp only [Code.OkN, Bool.false_eq_true] at hc
    | succ d =>
    simp only [Code.OkN] at hc
    simp only [Code.inlineAll]
    cases h with
    | call hcall hbody hret =>
    have hcall' : isa.call (NestState sp D k hv u b) =
        some (NestState sp D (k + 1) (hv.writeW (retSlot sp (k + 1)) (u 0)) (fun n => u (n + 1)) b) := by
      simp only [isa, call, NestState_rsp, retSlot_succ]
      congr 1
      simp only [NestState, State.patch, State.setReg,
        overlay_slot_writeW (k := k + 1) (by omega_arith) (by omega_arith) hD]
      congr 1
      funext r
      split <;> rfl
    obtain rfl := Option.some.inj (hcall.symm.trans hcall')
    obtain ⟨b', hv', u', r₁, hx, rfl, hs', ⟨N, hl⟩⟩ :=
      ih hc (k := k + 1) (by omega_arith) (fun h => absurd h (by decide)) _ _ hbody hb hsp
    have he : a' = NestState sp D k hv' u' b' := by
      simp only [isa, ret] at hret
      split at hret
      · simp only [Option.some.injEq, NestState_rsp, retSlot_succ_add] at hret
        rw [← hret]
        simp only [NestState, setReg_setReg]
      · cases hret
    refine ⟨b', hv', u', r₁, hx, he, hs', N + 1, fun f hf r => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega_arith⟩
    simp only [liftTN, hl f (by omega_arith) r, Option.map_some, NestState_rsp,
      retSlot_succ, List.map_cons, List.map_nil, List.cons_append, List.nil_append]

/-- A run of `c` from `s` is that of a run of `c.inlineAll`, but for the `8 d`
bytes below `rsp` and the unknowns. -/
theorem Exec.to_inlineAll {c : Prog isa} {d : Nat} (hc : c.InlineOkN d = true) (hD : 8 * d < 2 ^ 64)
    {s s' : State} {t : List Leak} (h : Exec isa c s t s') (hs : Clear (holeN (s.gpr .rsp) d) s) :
    ∃ b hv u tb, Exec isa c.inlineAll s tb b ∧ s' = b.patch (holeN (s.gpr .rsp) d) hv u ∧
      b.gpr .rsp = s.gpr .rsp ∧ LiftsN (s.gpr .rsp) s.syms 0 c t tb := by
  have h' : Exec isa c (NestState (s.gpr .rsp) d 0 s.mem s.unknowns s) t s' := by
    rw [NestState_zero rfl, State.patch_self]; exact h
  obtain ⟨b, hv, u, tb, hx, rfl, hr, hl⟩ :=
    Exec.inlineN (F := s.syms) hc (k := 0) (by omega_arith) hD (fun _ => rfl) _ _ h' hs rfl
  exact ⟨b, hv, u, tb, hx, NestState_zero hr, hr, hl⟩

/-! ## The leakage of the inlined code, from that of the code with calls -/

theorem liftTN_inj {sp : Addr} {F : String → Addr} :
    ∀ {f k : Nat} {c : Prog isa} {t₁ t₂ a₁ a₂ r₁ r₂ x₁ x₂ : List Leak},
      liftTN sp F k f c t₁ = some (a₁, r₁) → liftTN sp F k f c t₂ = some (a₂, r₂) → a₁ ++ x₁ = a₂ ++ x₂ →
      a₁ = a₂ ∧ ∃ p, t₁ = p ++ r₁ ∧ t₂ = p ++ r₂ := by
  intro f
  induction f with
  | zero => intro k c t₁ t₂ a₁ a₂ r₁ r₂ x₁ x₂ h; simp [liftTN] at h
  | succ f ih =>
    intro k c t₁ t₂ a₁ a₂ r₁ r₂ x₁ x₂ h₁ h₂ hx
    cases c with
    | block l =>
      simp only [liftTN] at h₁ h₂
      split at h₁ <;> [skip; cases h₁]
      split at h₂ <;> [skip; cases h₂]
      rename_i g₁ g₂
      cases h₁; cases h₂
      have he := List.append_inj_left hx (by rw [List.length_take, List.length_take]; omega_arith)
      exact ⟨he, _, (List.take_append_drop _ _).symm, by rw [he]; exact (List.take_append_drop _ _).symm⟩
    | seq a b =>
      simp only [liftTN, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨⟨p₁, q₁⟩, e₁, ⟨p₁', q₁'⟩, e₁', g₁⟩ := h₁
      obtain ⟨⟨p₂, q₂⟩, e₂, ⟨p₂', q₂'⟩, e₂', g₂⟩ := h₂
      cases g₁; cases g₂
      rw [List.append_assoc, List.append_assoc] at hx
      obtain ⟨rfl, u, rfl, rfl⟩ := ih e₁ e₂ hx
      obtain ⟨rfl, v, rfl, rfl⟩ := ih e₁' e₂' (List.append_cancel_left hx)
      exact ⟨rfl, u ++ v, (List.append_assoc ..).symm, (List.append_assoc ..).symm⟩
    | ite c th el =>
      rcases t₁ with _ | ⟨_ | ⟨_ | _⟩, t₁⟩ <;> simp only [liftTN, Option.map_eq_some_iff, reduceCtorEq] at h₁ <;>
        rcases t₂ with _ | ⟨_ | ⟨_ | _⟩, t₂⟩ <;> simp only [liftTN, Option.map_eq_some_iff, reduceCtorEq] at h₂ <;>
        obtain ⟨⟨p₁, q₁⟩, e₁, g₁⟩ := h₁ <;> obtain ⟨⟨p₂, q₂⟩, e₂, g₂⟩ := h₂ <;> cases g₁ <;> cases g₂ <;>
        simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq, reduceCtorEq, false_and, true_and] at hx
      all_goals
        obtain ⟨rfl, u, rfl, rfl⟩ := ih e₁ e₂ hx
        exact ⟨rfl, _ :: u, rfl, rfl⟩
    | loop b c =>
      simp only [liftTN, Option.bind_eq_some_iff] at h₁ h₂
      obtain ⟨⟨p₁, q₁⟩, e₁, g₁⟩ := h₁
      obtain ⟨⟨p₂, q₂⟩, e₂, g₂⟩ := h₂
      rcases q₁ with _ | ⟨_ | ⟨_ | _⟩, q₁⟩ <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at g₁ <;>
        rcases q₂ with _ | ⟨_ | ⟨_ | _⟩, q₂⟩ <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at g₂
      · cases g₁; cases g₂
        rw [List.append_assoc, List.append_assoc] at hx
        obtain ⟨rfl, u, rfl, rfl⟩ := ih e₁ e₂ hx
        exact ⟨rfl, u ++ [.branch false], by simp, by simp⟩
      · obtain ⟨⟨p₂', q₂'⟩, e₂', g₂⟩ := g₂
        cases g₁; cases g₂
        rw [List.append_assoc, List.append_assoc] at hx
        obtain ⟨rfl, u, rfl, rfl⟩ := ih e₁ e₂ hx
        have := List.append_cancel_left hx
        simp at this
      · obtain ⟨⟨p₁', q₁'⟩, e₁', g₁⟩ := g₁
        cases g₁; cases g₂
        rw [List.append_assoc, List.append_assoc] at hx
        obtain ⟨rfl, u, rfl, rfl⟩ := ih e₁ e₂ hx
        have := List.append_cancel_left hx
        simp at this
      · obtain ⟨⟨p₁', q₁'⟩, e₁', g₁⟩ := g₁
        obtain ⟨⟨p₂', q₂'⟩, e₂', g₂⟩ := g₂
        cases g₁; cases g₂
        rw [List.append_assoc, List.append_assoc] at hx
        obtain ⟨rfl, u, rfl, rfl⟩ := ih e₁ e₂ hx
        have := List.append_cancel_left hx
        simp only [List.cons_append, List.cons.injEq, true_and] at this
        obtain ⟨rfl, v, rfl, rfl⟩ := ih e₁' e₂' this
        exact ⟨rfl, u ++ .branch true :: v, by simp, by simp⟩
    | call n b =>
      simp only [liftTN, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨⟨p₁, q₁⟩, e₁, g₁⟩ := h₁
      obtain ⟨⟨p₂, q₂⟩, e₂, g₂⟩ := h₂
      cases g₁; cases g₂
      simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at hx
      obtain ⟨rfl, u, rfl, rfl⟩ := ih e₁ e₂ hx
      exact ⟨rfl, u, rfl, rfl⟩
    | frame i b j => simp [liftTN] at h₁
    | icall i n b nx =>
      rcases nx with ⟨_ | ⟨_, _⟩⟩ | _ | _ | _ | _ | _ | _ <;>
        simp only [liftTN, Option.map_eq_some_iff, reduceCtorEq] at h₁ h₂
      obtain ⟨⟨p₁, q₁⟩, e₁, g₁⟩ := h₁
      obtain ⟨⟨p₂, q₂⟩, e₂, g₂⟩ := h₂
      cases g₁; cases g₂
      simp only [List.cons_append, List.append_assoc] at hx
      have := List.append_cancel_left hx
      simp only [List.cons.injEq, true_and] at this
      obtain ⟨rfl, u, rfl, rfl⟩ := ih e₁ e₂ this
      exact ⟨rfl, u, rfl, rfl⟩

/-- The leakage of the code determines that of its inlined form. -/
theorem LiftsN.inj {sp : Addr} {F : String → Addr} {k : Nat} {c : Prog isa} {ta t₁ t₂ : List Leak}
    (h₁ : LiftsN sp F k c ta t₁) (h₂ : LiftsN sp F k c ta t₂) : t₁ = t₂ := by
  obtain ⟨N₁, l₁⟩ := h₁
  obtain ⟨N₂, l₂⟩ := h₂
  obtain ⟨-, p, e₁, e₂⟩ := liftTN_inj (x₁ := []) (x₂ := []) (l₁ (max N₁ N₂) (by omega_arith) [])
    (l₂ (max N₁ N₂) (by omega_arith) []) rfl
  simpa using e₁.trans e₂.symm

/-! ## Contracts -/

/-- Code with the same inlined form as verified code is verified, if the
postcondition does not read the `8 d` bytes below `rsp` on return, where the
return addresses of the calls of both go, and the precondition keeps every
buffer away from them. -/
theorem Verified.recutContract {old c : Prog isa} {d : Nat} (ho : old.InlineOkN d = true) (hc : c.InlineOkN d = true)
    (he : c.inlineAll = old.inlineAll) (hD : 8 * d < 2 ^ 64) {k₀ k : Contract isa} (h : Verified target old k₀)
    (himp : k₀.Implies k) (hclear : ∀ s, k.pre s → Clear (holeN (s.gpr .rsp) d) s)
    (hpost : ∀ s b hv u, k.pre s → k₀.post s b → k.post s (b.patch (holeN (s.gpr .rsp) d) hv u))
    (hrsp : ∀ s₁ s₂, k.pre s₁ → k.pre s₂ → k.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp) : Verified target c k := by
  obtain ⟨hcor, hct, -⟩ := h
  -- The runs of both codes, from that of the first.
  have run : ∀ s, k.pre s → ∃ t₀ s₀ tb t s', Exec isa old s t₀ s₀ ∧ abiPreserved s s₀ ∧ k₀.post s s₀ ∧
      LiftsN (s.gpr .rsp) s.syms 0 old t₀ tb ∧ Exec isa c s t s' ∧
      (∃ hv u, s' = s₀.patch (holeN (s.gpr .rsp) d) hv u) ∧ LiftsN (s.gpr .rsp) s.syms 0 c t tb := by
    intro s hs
    obtain ⟨t₀, s₀, e₀, ha, hp⟩ := hcor s (himp.pre s hs)
    obtain ⟨b, hv, u, tb, hx, hs₀, -, hl₀⟩ := Exec.to_inlineAll ho hD e₀ (hclear s hs)
    rw [← he] at hx
    obtain ⟨hv', u', t, e, -, hl⟩ := Exec.of_inlineAll hc hD hx (hclear s hs)
    refine ⟨t₀, s₀, tb, t, _, e₀, ha, hp, hl₀, e, ⟨hv', u', ?_⟩, hl⟩
    rw [hs₀]
    simp only [State.patch]
    congr 1
    funext x
    simp only [overlay]
    split <;> rfl
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, himp.sat⟩
  · obtain ⟨t₀, s₀, tb, t, s', -, ha, hp, -, e, ⟨hv, u, rfl⟩, -⟩ := run s hs
    exact ⟨t, _, e, abiPreserved_patchN hD hv u ha, hpost s s₀ hv u hs hp⟩
  · obtain ⟨o₁, _, tb₁, n₁, _, f₁, -, -, l₁, g₁, -, m₁⟩ := run s₁ h₁
    obtain ⟨o₂, _, tb₂, n₂, _, f₂, -, -, l₂, g₂, -, m₂⟩ := run s₂ h₂
    obtain ⟨rfl, -⟩ := Exec.det e₁ g₁
    obtain ⟨rfl, -⟩ := Exec.det e₂ g₂
    have ht := hct _ _ _ _ _ _ (himp.pre _ h₁) (himp.pre _ h₂) (himp.pub _ _ h₁ h₂ hp) f₁ f₂
    subst ht
    have hr := hrsp s₁ s₂ h₁ h₂ hp
    rw [hr] at l₁ m₁
    have hb := (l₁.congr (slots := []) (fun _ h => absurd h List.not_mem_nil) ho).inj l₂
    subst hb
    exact (m₁.congr (slots := []) (fun _ h => absurd h List.not_mem_nil) hc).unique m₂

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {n stack : Nat}

/-- `Verified.recutContract` of a function whose arguments are all in
registers, whose postcondition reads the memory on return only within its
buffers, with stack for the return addresses of its calls, `d` deep. -/
theorem Verified.recut {old c : Prog isa} {d : Nat} (ho : old.InlineOkN (d + 1) = true)
    (hc : c.InlineOkN (d + 1) = true) (he : c.inlineAll = old.inlineAll)
    (h : Verified target old (sig.contract abi pre post wa n)) (hn : n ≤ 8 * (d + 1))
    (hD : 8 * (d + 1) < 2 ^ 64) (hk : (sig.words abi.ptrBits).length ≤ 6)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (8 * (d + 1))).pre s)
    (hl : Sig.noLists sig.params = true := by decide) :
    Verified target c (sig.contract abi pre post wa (8 * (d + 1))) := by
  refine Verified.recutContract ho hc he hD (Verified.stack_mono hn h hsat)
    ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h, hsat⟩ (fun _ h => Sig.clearN_of_pre h)
    (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  rw [post_regs hk] at hp ⊢
  refine hpost _ _ _ _ _ (regArgs_length sig s hk) (fun f hf a ha => ?_) hp
  rw [pre_regs hk hl] at hs
  obtain ⟨-, -, -, -, hres, -, -⟩ := hs
  have hbelow : holeN (s.gpr .rsp) (d + 1) ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (8 * (d + 1)) : List Region) := by
    rw [stackBelow_pos _ (by omega_arith)]; simp [holeN, below]
  exact (State.patch_mem fun hx => hres _ hbelow f hf a hx ha).symm

end

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
  {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}

/-- A postcondition that reads the memory on return only within its
function's buffers still does with a scratch buffer it ignores. -/
theorem Sig.post_withScratch
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (vs : List (BitVec 64)) (m m₁ m₂ : Mem) (r : BitVec (sig.retBits abi.ptrBits))
    (hlen : vs.length = ((sig.withScratch nm e n).words abi.ptrBits).length)
    (hb : ∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a)
    (hp : Curry.apply ((sig.withScratch nm e n).words abi.ptrBits)
      (Curry.withScratch abi.ptrBits nm e n sig.params post) vs m m₁ r) :
    Curry.apply ((sig.withScratch nm e n).words abi.ptrBits)
      (Curry.withScratch abi.ptrBits nm e n sig.params post) vs m m₂ r := by
  have hw : ((sig.withScratch nm e n).words abi.ptrBits).length = (sig.words abi.ptrBits).length + 1 := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]
  obtain ⟨vs, x, rfl⟩ : ∃ vs' x, vs = vs' ++ [x] :=
    ⟨vs.dropLast, vs.getLast (by intro hv; subst hv; simp at hlen; omega_using [hw, hlen]), (List.dropLast_concat_getLast _).symm⟩
  have hlen' : vs.length = (sig.words abi.ptrBits).length := by simpa [hw] using hlen
  have ap := fun m' => congrFun (congrFun (congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params post vs x hlen') m) m') r
  refine Eq.mpr (ap m₂) (hpost vs m m₁ m₂ r hlen' (fun b hb' => hb b ?_) (Eq.mp (ap m₁) hp))
  show b ∈ Sig.bufs (sig.params ++ [((nm, .array true e n) : String × Param)]) (vs ++ [x])
  rw [Sig.bufs_append_array abi.ptrBits nm e n x sig.params vs hlen']
  exact List.mem_append_left _ hb'

/-- `Verified.recut` of a function whose last argument is a scratch buffer
(`Sig.scratchContract`), which its postcondition ignores. -/
theorem Verified.recutScratch {old c : Prog isa} {d : Nat} (ho : old.InlineOkN (d + 1) = true)
    (hc : c.InlineOkN (d + 1) = true) (he : c.inlineAll = old.inlineAll)
    (h : Verified target old (Sig.scratchContract abi sig nm e n pre post wa stack)) (hn : stack ≤ 8 * (d + 1))
    (hD : 8 * (d + 1) < 2 ^ 64) (hk : (sig.words abi.ptrBits).length < 6)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (Sig.scratchContract abi sig nm e n pre post wa (8 * (d + 1))).pre s)
    (hl : Sig.noLists (sig.withScratch nm e n).params = true := by decide) :
    Verified target c (Sig.scratchContract abi sig nm e n pre post wa (8 * (d + 1))) := by
  have hw : ((sig.withScratch nm e n).words abi.ptrBits).length = (sig.words abi.ptrBits).length + 1 := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]
  exact Verified.recut (sig := sig.withScratch nm e n) ho hc he h hn hD (by omega_using [hk, hw])
    (Sig.post_withScratch hpost) hsat hl

open VG.Impl.StackScratch.X86_64 in
/-- `Verified.stackScratch` of code with the same inlined form as the
verified code `old`, with calls at most `d + 1` deep. -/
theorem Verified.stackScratchRecut {old c : Prog isa} {d bytes : Nat}
    (ho : old.InlineOkN (d + 1) = true) (hc : c.InlineOkN (d + 1) = true) (he : c.inlineAll = old.inlineAll)
    (h : Verified target old (Sig.scratchContract abi sig nm e n pre post wa stack)) (hn : stack ≤ 8 * (d + 1))
    (hk : (sig.words abi.ptrBits).length < 6)
    (hb : 0 < bytes ∧ bytes < 4096 ∧ bytes % 8 = 0 ∧ 8 + n * e.size ≤ bytes)
    (hst : 8 * (d + 1) + bytes + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 8 * (d + 1))
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (8 * (d + 1) + bytes)).pre s)
    (hl : Sig.noLists sig.params = true := by decide)
    (hl' : Sig.noLists (sig.withScratch nm e n).params = true := by decide) :
    Verified target (withStackScratch bytes (argRegs.getD (sig.words abi.ptrBits).length .rax) c)
      (sig.contract abi pre post wa (8 * (d + 1) + bytes)) :=
  Verified.stackScratch (Verified.recutScratch ho hc he h hn (by omega_arith) hk hpost
    (hsat.elim fun s hs => ⟨_, narrow_pre hk hb hst hs hl⟩) hl') hk hb hst hsp hd hpost hsat hl

open VG.Impl.StackScratch.X86_64 in
/-- `Verified.stackScratchWiped` of code with the same inlined form as the
verified code: its stack is the frame and the return addresses of its calls,
`d + 1` deep. -/
theorem Verified.stackScratchWipedRecut {old c : Prog isa} {d bytes words : Nat}
    (ho : old.InlineOkN (d + 1) = true) (hc : c.InlineOkN (d + 1) = true) (he : c.inlineAll = old.inlineAll)
    (h : Verified target old (Sig.scratchContract abi sig nm e n pre post wa stack)) (hn : stack ≤ 8 * (d + 1))
    (hk : (sig.words abi.ptrBits).length < 6)
    (hb : 0 < bytes ∧ bytes < 4096 ∧ bytes % 8 = 0 ∧ 8 + n * e.size ≤ bytes)
    (hst : 8 * (d + 1) + bytes + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 8 * (d + 1))
    (hw : 8 * words ≤ n * e.size)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (8 * (d + 1) + bytes)).pre s)
    (hl : Sig.noLists sig.params = true := by decide)
    (hl' : Sig.noLists (sig.withScratch nm e n).params = true := by decide) :
    Verified target (withStackScratchWiped bytes (argRegs.getD (sig.words abi.ptrBits).length .rax) words c)
      (sig.contract abi pre post wa (8 * (d + 1) + bytes)) :=
  Verified.stackScratchWiped (Verified.recutScratch ho hc he h hn (by omega_arith) hk hpost
    (hsat.elim fun s hs => ⟨_, narrow_pre hk hb hst hs hl⟩) hl') hk hb hst hsp hd hw hpost hsat hl

end

/-! ## Functions that read tables -/

section
variable {sig : Sig} {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool} {n stack : Nat}

/-- A contract with more stack asks more. -/
theorem Sig.pre_consts_mono (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    {n' : Nat} (hn : n ≤ n') (hlt : n' < 2 ^ 64) {s : State} (h : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa n').pre s) :
    (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa n).pre s := by
  have hres : ∀ x : Region, (∀ r ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) n' : List Region), x.Disjoint r) →
      ∀ r ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) n : List Region), x.Disjoint r := by
    intro x hx r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hx _ List.mem_cons_self
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp [stackBelow] at hr
      · rw [stackBelow_pos _ h0, List.mem_singleton] at hr; subst hr
        refine (hx _ (List.mem_cons_of_mem _ ?_)).sub_right (below_sub hn hlt)
        rw [stackBelow_pos _ (by omega_arith)]; exact List.mem_singleton_self _
  obtain ⟨h, hd, hh, ht, hal⟩ := pre_consts.mp h
  obtain ⟨hwf, hrd, hwr, hpw, hrs, hb, hp⟩ := (pre_regs hk hl).mp h
  refine pre_consts.mpr ⟨(pre_regs hk hl).mpr ⟨?_, hrd, hwr, hpw, fun r hr a ha => ?_, hb, hp⟩, hd, hh,
    fun t ht' => ⟨(ht t ht').1, (ht t ht').2.1, hres t (ht t ht').2.2⟩, hal⟩
  · rcases hwf with h | h <;> omega_arith
  · exact (hres a.1 (fun r hr => (hrs r hr a ha).symm) r hr).symm

/-- `Verified.recut` of a function that reads the tables `c₀ :: cs`. -/
theorem Verified.recutC {old c : Prog isa} {d : Nat} (ho : old.InlineOkN (d + 1) = true)
    (hc : c.InlineOkN (d + 1) = true) (he : c.inlineAll = old.inlineAll)
    (h : Verified target old (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa n)) (hn : n ≤ 8 * (d + 1))
    (hD : 8 * (d + 1) < 2 ^ 64) (hk : (sig.words abi.ptrBits).length ≤ 6)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (8 * (d + 1))).pre s)
    (hl : Sig.noLists sig.params = true := by decide) :
    Verified target c (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (8 * (d + 1))) := by
  refine Verified.recutContract ho hc he hD h
    ⟨fun _ h => Sig.pre_consts_mono hk hl hn hD h, fun _ _ _ h => h, fun _ _ _ _ h => h, hsat⟩
    (fun _ h => Sig.clearN_of_pre_consts h)
    (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1)
  replace hp := (post_regs hk).mp (post_consts.mp hp)
  refine post_consts.mpr ((post_regs hk).mpr ?_)
  refine hpost _ _ _ _ _ (regArgs_length sig s hk) (fun f hf a ha => ?_) hp
  obtain ⟨-, -, -, -, hres, -, -⟩ := (pre_regs hk hl).mp (pre_consts.mp hs).1
  have hbelow : holeN (s.gpr .rsp) (d + 1) ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (8 * (d + 1)) : List Region) := by
    rw [stackBelow_pos _ (by omega_arith)]; simp [holeN, below]
  exact (State.patch_mem fun hx => hres _ hbelow f hf a hx ha).symm

end

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat} {c₀ : String × List (BitVec 64)}
  {cs : List (String × List (BitVec 64))} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
  {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}

open VG.Impl.StackScratch.X86_64 in
/-- `Verified.stackScratchWipedRecut` of a function that reads the tables
`c₀ :: cs`. -/
theorem Verified.stackScratchWipedRecutC {old c : Prog isa} {d bytes words : Nat}
    (ho : old.InlineOkN (d + 1) = true) (hc : c.InlineOkN (d + 1) = true) (he : c.inlineAll = old.inlineAll)
    (h : Verified target old (Sig.scratchContract (abi.withConsts (c₀ :: cs)) sig nm e n pre post wa stack))
    (hn : stack ≤ 8 * (d + 1)) (hk : (sig.words abi.ptrBits).length < 6)
    (hb : 0 < bytes ∧ bytes < 4096 ∧ bytes % 8 = 0 ∧ 8 + n * e.size ≤ bytes)
    (hst : 8 * (d + 1) + bytes + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 8 * (d + 1))
    (hw : 8 * words ≤ n * e.size)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (8 * (d + 1) + bytes)).pre s)
    (hl : Sig.noLists sig.params = true := by decide)
    (hl' : Sig.noLists (sig.withScratch nm e n).params = true := by decide) :
    Verified target (withStackScratchWiped bytes (argRegs.getD (sig.words abi.ptrBits).length .rax) words c)
      (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (8 * (d + 1) + bytes)) := by
  have hw' : ((sig.withScratch nm e n).words abi.ptrBits).length = (sig.words abi.ptrBits).length + 1 := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]
  exact Verified.stackScratchWipedC (Verified.recutC (sig := sig.withScratch nm e n) ho hc he h hn (by omega_arith)
    (by omega_using [hk, hw']) (Sig.post_withScratch hpost)
    (hsat.elim fun s hs => ⟨_, narrowK_pre hk hb hst hs hl⟩) hl') hk hb hst hsp hd hw hpost hsat hl

end

/-! ## Functions with stack arguments -/

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- `Verified.recut` of a function with at least six argument words, at the
stack `old` is verified for, which holds the return addresses. -/
theorem Verified.recutArgs {old c : Prog isa} {d : Nat} (ho : old.InlineOkN (d + 1) = true)
    (hc : c.InlineOkN (d + 1) = true) (he : c.inlineAll = old.inlineAll)
    (h : Verified target old (sig.contract abi pre post wa (8 * (d + 1)) leak))
    (hD : 8 * (d + 1) < 2 ^ 64) (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    Verified target c (sig.contract abi pre post wa (8 * (d + 1)) leak) := by
  refine Verified.recutContract ho hc he hD h
    ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h, h.2.2⟩ (fun _ h => Sig.clearN_of_pre h)
    (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  rw [post_args hk] at hp ⊢
  refine hpost _ _ _ _ _ (allArgs_length sig s hk) ((pre_args hk).mp hs).2.2.2.2.2.2 (fun f hf a ha => ?_) hp
  obtain ⟨-, -, -, -, hres, -, -⟩ := (pre_args hk).mp hs
  have hbelow : holeN (s.gpr .rsp) (d + 1) ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (8 * (d + 1)) : List Region) := by
    rw [stackBelow_pos _ (by omega_arith)]; simp [holeN, below]
  exact (State.patch_mem fun hx => hres _ hbelow f
    (List.mem_append_left _ (List.mem_append_left _ hf)) a hx ha).symm

end

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
  {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- `Verified.recutArgs` of a function whose last argument is a scratch buffer
(`Sig.scratchContract`), which its postcondition ignores. -/
theorem Verified.recutArgsScratch {old c : Prog isa} {d : Nat} (ho : old.InlineOkN (d + 1) = true)
    (hc : c.InlineOkN (d + 1) = true) (he : c.inlineAll = old.inlineAll)
    (h : Verified target old (Sig.scratchContract abi sig nm e n pre post wa (8 * (d + 1)) leak))
    (hD : 8 * (d + 1) < 2 ^ 64) (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    Verified target c (Sig.scratchContract abi sig nm e n pre post wa (8 * (d + 1)) leak) := by
  have hw : ((sig.withScratch nm e n).words abi.ptrBits).length = (sig.words abi.ptrBits).length + 1 := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]
  refine Verified.recutArgs (sig := sig.withScratch nm e n) ho hc he h hD (by omega_using [hk, hw])
    (fun vs m m₁ m₂ r hlen hp => ?_)
  obtain ⟨vs, x, rfl⟩ : ∃ vs' x, vs = vs' ++ [x] :=
    ⟨vs.dropLast, vs.getLast (by intro hv; subst hv; simp at hlen; omega_using [hw, hlen]), (List.dropLast_concat_getLast _).symm⟩
  have hlen' : vs.length = (sig.words abi.ptrBits).length := by simpa [hw] using hlen
  have hp' := Eq.mp (congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params pre vs x hlen') m) hp
  have ap := fun m' => congrFun (congrFun (congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params post vs x hlen') m) m') r
  refine fun hb h => Eq.mpr (ap m₂) (hpost vs m m₁ m₂ r hlen' hp' (fun b hb' => hb b ?_) (Eq.mp (ap m₁) h))
  show b ∈ Sig.bufs (sig.params ++ [((nm, .array true e n) : String × Param)]) (vs ++ [x])
  rw [Sig.bufs_append_array abi.ptrBits nm e n x sig.params vs hlen']
  exact List.mem_append_left _ hb'

end

end VG.X86_64
