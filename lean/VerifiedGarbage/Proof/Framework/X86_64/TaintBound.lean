module

public import VerifiedGarbage.Proof.Framework.X86_64.ResidueTaintSound
public import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
import VerifiedGarbage.Proof.Framework.X86_64.Syms
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueTaintSound
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintSym

/-!
# x86-64 taint tracking with bounds kept in memory

`rbound L` is the residue analysis (`rtaint`: upper bounds of registers,
indexed stores bounded by them, public bytes kept across calls), with the
addresses of the statics of `L` public (as `taintSym L`), and with the bounds
of the values in 8-byte slots of the writable regions (`vb`): a 64-bit store
of a register with a known bound to a known slot keeps that bound there, and a
64-bit load from the slot gives the register the bound again. So an offset
that a caller passes in a register, that a callee keeps in a slot and reloads
to store through, still bounds where those stores reach. A store that may
reach a slot drops its bound; so does any write of memory the analysis cannot
place. It analyses no frames.
-/

@[expose] public section

namespace VG.X86_64.RTaint

open VG.X86_64 VG.X86_64.Taint

/-- `(i, d, B)`: the 8 bytes at offset `d` of region `i` hold a value at most `B`. -/
abbrev VB := List (Nat × Nat × Nat)

/-- The bounds left after a store to `[lo, hi)` of region `ri`. -/
def vbKill (vb : VB) (ri lo hi : Nat) : VB := vb.filter fun e => e.1 != ri || e.2.1 + 8 ≤ lo || hi ≤ e.2.1

/-- The bounds after instruction `i`, from taint `τ` before it. -/
def vbAfter (τ : FT) (vb : VB) (i : Instr) : VB :=
  match i with
  | .store m r =>
    match addrOf τ.t m, ubOf τ.ub r with
    | some (ri, d), some B => if d + 8 ≤ τ.t.lens.getD ri 0 then (ri, d, B) :: vbKill vb ri d (d + 8) else []
    | _, _ => match storeRange τ m 8 with | some (ri, lo, hi) => vbKill vb ri lo hi | none => []
  | _ =>
    match storeW i with
    | some (m, w) => match storeRange τ m w with | some (ri, lo, hi) => vbKill vb ri lo hi | none => []
    | none => if writesMem i then [] else vb

/-- `τ'` with the bound `B` of `d`. -/
def ubAdd (τ' : FT) (d : Reg) (B : Nat) : FT := { τ' with ub := (d, B) :: τ'.ub.filter (·.1 != d) }

/-- `τ'` after `i`, with the bound a load from a slot of `vb` gives. -/
def vbLoad (τ : FT) (vb : VB) (i : Instr) (τ' : FT) : FT :=
  match i with
  | .mov d (.mem m) =>
    match addrOf τ.t m with
    | some (ri, o) =>
      match vb.find? (fun e => e.1 == ri && e.2.1 == o) with
      | some e => ubAdd τ' d e.2.2
      | none => τ'
    | none => τ'
  | _ => τ'

/-- What `vb` says of a state. -/
def VbOk (τ : FT) (vb : VB) (s : State) : Prop :=
  ∀ e ∈ vb, e.2.1 + 8 ≤ τ.t.lens.getD e.1 0 ∧ (s.mem.readW (byteAddr s e.1 e.2.1) 64).toNat ≤ e.2.2

theorem vbOk_nil (τ : FT) (s : State) : VbOk τ [] s := fun _ h => absurd h List.not_mem_nil

theorem VbOk.sub {τ σ : FT} {vb vb' : VB} {s : State} (h : VbOk σ vb' s) (hl : τ.t.lens = σ.t.lens)
    (hs : ∀ e ∈ vb, e ∈ vb') : VbOk τ vb s := fun e he => by rw [hl]; exact h e (hs e he)

theorem vbKill_mem {vb : VB} {ri lo hi : Nat} {e : Nat × Nat × Nat} (h : e ∈ vbKill vb ri lo hi) :
    e ∈ vb ∧ (e.1 ≠ ri ∨ e.2.1 + 8 ≤ lo ∨ hi ≤ e.2.1) := by
  simp only [vbKill, List.mem_filter, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  exact ⟨h.1, by rcases h.2 with (h | h) | h <;> simp_all⟩

/-- The bounds of `vb` after a change of memory outside the writable regions. -/
theorem vb_out {τ : FT} {vb : VB} {s s' : State} (hw : Wf τ.t s) (h : VbOk τ vb s) (hwr : s'.wr = s.wr)
    (hm : ∀ y, (∃ r ∈ s.wr, r.Contains y 1) → s'.mem y = s.mem y) : VbOk τ vb s' := by
  intro e he
  obtain ⟨hf, hb⟩ := h e he
  refine ⟨hf, ?_⟩
  have hba : byteAddr s' e.1 e.2.1 = byteAddr s e.1 e.2.1 := by simp only [byteAddr, region, hwr]
  rw [hba]
  rw [Mem.readW_congr (m' := s.mem) fun k hk => ?_]
  · exact hb
  · simp only [Nat.reduceDiv] at hk
    rw [byteAddr_add]
    have hb' := byte_in (i := e.1) (k := e.2.1 + k) hw (by omega_using [hf, hk])
    exact hm _ ⟨_, hb'.1, hb'.2⟩

/-- The bounds after an instruction, from those before it. -/
theorem vb_step {τ : FT} {vb : VB} {i : Instr} {s s' : State} (hw : Wf τ.t s) (o : One τ s) (h : VbOk τ vb s)
    (e : exec i s = some s') : VbOk τ (vbAfter τ vb i) s' := by
  have hwr := (exec_frame e).1
  have hba : ∀ j k, byteAddr s' j k = byteAddr s j k := fun j k => by simp only [byteAddr, region, hwr]
  -- A store bounded by `storeRange` keeps the bounds it does not reach.
  have keep : ∀ {m : MemOp} {w ri lo hi : Nat}, storeW i = some (m, w) → storeRange τ m w = some (ri, lo, hi) →
      VbOk τ (vbKill vb ri lo hi) s' := fun hsw hr q hq => by
    obtain ⟨hq, hsep⟩ := vbKill_mem hq
    obtain ⟨hf, hb⟩ := h q hq
    refine ⟨hf, ?_⟩
    rw [hba, mb_keep (q := (q.1, q.2.1, 0, 0)) hw o hsw hr e hf hsep]
    exact hb
  unfold vbAfter
  split
  · rename_i m r
    have hsw : storeW (.store m r) = some (m, 8) := rfl
    split
    · rename_i ri d B hm hB
      split
      · rename_i hfit
        have hr : storeRange τ m 8 = some (ri, d, d + 8) := by simp only [storeRange, hm, hfit, ↓reduceIte]
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨hfit, ?_⟩
          have hs' := exec_store_eq e
          rw [hba, hs', ← ea_of_addrOf hw hm]
          show ((s.mem.writeW (s.ea m) ((s.gpr r).setWidth 64)).readW (s.ea m) 64).toNat ≤ B
          rw [Mem.readW_writeW_self64, BitVec.setWidth_eq]
          exact o.ub _ (ubOf_some hB)
        · exact keep hsw hr q hq
      · exact vbOk_nil _ _
    · split
      · rename_i ri lo hi hr
        exact keep hsw hr
      · exact vbOk_nil _ _
  · split
    · rename_i m w hsw
      split
      · rename_i ri lo hi hr
        exact keep hsw hr
      · exact vbOk_nil _ _
    · rename_i hsw
      split
      · exact vbOk_nil _ _
      · rename_i hwm
        have hm := exec_mem (by simpa using hwm) e
        intro q hq
        obtain ⟨hf, hb⟩ := h q hq
        exact ⟨hf, by rw [hba, hm]; exact hb⟩

/-- The bound a load from a slot of `vb` gives. -/
theorem vb_load {τ τ' : FT} {vb : VB} {i : Instr} {s₁ s₂ s₁' s₂' : State} (hok : τ.ok = true)
    (ha : Agree τ s₁ s₂) (h₁ : VbOk τ vb s₁) (h₂ : VbOk τ vb s₂) (ha' : Agree τ' s₁' s₂')
    (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') : Agree (vbLoad τ vb i τ') s₁' s₂' := by
  unfold vbLoad
  split
  · rename_i d m
    split
    · rename_i ri o hm
      split
      · rename_i q hq
        obtain ⟨hqm, hq1, hq2⟩ := find_mb (l := vb.map fun e => (e.1, e.2.1, e.2.2, 0)) (q := (q.1, q.2.1, q.2.2, 0))
          (by rw [List.find?_map]; simp only [Function.comp_def]; rw [hq]; rfl)
        have hqv : q ∈ vb := by
          obtain ⟨q', hq', he⟩ := List.mem_map.1 hqm
          simp only [Prod.mk.injEq] at he
          obtain ⟨a, b, c, -⟩ := he
          have : q' = q := by ext <;> simp_all
          exact this ▸ hq'
        intro hok'
        have inv := ha hok
        have inv' := ha' hok'
        have bound : ∀ {s s' : State}, Wf τ.t s → VbOk τ vb s → exec (.mov d (.mem m)) s = some s' →
            (s'.gpr d).toNat ≤ q.2.2 := fun hw hv e => by
          obtain ⟨hg, -⟩ := exec_mov_mem e
          rw [hg, ea_of_addrOf hw hm]
          have := (hv q hqv).2
          simp only at hq1 hq2
          rw [← hq1, ← hq2]; exact this
        have one : ∀ {s s' : State}, One τ' s' → Wf τ.t s → VbOk τ vb s → exec (.mov d (.mem m)) s = some s' →
            One (ubAdd τ' d q.2.2) s' := fun o hw hv e =>
          ⟨fun p hp => by
            rcases List.mem_cons.1 hp with rfl | hp
            · exact bound hw hv e
            · exact o.ub p (List.mem_filter.1 hp).1, o.fl, o.mb, o.sp⟩
        exact { inv' with one₁ := one inv'.one₁ inv.base.wf₁ h₁ e₁, one₂ := one inv'.one₂ inv.base.wf₂ h₂ e₂ }
      · exact ha'
    · exact ha'
  · exact ha'

/-- `rtaint`'s step, with the address of a static of `L` public. -/
theorem stepSym_sound {L : List String} {τ τ' : FT} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : Agree τ s₁ s₂)
    (hsy : ∀ n ∈ L, s₁.syms n = s₂.syms n) (hs : rtaint.step τ (i.symMov L) = some τ')
    (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') : addrs i s₁ = addrs i s₂ ∧ Agree τ' s₁' s₂' := by
  by_cases hl : ∃ d n, i = .leaSym d n ∧ n ∈ L
  · obtain ⟨d, n, rfl, hn⟩ := hl
    simp only [Instr.symMov, hn, ↓reduceIte] at hs
    have hv := hsy n hn
    have f₁ : exec (.movImm64 d (s₁.syms n)) s₁ = some s₁' := e₁
    have f₂ : exec (.movImm64 d (s₁.syms n)) s₂ = some s₂' := by rw [hv]; exact e₂
    have hs' : rtaint.step τ (.movImm64 d (s₁.syms n)) = some τ' := hs
    exact ⟨rfl, (rtaint.step_sound ha hs' f₁ f₂).2⟩
  · have e : i.symMov L = i := by
      cases i <;> simp only [Instr.symMov]
      rename_i d n
      exact ite_eq_right_of_eq_false _ _ (eq_false fun hn => hl ⟨d, n, rfl, hn⟩)
    rw [e] at hs
    exact rtaint.step_sound ha hs e₁ e₂

/-- The step: `rtaint`'s on `i.symMov L`, the bound of a load from a slot, and the slots' bounds after it. -/
def stepB (L : List String) (τ : FT × VB) (i : Instr) : Option (FT × VB) :=
  (stepF τ.1 (i.symMov L)).map fun τ' =>
    if τ.1.ok && τ'.ok && τ'.t.lens == τ.1.t.lens then (vbLoad τ.1 τ.2 i τ', vbAfter τ.1 τ.2 i) else (τ', [])

/-- What two runs agree on: `rtaint`'s, the statics of `L`, and what `vb` says of each. -/
def AgreeB (L : List String) (τ : FT × VB) (s₁ s₂ : State) : Prop :=
  Agree τ.1 s₁ s₂ ∧ (∀ n ∈ L, s₁.syms n = s₂.syms n) ∧ VbOk τ.1 τ.2 s₁ ∧ VbOk τ.1 τ.2 s₂

theorem stepB_sound {L : List String} {τ τ' : FT × VB} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : AgreeB L τ s₁ s₂)
    (hs : stepB L τ i = some τ') (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    addrs i s₁ = addrs i s₂ ∧ AgreeB L τ' s₁' s₂' := by
  unfold stepB at hs
  cases h : stepF τ.1 (i.symMov L) with
  | none => rw [h] at hs; cases hs
  | some t =>
    rw [h, Option.map_some] at hs
    obtain rfl := Option.some.inj hs
    have hst : rtaint.step τ.1 (i.symMov L) = some t := h
    obtain ⟨hA, hB⟩ := stepSym_sound ha.1 ha.2.1 hst e₁ e₂
    have hsy : ∀ n ∈ L, s₁'.syms n = s₂'.syms n := fun n hn => by
      rw [exec_syms e₁, exec_syms e₂]; exact ha.2.1 n hn
    refine ⟨hA, ?_⟩
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hok, -⟩, hl⟩ := hc
      have inv := ha.1 hok
      refine ⟨vb_load hok ha.1 ha.2.2.1 ha.2.2.2 hB e₁ e₂, hsy, ?_, ?_⟩
      · have := vb_step inv.base.wf₁ inv.one₁ ha.2.2.1 e₁
        exact this.sub (by unfold vbLoad; split <;> (try split) <;> (try split) <;> simp only [ubAdd, hl]) (fun _ h => h)
      · have := vb_step inv.base.wf₂ inv.one₂ ha.2.2.2 e₂
        exact this.sub (by unfold vbLoad; split <;> (try split) <;> (try split) <;> simp only [ubAdd, hl]) (fun _ h => h)
    · exact ⟨hB, hsy, vbOk_nil _ _, vbOk_nil _ _⟩

/-! ### The step the kernel evaluates

`stepB` gives terms still to be evaluated (`vbLoad …`, `vbAfter …`), so the kernel never met the same taint
twice, and it matches on the instruction up to five times. `stepBK` is the same function with one match, its
cases closed (`memFnK`), and with a taint that is evaluated and whose bounds are the terms they were where the
instruction does not change them: see "An analysis the kernel finds again" in the `proof-performance` skill. -/

/-- What an instruction does to the slots' bounds. -/
inductive MemDo where
  | keep
  | load (d : Reg) (m : MemOp)
  | store (m : MemOp) (r : Reg)
  | write (m : MemOp) (w : Nat)
  | lose

def memFn (i : Instr) : MemDo :=
  match i with
  | .mov d (.mem m) => .load d m
  | .store m r => .store m r
  | .kStore .. | .kStore8 .. | .evMaskStore8 .. => .lose
  | i => match storeW i with
    | some (m, w) => .write m w
    | none => .keep

/-- `memFn`, with its cases closed (`inline_match%`). -/
def memFnK : Instr → MemDo := inline_match% memFn storeW

/-- `k n`, with `n` evaluated to a numeral (`RegSet.force`). -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α := Nat.casesOn (motive := fun _ => α) (Nat.succ n) (k n) k

/-- `k vb`, with `vb` evaluated. -/
def forceVB {α : Type} : VB → (VB → α) → α
  | [], k => k []
  | (i, d, B) :: l, k => forceNat i fun i => forceNat d fun d => forceNat B fun B => forceVB l fun l => k ((i, d, B) :: l)

theorem forceVB_eq {α : Type} (vb : VB) (k : VB → α) : forceVB vb k = k vb := by
  induction vb generalizing k with
  | nil => rfl
  | cons e l ih => exact ih _

/-- `vbKill`, giving `vb` itself where the store reaches none of its slots. -/
def vbKillK (vb : VB) (ri lo hi : Nat) : VB :=
  bif vb.all fun e => e.1 != ri || e.2.1 + 8 ≤ lo || hi ≤ e.2.1 then vb else vbKill vb ri lo hi

theorem vbKillK_eq (vb : VB) (ri lo hi : Nat) : vbKillK vb ri lo hi = vbKill vb ri lo hi := by
  unfold vbKillK
  cases h : vb.all fun e => e.1 != ri || e.2.1 + 8 ≤ lo || hi ≤ e.2.1
  · rfl
  · exact (List.filter_eq_self.2 (List.all_eq_true.1 h)).symm

/-- The bounds after a store of `w` bytes at `m`. -/
def vbWrite (τ : FT) (vb : VB) (m : MemOp) (w : Nat) : VB :=
  match storeRange τ m w with | some (ri, lo, hi) => vbKillK vb ri lo hi | none => []

/-- The bounds after a store of the register `r` at `m`. -/
def vbStore (τ : FT) (vb : VB) (m : MemOp) (r : Reg) : VB :=
  match addrOf τ.t m, ubOf τ.ub r with
  | some (ri, d), some B => if d + 8 ≤ τ.t.lens.getD ri 0 then (ri, d, B) :: vbKillK vb ri d (d + 8) else []
  | _, _ => vbWrite τ vb m 8

/-- `k (ubAdd τ d B)`, evaluated. -/
def ubAddK {α : Type} (τ : FT) (d : Reg) (B : Nat) (k : FT → α) : α :=
  match τ with
  | ⟨ok, t, nfr, depth, room, sec, ras, ub, fl, mb, fw, an, sa, sp, pb⟩ =>
    forceList (ub.filter (·.1 != d)) fun ub =>
      k ⟨ok, t, nfr, depth, room, sec, ras, (d, B) :: ub, fl, mb, fw, an, sa, sp, pb⟩

/-- `stepB`, for the kernel (`stepBK_eq`). -/
def stepBK (L : List String) (τ : FT × VB) (i : Instr) : Option (FT × VB) :=
  match τ with
  | (t, vb) =>
    match stepF t (i.symMov L) with
    | none => none
    | some t' =>
      bif t.ok && t'.ok && t'.t.lens == t.t.lens then
        match memFnK i with
        | .keep => some (t', vb)
        | .load d m =>
          match addrOf t.t m with
          | some (ri, o) =>
            match vb.find? (fun e => e.1 == ri && e.2.1 == o) with
            | some e => ubAddK t' d e.2.2 fun t' => some (t', vb)
            | none => some (t', vb)
          | none => some (t', vb)
        | .store m r => forceVB (vbStore t vb m r) fun vb => some (t', vb)
        | .write m w => forceVB (vbWrite t vb m w) fun vb => some (t', vb)
        | .lose => some (t', [])
      else some (t', [])

theorem ubAddK_eq {α : Type} (τ : FT) (d : Reg) (B : Nat) (k : FT → α) : ubAddK τ d B k = k (ubAdd τ d B) := by
  obtain ⟨ok, t, nfr, depth, room, sec, ras, ub, fl, mb, fw, an, sa, sp, pb⟩ := τ
  unfold ubAddK ubAdd forceList
  dsimp only
  cases ub.filter (·.1 != d) <;> rfl

theorem memFnK_eq (i : Instr) : memFnK i = memFn i := by
  cases i <;> first | rfl | (rename_i a; cases a <;> rfl) | (rename_i a _; cases a <;> rfl) | (rename_i a _ _; cases a <;> rfl)

theorem vbWrite_eq (τ : FT) (vb : VB) (m : MemOp) (w : Nat) : vbWrite τ vb m w =
    match storeRange τ m w with | some (ri, lo, hi) => vbKill vb ri lo hi | none => [] := by
  unfold vbWrite; simp only [vbKillK_eq]

/-- What `vbAfter` and `vbLoad` do, by `memFn`. -/
theorem stepB_mem (τ τ' : FT) (vb : VB) (i : Instr) : (vbLoad τ vb i τ', vbAfter τ vb i) =
    match memFn i with
    | .keep => (τ', vb)
    | .load d m =>
      match addrOf τ.t m with
      | some (ri, o) =>
        match vb.find? (fun e => e.1 == ri && e.2.1 == o) with
        | some e => (ubAdd τ' d e.2.2, vb)
        | none => (τ', vb)
      | none => (τ', vb)
    | .store m r => (τ', vbStore τ vb m r)
    | .write m w => (τ', vbWrite τ vb m w)
    | .lose => (τ', []) := by
  cases i with
  | mov d src =>
    cases src with
    | mem m =>
      show (vbLoad τ vb (.mov d (.mem m)) τ', vb) = _
      dsimp only [vbLoad, memFn]
      cases addrOf τ.t m with
      | none => rfl
      | some p =>
        dsimp only
        cases vb.find? (fun e => e.1 == p.1 && e.2.1 == p.2) <;> rfl
    | _ => rfl
  | store m r => simp only [memFn, vbLoad, vbAfter, vbStore, vbWrite_eq, vbKillK_eq]
  | vmovdquStore l m x => cases l <;> first | rfl | exact congrArg (Prod.mk τ') (vbWrite_eq τ vb m _).symm
  | _ => first | rfl | exact congrArg (Prod.mk τ') (vbWrite_eq τ vb _ _).symm

theorem stepBK_eq : stepBK = stepB := by
  funext L ⟨t, vb⟩ i
  unfold stepBK stepB
  dsimp only
  cases stepF t (i.symMov L) with
  | none => rfl
  | some t' =>
    simp only [Option.map_some, stepB_mem, memFnK_eq, forceVB_eq, ubAddK_eq]
    cases h : t.ok && t'.ok && t'.t.lens == t.t.lens
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.cond_true, ↓reduceIte]
      cases memFn i <;> try rfl
      dsimp only
      split
      · split <;> rfl
      · rfl

/-- The call: `rtaint`'s, the bounds kept (the return address is outside the writable regions). -/
def callB (τ : FT × VB) : Option (FT × VB) := (callF τ.1).map (·, τ.2)

theorem callB_sound {L : List String} {τ τ' : FT × VB} {s₁ s₂ s₁' s₂' : State} (ha : AgreeB L τ s₁ s₂)
    (hs : callB τ = some τ') (e₁ : isa.call s₁ = some s₁') (e₂ : isa.call s₂ = some s₂') :
    isa.callAddrs s₁ = isa.callAddrs s₂ ∧ AgreeB L τ' s₁' s₂' := by
  unfold callB at hs
  cases h : callF τ.1 with
  | none => rw [h] at hs; cases hs
  | some t =>
    rw [h, Option.map_some] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨hA, hB⟩ := call_sound ha.1 h e₁ e₂
    have hsy : ∀ n ∈ L, s₁'.syms n = s₂'.syms n := fun n hn => by
      simp only [isa, call, Option.some.injEq] at e₁ e₂
      subst e₁ e₂; exact ha.2.1 n hn
    unfold callF at h
    split at h <;> [rename_i hc; cases h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hok, h8⟩ := hc
    obtain rfl := Option.some.inj h
    have inv := ha.1 hok
    have c₁ := callFx e₁
    have c₂ := callFx e₂
    have hfree := below_free' inv (n := 8) h8
    have out : ∀ {s s' : State}, CallFx s s' → s.gpr .rsp = s₁.gpr .rsp → s.wr = s₁.wr →
        ∀ y, (∃ r ∈ s.wr, r.Contains y 1) → s'.mem y = s.mem y := fun c hsp hwr y ⟨r, hr, hc⟩ => by
      rw [c.mem]
      refine writeW_out ?_
      rw [hsp]
      exact fun hy => hfree y hy r (hwr ▸ hr) hc
    refine ⟨hA, hB, hsy, ?_, ?_⟩
    · exact vb_out (τ := τ.1) inv.base.wf₁ ha.2.2.1 c₁.wr (out c₁ rfl rfl)
    · exact vb_out (τ := τ.1) inv.base.wf₂ ha.2.2.2 c₂.wr (out c₂ inv.rsp.symm inv.wr.symm)

/-- The return: `rtaint`'s, the bounds kept (a return writes no memory). -/
def retB (τ : FT × VB) : Option (FT × VB) := (retF τ.1).map (·, τ.2)

theorem retB_sound {L : List String} {τ τ' : FT × VB} {a₁ a₂ b₁ b₂ c₁ c₂ : State} (ha : AgreeB L τ b₁ b₂)
    (hs : retB τ = some τ') (e₁ : isa.ret a₁ b₁ = some c₁) (e₂ : isa.ret a₂ b₂ = some c₂) :
    isa.retAddrs b₁ = isa.retAddrs b₂ ∧ AgreeB L τ' c₁ c₂ := by
  unfold retB at hs
  cases h : retF τ.1 with
  | none => rw [h] at hs; cases hs
  | some t =>
    rw [h, Option.map_some] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨hA, hB⟩ := ret_sound ha.1 h e₁ e₂
    have hl : t.t.lens = τ.1.t.lens := by
      unfold retF at h; split at h <;> [skip; cases h]; obtain rfl := Option.some.inj h; rfl
    simp only [isa, ret] at e₁ e₂
    split at e₁ <;> [skip; cases e₁]
    split at e₂ <;> [skip; cases e₂]
    cases e₁; cases e₂
    have keep : ∀ {b : State}, VbOk τ.1 τ.2 b → VbOk t τ.2 (b.setReg .rsp (b.gpr .rsp + 8)) := fun hv q hq => by
      rw [hl]; exact hv q hq
    exact ⟨hA, hB, ha.2.1, keep ha.2.2.1, keep ha.2.2.2⟩

end VG.X86_64.RTaint

namespace VG.X86_64

open RTaint in
/-- `rtaint` with the statics of `L` public and the bounds of slots (`vb`). -/
def rbound (L : List String) : VG.Taint isa where
  T := FT × VB
  Agree := AgreeB L
  step := stepBK L
  step_sound ha hs := stepB_sound ha (stepBK_eq ▸ hs)
  condPub τ c := rtaint.condPub τ.1 c
  cond_sound h hc := rtaint.cond_sound h.1 hc
  meet τ σ := (rtaint.meet τ.1 σ.1,
    if (rtaint.meet τ.1 σ.1).t.lens == τ.1.t.lens && (rtaint.meet τ.1 σ.1).t.lens == σ.1.t.lens then
      τ.2.filter (σ.2.contains ·) else [])
  meet_left {τ σ _ _} h := by
    refine ⟨rtaint.meet_left h.1, h.2.1, ?_, ?_⟩ <;> dsimp only <;> split
    · rename_i hl; simp only [Bool.and_eq_true, beq_iff_eq] at hl
      exact h.2.2.1.sub hl.1 fun e he => (List.mem_filter.1 he).1
    · exact vbOk_nil _ _
    · rename_i hl; simp only [Bool.and_eq_true, beq_iff_eq] at hl
      exact h.2.2.2.sub hl.1 fun e he => (List.mem_filter.1 he).1
    · exact vbOk_nil _ _
  meet_right {τ σ _ _} h := by
    refine ⟨rtaint.meet_right h.1, h.2.1, ?_, ?_⟩ <;> dsimp only <;> split
    · rename_i hl; simp only [Bool.and_eq_true, beq_iff_eq] at hl
      exact h.2.2.1.sub hl.2 fun e he => by simpa using (List.mem_filter.1 he).2
    · exact vbOk_nil _ _
    · rename_i hl; simp only [Bool.and_eq_true, beq_iff_eq] at hl
      exact h.2.2.2.sub hl.2 fun e he => by simpa using (List.mem_filter.1 he).2
    · exact vbOk_nil _ _
  le τ σ := rtaint.le τ.1 σ.1 && τ.1.t.lens == σ.1.t.lens && τ.2.all (σ.2.contains ·)
  le_sound {τ σ _ _} hle h := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hle
    exact ⟨rtaint.le_sound hle.1.1 h.1, h.2.1, h.2.2.1.sub hle.1.2 hle.2, h.2.2.2.sub hle.1.2 hle.2⟩
  call := callB
  call_sound := callB_sound
  ret := retB
  ret_sound := retB_sound
  push _ _ := none
  push_sound _ h := by cases h
  pop _ _ := none
  pop_sound _ h := by cases h

kernel_fn fun (L : List String) => VG.Taint.check (rbound L)

end VG.X86_64

namespace VG.X86_64.RTaint

open VG.X86_64 VG.X86_64.Taint

/-- Where the analysis of code that calls nothing starts: the base taint `t`,
no stack, and no public bytes yet in its `n` writable regions. -/
def startB (t : Taint.T) (n : Nat) : FT := ⟨true, t, 0, 0, 0, 0, [], [], none, [], [], 0, [], [], List.replicate n 0⟩

theorem pbGet_replicate (n i : Nat) : pbGet (List.replicate n 0) i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Two states the base taint `t` relates, with the same stack pointer, writable
regions and unknowns, are related at the start. -/
theorem startB_agree {L : List String} {t : Taint.T} {n : Nat} {s₁ s₂ : State} (hA : Taint.Agree t s₁ s₂)
    (hsy : ∀ x ∈ L, s₁.syms x = s₂.syms x) (hsp : s₁.gpr .rsp = s₂.gpr .rsp) (hunk : s₁.unknowns = s₂.unknowns)
    (hwr : s₁.wr = s₂.wr) (hl : t.lens = [] → s₁.wr = []) :
    AgreeB L (startB t n, []) s₁ s₂ := by
  have one : ∀ s : State, One (startB t n) s := fun _ =>
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ h => (by cases h), fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  refine ⟨fun _ => ⟨hA, hsp, hunk, hwr, hl, Nat.zero_le _, Nat.zero_le _, (s₁.gpr .rsp).isLt,
    fun i h => absurd h (Nat.not_lt_zero _), fun i _ _ a _ h => ?_, fun _ h => absurd h List.not_mem_nil, .nil,
    fun _ h => absurd h List.not_mem_nil, fun j h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h List.not_mem_nil,
    one s₁, one s₂, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun i k h => ?_⟩, hsy,
    vbOk_nil _ _, vbOk_nil _ _⟩
  · simp only [Region.Contains, startB] at h; omega_using [h]
  · simp only [startB, pbGet_replicate, Nat.zero_testBit, Bool.false_eq_true] at h

end VG.X86_64.RTaint

namespace VG.X86_64

/-- No region overlaps the empty one. -/
theorem clear_empty (s : State) : Clear ⟨0, 0⟩ s := fun _ _ _ _ h => by simp only [Region.Contains] at h; omega_using [h]

/-- Code that calls nothing is constant time if it is for two runs that share their
unknowns (as `rbound`'s analysis needs), when neither the precondition nor what
the runs agree on depends on the unknowns: a run from a state runs alike, with
the same trace, from it with other unknowns. -/
theorem ConstantTime.of_sharedUnknowns {c : Prog isa} (hc : c.noCalls = true) {P : State → Prop}
    {Pub : State → State → Prop} (hP : ∀ s u, P s → P (s.patch ⟨0, 0⟩ s.mem u))
    (hPub : ∀ s₁ s₂ u, Pub s₁ s₂ → Pub s₁ (s₂.patch ⟨0, 0⟩ s₂.mem u))
    (hct : ConstantTime isa P (fun s₁ s₂ => Pub s₁ s₂ ∧ s₁.unknowns = s₂.unknowns) c) : ConstantTime isa P Pub c := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂
  have e₂' := Exec.F (H := ⟨0, 0⟩) (F := State.patch ⟨0, 0⟩ s₂.mem s₁.unknowns) hc
    (fun i _ s hs => ⟨exec_patch hs i, fun _ => addrs_patch hs⟩) (fun k s => eval_patch k) e₂ (clear_empty s₂)
  exact hct s₁ _ t₁ t₂ s₁' _ p₁ (hP s₂ _ p₂) ⟨hPub s₁ s₂ _ hp, rfl⟩ e₁ e₂'

end VG.X86_64
