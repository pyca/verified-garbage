module

public import VerifiedGarbage.Proof.Framework.AArch64.Framed
public import VerifiedGarbage.Proof.Framework.EntryLocal
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.EveryInstr

/-!
# Frame records in the functions a function calls (AArch64)
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Frame.AArch64 VG.AArch64.Scrub

/-! ## Code that names neither the stack pointer nor the frame pointer -/

/-- `s` with another stack pointer, frame pointer and unknowns. -/
def State.tw (s : State) (a f : BitVec 64) (u : Nat → BitVec 64) : State :=
  { s with sp := a, unknowns := u, gpr := fun r => if r = .x29 then f else s.gpr r }

section
variable {a f : BitVec 64} {u : Nat → BitVec 64}

theorem read_tw {s : State} {sz : Size} {r : Reg} (h : r.isFp = false) : (s.tw a f u).read sz r = s.read sz r := by
  have : r ≠ .x29 := by rintro rfl; cases h
  simp only [State.read, State.tw, this, ite_false]

theorem gpr_tw {s : State} {r : Reg} (h : r.isFp = false) : (s.tw a f u).gpr r = s.gpr r := by
  have : r ≠ .x29 := by rintro rfl; cases h
  simp only [State.tw, this, ite_false]

theorem write_tw {s : State} {sz : Size} {d : Reg} (h : d.isFp = false) (x : BitVec sz.bits) :
    (s.tw a f u).write sz d x = (s.write sz d x).tw a f u := by
  have : d ≠ .x29 := by rintro rfl; cases h
  simp only [State.write, State.tw]
  congr 1
  funext r
  by_cases h₁ : r = d
  · subst h₁; simp only [this, ite_true, ite_false]
  · simp only [h₁, ite_false]

theorem awc_tw {s : State} {sz : Size} {d : Reg} (h : d.isFp = false) (x y : BitVec sz.bits) (c : Bool) :
    (s.tw a f u).addWithCarry sz d x y c = (s.addWithCarry sz d x y c).tw a f u := by
  simp only [State.addWithCarry, write_tw h]; rfl

theorem holds_tw (c : CondCode) (s : State) : c.holds (s.tw a f u) = c.holds s := by cases c <;> rfl

theorem store_tw (s : State) (x : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (s.tw a f u).store x n v = (s.store x n v).map (·.tw a f u) := by
  by_cases h : InRegions s.wr x n
  · simp only [State.store, State.tw, h, ite_true, Option.map_some]
  · simp only [State.store, State.tw, h, ite_false, Option.map_none]

theorem load_tw (s : State) (x : Addr) (n : Nat) : (s.tw a f u).load x n = s.load x n := rfl

theorem addr_tw {s : State} {n : Reg} (h : n.isFp = false) (b off : Nat) :
    addr (s.tw a f u) b n off = addr s b n off := by
  simp only [addr, gpr_tw h]

theorem setV_tw (s : State) (d : VReg) (x : BitVec 128) : (s.tw a f u).setV d x = (s.setV d x).tw a f u := rfl

theorem vop_tw {op : VOp} (h : plainI (.vop op) = true) (s : State) : op.eval (s.tw a f u) = op.eval s := by
  have hv : (s.tw a f u).v = s.v := rfl
  cases op with
  | dup b _ _ | ins b _ _ _ =>
    (unfold_step plainI at h; simp only [Bool.not_eq_true'] at h)
    cases b <;> simp only [reduceVOpEval, gpr_tw h, hv]
  | _ => rfl

/-- A store, then what `F` does, which is what `G` does without them. -/
theorem store_bind_tw (s : State) (x : Addr) {n : Nat} (v : BitVec (8 * n)) {F G : State → Option State}
    (hF : ∀ s₁ : State, F (s₁.tw a f u) = (G s₁).map (·.tw a f u)) :
    ((s.tw a f u).store x n v).bind F = ((s.store x n v).bind G).map (·.tw a f u) := by
  rw [store_tw]
  cases s.store x n v with
  | none => rfl
  | some s₁ => exact hF s₁

theorem exec_tw {i : Instr} (h : plainI i = true) (s : State) :
    exec i (s.tw a f u) = (exec i s).map (·.tw a f u) := by
  cases i
  case vop op => simp only [exec, vop_tw h, Option.map_map]; rfl
  all_goals first
    | (cases h; done)
    | (unfold_step plainI at h
       simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h)
    | skip
  case st1x4 t n =>
    simp only [reduceExec, gpr_tw h]
    exact store_bind_tw _ _ _ fun _ => store_bind_tw _ _ _ fun _ => store_bind_tw _ _ _ fun _ => store_tw _ _ _ _
  case st1x4Post t n =>
    simp only [reduceExec, gpr_tw h]
    exact store_bind_tw _ _ _ fun _ => store_bind_tw _ _ _ fun _ => store_bind_tw _ _ _ fun _ => by
      rw [store_tw, Option.map_map, Option.map_map]
      exact congrArg (Option.map · _) (funext fun _ => write_tw h _)
  all_goals try simp only [reduceExec, h, read_tw, write_tw, gpr_tw, awc_tw, addr_tw, addrR, store_tw, load_tw, holds_tw, setV_tw,
    Option.map_some, Option.map_bind]
  all_goals try rfl
  case ld1x4 | ld1x4Post =>
    generalize s.load _ _ = o₀; generalize s.load _ _ = o₁; generalize s.load _ _ = o₂; generalize s.load _ _ = o₃
    cases o₀ <;> cases o₁ <;> cases o₂ <;> cases o₃ <;> rfl
  case st1Post t n =>
    rw [show (s.tw a f u).v = s.v from rfl]
    generalize s.store _ _ _ = o; cases o with
    | none => rfl
    | some s₁ => exact congrArg some (write_tw h _)
  case st1PostR t n m =>
    rw [show (s.tw a f u).v = s.v from rfl]
    generalize s.store _ _ _ = o; cases o with
    | none => rfl
    | some s₁ => exact congrArg some (write_tw h.1 _)
  case ccmp c | ccmpR c => split <;> [split <;> rfl; rfl]
  all_goals try (rw [apply_ite (Option.map _)]; rfl)
  case ldr | ldrb | ldrh | ldrsh | ldrq | ldrd =>
    refine congrArg _ (funext fun x => ?_)
    rw [Function.comp_apply]; generalize s.load _ _ = o; cases o <;> rfl
  case ldurh | ldurq | ldur | ldrR | ldrshR | ld1Post | ldrdR | ld1 | ld1PostR | ld1rPost => generalize s.load _ _ = o; cases o <;> rfl
  all_goals rw [apply_ite (Option.map _)]; congr 1
  case ldrPost | ldrdPost => generalize s.load _ _ = o; cases o <;> rfl
  case strPost ms t n off =>
    generalize s.store _ _ _ = o; cases o with
    | none => rfl
    | some s₁ => exact congrArg some (write_tw h.2 _)
  case ldp t₁ t₂ n off | ldp32 t₁ t₂ n off | ldpq t₁ t₂ n off | ldpqPost t₁ t₂ n off | ldpPost t₁ t₂ n off =>
    generalize s.load _ _ = o; generalize s.load _ _ = o'; cases o <;> cases o' <;> rfl
  case stp t₁ t₂ n off | stp32 t₁ t₂ n off | stpz n off =>
    generalize s.store _ _ _ = o
    cases o with
    | none => rfl
    | some s₁ => exact store_tw s₁ _ _ _
  case stpq t₁ t₂ n off =>
    rw [show (s.tw a f u).v = s.v from rfl]
    generalize s.store _ _ _ = o
    cases o with
    | none => rfl
    | some s₁ => exact store_tw s₁ _ _ _
  case stpqPost t₁ t₂ n off =>
    rw [show (s.tw a f u).v = s.v from rfl]
    generalize s.store _ _ _ = o
    cases o with
    | none => rfl
    | some s₁ =>
      simp only [Option.map_some, Option.bind_some, store_tw, Option.map_map]
      generalize s₁.store _ _ _ = o; cases o with
      | none => rfl
      | some s₂ => exact congrArg some (write_tw h _)

theorem addrs_tw {i : Instr} (h : plainI i = true) (s : State) : addrs i (s.tw a f u) = addrs i s := by
  cases i <;> first
    | cases h; done
    | rfl
    | (unfold_step plainI at h
       unfold_step addrs addrR
       simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
       simp only [h, gpr_tw, read_tw])

theorem eval_tw {c : Cond} (h : plainC c = true) (s : State) : eval c (s.tw a f u) = eval c s := by
  cases c with
  | zero _ _ | nonzero _ _ | bitClear _ _ | bitSet _ _ => simp only [plainC, Bool.not_eq_true'] at h; simp only [eval, read_tw h]
  | _ => simp only [eval, holds_tw]

/-- `s` with other unknowns. -/
def State.unk (s : State) (u : Nat → BitVec 64) : State := { s with unknowns := u }

theorem store_unk (s : State) (x : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (s.unk u).store x n v = (s.store x n v).map (·.unk u) := by
  by_cases h : InRegions s.wr x n
  · simp only [State.store, State.unk, h, ite_true, Option.map_some]
  · simp only [State.store, State.unk, h, ite_false, Option.map_none]

theorem holds_unk (c : CondCode) (s : State) : c.holds (s.unk u) = c.holds s := by cases c <;> rfl

/-- A store, then what `F` does, which is what `G` does without them. -/
theorem store_bind_unk (s : State) (x : Addr) {n : Nat} (v : BitVec (8 * n)) {F G : State → Option State}
    (hF : ∀ s₁ : State, F (s₁.unk u) = (G s₁).map (·.unk u)) :
    ((s.unk u).store x n v).bind F = ((s.store x n v).bind G).map (·.unk u) := by
  rw [store_unk]
  cases s.store x n v with
  | none => rfl
  | some s₁ => exact hF s₁

theorem exec_unk (i : Instr) (s : State) : exec i (s.unk u) = (exec i s).map (·.unk u) := by
  have hr : ∀ sz r, (s.unk u).read sz r = s.read sz r := fun _ _ => rfl
  have hg : (s.unk u).gpr = s.gpr := rfl
  have ha : ∀ b n off, addr (s.unk u) b n off = addr s b n off := fun _ _ _ => rfl
  have hl : ∀ x n, (s.unk u).load x n = s.load x n := fun _ _ => rfl
  have hr' : ∀ ms n m sc, addrR (s.unk u) ms n m sc = addrR s ms n m sc := fun _ _ _ _ => rfl
  have hsp : (s.unk u).sp = s.sp := rfl
  cases i
  case vop op =>
    have : op.eval (s.unk u) = op.eval s := by cases op <;> rfl
    simp only [exec, this, Option.map_map]; rfl
  case st1x4 t n =>
    simp only [reduceExec, hg]
    exact store_bind_unk _ _ _ fun _ => store_bind_unk _ _ _ fun _ => store_bind_unk _ _ _ fun _ => store_unk _ _ _ _
  case st1x4Post t n =>
    simp only [reduceExec, hg]
    exact store_bind_unk _ _ _ fun _ => store_bind_unk _ _ _ fun _ => store_bind_unk _ _ _ fun _ => by
      rw [store_unk, Option.map_map, Option.map_map]
      exact congrArg (Option.map · _) (funext fun _ => rfl)
  all_goals try simp only [reduceExec, hr, hg, ha, hl, hr', hsp, store_unk, holds_unk,
    Option.map_some, Option.map_none, Option.map_bind]
  all_goals try rfl
  case ld1x4 | ld1x4Post =>
    generalize s.load _ _ = o₀; generalize s.load _ _ = o₁; generalize s.load _ _ = o₂; generalize s.load _ _ = o₃
    cases o₀ <;> cases o₁ <;> cases o₂ <;> cases o₃ <;> rfl
  case st1Post | st1PostR => rw [Option.map_map, Option.map_map]; rfl
  case ccmp c | ccmpR c => split <;> [split <;> rfl; rfl]
  all_goals try (rw [apply_ite (Option.map _)]; rfl)
  case ldr | ldrb | ldrh | ldrsh | ldrq | ldrd =>
    refine congrArg _ (funext fun x => ?_)
    rw [Function.comp_apply]; generalize s.load _ _ = o; cases o <;> rfl
  case ldurh | ldurq | ldur | ldrR | ldrshR | ld1Post | ldrdR | ld1 | ld1PostR | ld1rPost => generalize s.load _ _ = o; cases o <;> rfl
  all_goals rw [apply_ite (Option.map _)]; congr 1
  case ldrSp | ldrbSp | ldrSp32 => generalize s.load _ _ = o; cases o <;> rfl
  case ldrPost | ldrdPost => generalize s.load _ _ = o; cases o <;> rfl
  case strPost => rw [Option.map_map, Option.map_map]; rfl
  case ldp t₁ t₂ n off | ldp32 t₁ t₂ n off | ldpq t₁ t₂ n off | ldpqPost t₁ t₂ n off | ldpPost t₁ t₂ n off | ldpSp t₁ t₂ off =>
    generalize s.load _ _ = o; generalize s.load _ _ = o'; cases o <;> cases o' <;> rfl
  case stp t₁ t₂ n off | stp32 t₁ t₂ n off | stpz n off =>
    generalize s.store _ _ _ = o
    cases o with
    | none => rfl
    | some s₁ => exact store_unk s₁ _ _ _
  case stpq t₁ t₂ n off =>
    rw [show (s.unk u).v = s.v from rfl]
    generalize s.store _ _ _ = o
    cases o with
    | none => rfl
    | some s₁ => exact store_unk s₁ _ _ _
  case stpqPost t₁ t₂ n off =>
    rw [show (s.unk u).v = s.v from rfl]
    generalize s.store _ _ _ = o
    cases o with
    | none => rfl
    | some s₁ =>
      simp only [Option.map_some, Option.bind_some, store_unk, Option.map_map]
      generalize s₁.store _ _ _ = o; cases o with
      | none => rfl
      | some s₂ => rfl

theorem argI_cases {i : Instr} (h : argI i = true) : ∃ t off, i = .ldrSp t off ∧ t.isFp = false ∧ off < 16384 := by
  cases i <;> first
    | (cases h; done)
    | (simp only [argI, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h; exact ⟨_, _, rfl, h⟩)

theorem shiftI_plain {i : Instr} (h : plainI i = true) (j : Nat) : shiftI j i = i := by
  cases i <;> first | rfl | (cases h; done)

theorem shifted_eq : ∀ (j : Nat) (is : List Instr), shifted j is = is.map (shiftI j)
  | 0, is => by
    have : (shiftI 0 : Instr → Instr) = id := by funext i; cases i <;> rfl
    rw [this, List.map_id]; rfl
  | _ + 1, _ => rfl

/-- An argument loaded with `j` more records between it and the stack pointer. -/
theorem exec_argI {i : Instr} (h : argI i = true) {j : Nat} (hj : j < 1024) {s : State}
    (hs : s.sp = a + BitVec.ofNat 64 (16 * j)) :
    exec (shiftI j i) (s.tw a f u) = (exec i s).map (·.tw a f u) ∧ addrs (shiftI j i) (s.tw a f u) = addrs i s := by
  obtain ⟨t, off, rfl, ht, ho⟩ := argI_cases h
  have ha : a + BitVec.ofNat 64 (off + 16 * j) = s.sp + BitVec.ofNat 64 off := by
    rw [hs, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off)]
  refine ⟨?_, by simp only [shiftI, addrs, State.tw, ha]⟩
  simp only [shiftI, reduceExec]
  rw [show (s.tw a f u).sp = a from rfl, ha, load_tw]
  have h₁ : ((off + 16 * j) % 8 = 0 ∧ off + 16 * j < 32768) ↔ (off % 8 = 0 ∧ off < 32768) := by omega_using [ho, hj]
  by_cases h₂ : off % 8 = 0 ∧ off < 32768
  · rw [ite_eq_left (h₁.mpr h₂), ite_eq_left h₂]
    generalize s.load _ _ = o
    cases o with
    | none => rfl
    | some v => simp only [Option.map_some, write_tw ht]
  · rw [ite_eq_right (fun h => h₂ (h₁.mp h)), ite_eq_right h₂]; rfl

theorem execBlock_shift {j : Nat} (hj : j < 1024) : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    is.all (fun i => plainI i || argI i) = true → s.sp = a + BitVec.ofNat 64 (16 * j) →
    execBlock isa is s = some (s', t) → execBlock isa (is.map (shiftI j)) (s.tw a f u) = some (s'.tw a f u, t)
  | [], _, _, _, _, _, h => by
    simp only [List.map_nil, execBlock, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1 ▸ rfl, h.2⟩
  | i :: is, s, s', t, hp, hs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    have hi : exec (shiftI j i) (s.tw a f u) = (exec i s).map (·.tw a f u) ∧ addrs (shiftI j i) (s.tw a f u) = addrs i s := by
      rcases Bool.or_eq_true_iff.mp hp.1 with h | h
      · rw [shiftI_plain h]; exact ⟨exec_tw h s, addrs_tw h s⟩
      · exact exec_argI h hj hs
    simp only [List.map_cons, execBlock] at h ⊢
    simp only [isa, hi.1, hi.2] at h ⊢
    cases e : exec i s with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e] at h
      simp only [Option.map_some, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨q, t₁⟩, h₁, h₂⟩ := h
      cases h₂
      exact ⟨_, execBlock_shift hj hp.2 ((exec_sp e).trans hs) h₁, rfl⟩

theorem execBlock_unk : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → execBlock isa is (s.unk u) = some (s'.unk u, t)
  | [], _, _, _, h => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1 ▸ rfl, h.2⟩
  | i :: is, s, s', t, h => by
    have ha : addrs i (s.unk u) = addrs i s := by cases i <;> rfl
    simp only [execBlock] at h ⊢
    simp only [isa, exec_unk, ha] at h ⊢
    cases e : exec i s with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e] at h
      simp only [Option.map_some, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨q, t₁⟩, h₁, h₂⟩ := h
      cases h₂
      exact ⟨_, execBlock_unk h₁, rfl⟩

end

/-- Two runs of code from the same stack pointer, whose functions called
indirectly have the same addresses, one of whose traces is a prefix of the
other's continued, have the same trace, whatever their unknowns. -/
theorem Exec.trace_prefix {c : Prog isa} {s₁ s₁' : State} {t₁ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') :
    ∀ {s₂ s₂' : State} {t₂ : List Leak} (r₁ r₂ : List Leak), Exec isa c s₂ t₂ s₂' →
      (∀ n ∈ inames c, s₁.syms n = s₂.syms n) → s₁.sp = s₂.sp →
        t₁ ++ r₁ = t₂ ++ r₂ → t₁ = t₂ := by
  induction e₁ with
  | block h₁ =>
    intro _ _ _ r₁ r₂ e₂ hf hsp ht
    cases e₂ with
    | block h₂ =>
      obtain ⟨hl, -, -⟩ := execBlock_unknowns h₁ h₂
      exact (List.append_inj ht hl).1
  | seq x₁ _ ih₁ ih₂ =>
    intro _ _ _ r₁ r₂ e₂ hf hsp ht
    simp only [inames, List.mem_append] at hf
    cases e₂ with
    | seq a₂ b₂ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih₁ _ _ a₂ (fun n hn => hf n (.inl hn)) hsp ht
      obtain rfl := ih₂ _ _ b₂
        (fun n hn => by rw [Exec.syms x₁, Exec.syms a₂]; exact hf n (.inr hn))
        (by rw [(Exec.rdwr x₁).2.2, (Exec.rdwr a₂).2.2, hsp]) (List.append_cancel_left ht)
      rfl
  | iteT _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp ht
    cases e₂ with
    | iteT _ a₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain rfl := ih _ _ a₂ (fun n hn => hf n (List.mem_append_left _ hn)) hsp ht
      rfl
    | iteF _ _ => exact absurd ht branch_ne
  | iteF _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp ht
    cases e₂ with
    | iteT _ _ => exact absurd ht.symm branch_ne
    | iteF _ a₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain rfl := ih _ _ a₂ (fun n hn => hf n (List.mem_append_right _ hn)) hsp ht
      rfl
  | loopExit _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp ht
    cases e₂ with
    | loopExit b₂ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih ([.branch false] ++ r₁) ([.branch false] ++ r₂) b₂ hf hsp ht
      rfl
    | loopNext b₂ _ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih _ _ b₂ hf hsp ht
      exact absurd (List.append_cancel_left ht).symm branch_ne
  | loopNext x₁ _ _ ih₁ ih₂ =>
    intro _ _ _ r₁ r₂ e₂ hf hsp ht
    cases e₂ with
    | loopExit b₂ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih₁ _ _ b₂ hf hsp ht
      exact absurd (List.append_cancel_left ht) branch_ne
    | loopNext b₂ _ n₂ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih₁ _ _ b₂ hf hsp ht
      have ht' := List.append_cancel_left ht
      simp only [List.cons_append, List.cons.injEq, true_and] at ht'
      obtain rfl := ih₂ _ _ n₂ (by rw [Exec.syms x₁, Exec.syms b₂]; exact hf)
        (by rw [(Exec.rdwr x₁).2.2, (Exec.rdwr b₂).2.2, hsp]) ht'
      rfl
  | call hc₁ _ hr ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp ht
    cases e₂ with
    | call hc₂ b₂ hr₂ =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at ht ⊢
      obtain rfl := ih _ _ b₂ (by rw [call_syms hc₁, call_syms hc₂]; exact hf)
        (by rw [(call_eq hc₁).2.2.1, (call_eq hc₂).2.2.1, hsp]) ht
      rfl
  | @frame i j _ s₀ _ s₂ _ _ hp _ hq ih =>
    intro s₀' _ _ r₁ r₂ e₂ hf hsp ht
    cases e₂ with
    | @frame _ _ _ _ _ s₂' _ _ hp₂ b₂ hq₂ =>
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ht
      have hl : (List.map Leak.addr (isa.addrs i s₀)).length = (List.map Leak.addr (isa.addrs i s₀')).length := by
        simp only [List.length_map]; exact RTaintCT.addrs_length i s₀ s₀'
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      have hsp₁ := push_sp_addrs hp hp₂ hsp h₀
      obtain rfl := ih _ _ b₂ (by rw [push_syms hp, push_syms hp₂]; exact hf) hsp₁ ht'
      have hl' : (List.map Leak.addr (isa.addrs j s₂)).length = (List.map Leak.addr (isa.addrs j s₂')).length := by
        simp only [List.length_map]; exact RTaintCT.addrs_length j s₂ s₂'
      have h₃ := (List.append_inj (List.append_cancel_left ht') hl').1
      rw [h₀, h₃]
  | @icall i _ _ _ s₀ _ s₂ _ _ hi₁ hc₁ _ hr₁ ih =>
    intro s₀' _ _ r₁ r₂ e₂ hf hsp ht
    have hn := hf _ (List.mem_cons_self ..)
    cases e₂ with
    | @icall _ _ _ _ _ _ s₂' _ _ hi₂ hc₂ x₂ hr₂ =>
      simp only [List.append_assoc, List.cons_append] at ht
      have hl : (List.map Leak.addr (isa.addrs i s₀)).length = (List.map Leak.addr (isa.addrs i s₀')).length := by
        simp only [List.length_map]; exact RTaintCT.addrs_length i s₀ s₀'
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      simp only [List.cons.injEq] at ht'
      obtain ⟨ha, ht'⟩ := ht'
      simp only [List.map_nil, List.nil_append, List.append_nil] at ht' ⊢
      obtain rfl := ih _ _ x₂ (fun m hm => by
        rw [call_syms hc₁, call_syms hc₂]; exact hf m (by simp [inames, hm]))
        (by rw [(call_eq hc₁).2.2.1, (call_eq hc₂).2.2.1, hsp]) ht'
      rw [h₀, ha]
    | icallNext hi₂ hne₂ x₂ =>
      exfalso
      obtain ⟨a₂, rest, hi₂', ht₂⟩ := icall_trace x₂
      rw [hi₂] at hi₂'; cases hi₂'
      rw [ht₂] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact RTaintCT.addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₂
      rw [← ht.1]; exact hn
  | icallNext hi₁ hne₁ x₁ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp ht
    cases e₂ with
    | icallNext hi₂ hne₂ x₂ =>
      exact ih _ _ x₂ (fun m hm => hf m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) hsp ht
    | icall hi₂ hc₂ x₂ hr₂ =>
      exfalso
      obtain ⟨a₁, rest, hi₁', ht₁⟩ := icall_trace x₁
      rw [hi₁] at hi₁'; cases hi₁'
      rw [ht₁] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact RTaintCT.addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₁
      rw [ht.1]; exact (hf _ (List.mem_cons_self ..)).symm

/-! ## Bytes below the stack pointer the code finds otherwise -/

/-- Bytes that hold something else. -/
abbrev Ghost := Addr → Option (BitVec 8)

/-- `m`, with the bytes `α` says. -/
def ov (α : Ghost) (m : Mem) : Mem := fun x => (α x).getD (m x)

/-- `α` says bytes from `lo` to below `p` only. -/
def Supp (lo : Nat) (p : Addr) (α : Ghost) : Prop := ∀ x, α x ≠ none → lo ≤ x.toNat ∧ x.toNat < p.toNat

/-- No region `s` permits holds a byte from `lo` to below `p`. -/
def Clr (lo : Nat) (p : Addr) (s : State) : Prop :=
  ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ (lo ≤ x.toNat ∧ x.toNat < p.toNat)

theorem ov_none (m : Mem) : ov (fun _ => none) m = m := rfl

theorem ov_eq {α : Ghost} {m : Mem} {x : Addr} (h : α x = none) : ov α m x = m x := by
  simp only [ov, h, Option.getD_none]

theorem ov_write {α : Ghost} {m : Mem} {a : Addr} {n : Nat} {v : BitVec (8 * n)}
    (h : ∀ x, (x - a).toNat < n → α x = none) : (ov α m).write a n v = ov α (m.write a n v) := by
  funext x
  simp only [Mem.write, ov]
  by_cases hx : (x - a).toNat < n
  · simp only [hx, ite_true, h x hx, Option.getD_none]
  · simp only [hx, ite_false]

theorem ov_read {α : Ghost} {m : Mem} {a : Addr} {n : Nat}
    (h : ∀ x, (x - a).toNat < n → α x = none) : (ov α m).read a n = m.read a n := by
  refine Mem.read_congr fun i hi => ov_eq (h _ ?_)
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem Supp.none {lo : Nat} {p : Addr} {α : Ghost} (h : Supp lo p α) {x : Addr} (hx : p.toNat ≤ x.toNat) :
    α x = none := by
  by_contra hn
  exact absurd (h x hn).2 (Nat.not_lt.mpr hx)

/-- `s` with the bytes `α` says and other unknowns. -/
def State.gh (s : State) (α : Ghost) (U : Nat → BitVec 64) : State := { s with mem := ov α s.mem, unknowns := U }

/-- The words the unknowns are to be where a frame of `n` bytes at `a` is
released, for the bytes `β` says to end up as it says, and the others as `W`
says. -/
def mixU (β : Ghost) (a : Addr) (n : Nat) (W V : Nat → BitVec 64) : Nat → BitVec 64 := fun j =>
  if j < n / 4 then
    if j % 2 = 0 then Mem.read (fun x => if (β x).isSome then 1
      else (W (2 * ((x - a).toNat / 8))).extractLsb' (8 * ((x - a).toNat % 8)) 8) (a + BitVec.ofNat 64 (8 * (j / 2))) 8
    else Mem.read (fun x => (β x).getD
      ((W (2 * ((x - a).toNat / 8) + 1)).extractLsb' (8 * ((x - a).toNat % 8)) 8)) (a + BitVec.ofNat 64 (8 * (j / 2))) 8
  else V (j - n / 4)

theorem mixU_tail (β : Ghost) (a : Addr) (n : Nat) (W V : Nat → BitVec 64) :
    (fun m => mixU β a n W V (m + n / 4)) = V := by
  funext m
  simp only [mixU, show ¬ (m + n / 4 < n / 4) by omega_using [], ite_false, Nat.add_sub_cancel]

/-- `β` below `a`. -/
def Ghost.below (β : Ghost) (a : Addr) : Ghost := fun x => if x.toNat < a.toNat then β x else none

theorem lose_mix {β : Ghost} {m : Mem} {a : Addr} {n : Nat} {W V : Nat → BitVec 64} (hn : n % 8 = 0)
    (ha : a.toNat + n < 2 ^ 64) (hβ : ∀ x, β x ≠ none → x.toNat < a.toNat + n) :
    lose (ov (β.below a) m) a n (mixU β a n W V) = ov β (lose m a n W) := by
  funext x
  simp only [lose]
  by_cases hx : (x - a).toNat < n
  · have hax : ¬ x.toNat < a.toNat := by bv_omega
    have hq : 2 * ((x - a).toNat / 8) + 1 < n / 4 := by omega_using [hx, hn]
    have he : a + BitVec.ofNat 64 (8 * ((x - a).toNat / 8)) + BitVec.ofNat 64 ((x - a).toNat % 8) = x := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have h8 : (x - a).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    simp only [hx, ite_true, mixU, Nat.lt_of_succ_lt hq, hq, Nat.mul_mod_right,
      show (2 * ((x - a).toNat / 8) + 1) % 2 = 1 by omega_using [], Nat.one_ne_zero, ite_false,
      Nat.mul_div_cancel_left _ (show 0 < 2 by decide),
      show (2 * ((x - a).toNat / 8) + 1) / 2 = (x - a).toNat / 8 by omega_using []]
    rw [Mem.extractLsb'_read _ _ h8, Mem.extractLsb'_read _ _ h8, he]
    simp only [ov, Ghost.below, hax, ite_false, Option.getD_none]
    cases e : β x with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none, lose, hx, ite_true]
    | some b =>
      simp only [Option.isSome_some, ite_true, Option.getD_some]
      exact ite_eq_right (by decide)
  · simp only [hx, ite_false, ov, Ghost.below]
    by_cases h : x.toNat < a.toNat
    · simp only [h, ite_true, lose, hx, ite_false]
    · have : β x = none := by
        by_contra hb
        have := hβ x hb
        exact hx (by bv_omega)
      simp only [h, ite_false, this, lose, hx]

theorem Ghost.below_none {β : Ghost} {a x : Addr} (h : a.toNat ≤ x.toNat) : β.below a x = none :=
  ite_eq_right (Nat.not_lt.mpr h)

/-- Whether `i` opens one of the two frames of a function of Go's. -/
def goPush : Instr → Bool
  | .strLrPre _ | .sturFp => true
  | _ => false

/-- Opening a frame, with other bytes and unknowns, none of them in the
frame. -/
theorem push_gh {i : Instr} {τ σ₁ : State} {α : Ghost} {U : Nat → BitVec 64}
    (hg : goPush i = false) (h : isa.push i (τ.gh α U) = some σ₁) (hα : ∀ x, σ₁.sp.toNat ≤ x.toNat → α x = none) :
    ∃ τ₁ n f, isa.push i τ = some τ₁ ∧ σ₁ = τ₁.gh α U ∧ (n % 16 = 0 ∧ 0 < n) ∧ n ≤ τ.sp.toNat ∧ n ≤ 16 * i.frameUnits ∧
      τ₁.sp = τ.sp - BitVec.ofNat 64 n ∧ τ₁.rd = τ.rd ∧ τ₁.wr = f :: τ.wr ∧
      (∀ x, f.Contains x 1 → τ₁.sp.toNat ≤ x.toNat) ∧ (f.base - τ₁.sp).toNat + f.len = n := by
  have hw : ∀ {n k : Nat} {m : Mem} {v : BitVec (8 * 8)}, k + 8 ≤ n → n ≤ τ.sp.toNat →
      (∀ x, (τ.sp - BitVec.ofNat 64 n).toNat ≤ x.toNat → α x = none) →
      (ov α m).write (τ.sp - BitVec.ofNat 64 n + BitVec.ofNat 64 k) 8 v =
        ov α (m.write (τ.sp - BitVec.ofNat 64 n + BitVec.ofNat 64 k) 8 v) := fun hk hn h =>
    ov_write fun x hx => h x (by have := τ.sp.isLt; bv_omega)
  have hw₀ : ∀ {n : Nat} {m : Mem} {v : BitVec (8 * 8)}, 8 ≤ n → n ≤ τ.sp.toNat →
      (∀ x, (τ.sp - BitVec.ofNat 64 n).toNat ≤ x.toNat → α x = none) →
      (ov α m).write (τ.sp - BitVec.ofNat 64 n) 8 v = ov α (m.write (τ.sp - BitVec.ofNat 64 n) 8 v) := fun hk hn h =>
    ov_write fun x hx => h x (by have := τ.sp.isLt; bv_omega)
  have hsp := τ.sp.isLt
  cases isPush h <;> simp only [isa, push] at h ⊢
  case strLrPre => cases hg
  case sturFp => cases hg
  case push r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    have hc' : 16 ≤ τ.sp.toNat := hc
    refine ⟨_, 16, _, ite_eq_left hc, ?_, ⟨rfl, by decide⟩, hc, Nat.le_refl _, rfl, rfl, rfl, fun x hx => ?_, by bv_omega⟩
    · simp only [State.gh]
      congr 1
      exact hw₀ (n := 16) (by decide) hc' hα
    · simp only [Region.Contains] at hx; bv_omega
  case pushPair t₁ t₂ n =>
    split at h <;> [rename_i hc; cases h]
    cases h
    have hc' : 16 ≤ n ∧ n ≤ 496 ∧ n % 16 = 0 ∧ n ≤ τ.sp.toNat := hc
    obtain ⟨k, m, hk, hr, -⟩ := pairRegion_eq t₁ (τ.sp - BitVec.ofNat 64 n) hc'.1
    refine ⟨_, n, _, ite_eq_left hc, ?_, ⟨hc.2.2.1, by omega_using [hc']⟩, hc.2.2.2, by simp only [Instr.frameUnits]; omega_using [hc'],
      rfl, rfl, rfl, fun x hx => ?_, by rw [hr]; bv_omega⟩
    · simp only [State.gh]
      congr 1
      rw [hw₀ (by omega_using [hc']) hc'.2.2.2 hα]
      exact hw (k := 8) (by omega_using [hc']) hc'.2.2.2 hα
    · rw [hr] at hx; simp only [Region.Contains] at hx; bv_omega
  case alloc n =>
    split at h <;> [rename_i hc; cases h]
    cases h
    have hc' : n % 16 = 0 ∧ n ≤ τ.sp.toNat := hc.2.2
    refine ⟨_, n, _, ite_eq_left hc, rfl, ⟨hc.2.2.1, hc.1⟩, hc.2.2.2, by simp only [Instr.frameUnits]; omega_using [hc'],
      rfl, rfl, rfl, fun x hx => ?_, by bv_omega⟩
    simp only [Region.Contains] at hx; bv_omega
  case allocDyn r tmp max =>
    split at h <;> [rename_i hc; cases h]
    cases h
    have hc' : (τ.gpr r).toNat ≤ max ∧ (τ.gpr r).toNat % 16 = 0 ∧ (τ.gpr r).toNat + 16 ≤ τ.sp.toNat := ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    refine ⟨_, (τ.gpr r).toNat + 16, _, ite_eq_left hc, ?_, ⟨by omega_using [hc'], by omega_using []⟩, hc'.2.2,
      by simp only [Instr.frameUnits]; omega_using [hc'], rfl, rfl, rfl, fun x hx => ?_, ?_⟩
    · simp only [State.gh]
      congr 1
      exact hw₀ (by omega_using []) hc'.2.2 hα
    · simp only [Region.Contains] at hx
      generalize (τ.gpr r).toNat = v at hx hc'
      bv_omega
    · generalize (τ.gpr r).toNat = v at hc'
      bv_omega

/-- Closing a frame of `n` bytes, with other bytes below it: the unknowns
`mixU` chooses leave in it the bytes `β` says, and as many of them are used
as without. -/
theorem pop_gh {j : Instr} {τ₁ τ₂ σ₁ σ' : State} {β : Ghost} {W V : Nat → BitVec 64} {n : Nat} {f : Region}
    (hs : σ₁.sp = τ₁.sp) (hw : σ₁.wr = τ₁.wr) (hf : τ₁.wr.head? = some f)
    (hn : (f.base - τ₁.sp).toNat + f.len = n) (hn8 : n % 16 = 0 ∧ 0 < n) (ha : τ₁.sp.toNat + n < 2 ^ 64)
    (hβ : ∀ x, β x ≠ none → x.toNat < τ₁.sp.toNat + n) (hW : τ₂.unknowns = W)
    (h : isa.pop j σ₁ (τ₂.gh (β.below τ₁.sp) (mixU β τ₁.sp n W V)) = some σ') :
    ∃ τ', isa.pop j τ₁ τ₂ = some τ' ∧ σ' = τ'.gh β V ∧ τ'.unknowns = fun m => W (m + n / 4) := by
  subst hW
  have hr : ∀ {k : Nat}, k + 8 ≤ n → (ov (β.below τ₁.sp) τ₂.mem).read (τ₁.sp + BitVec.ofNat 64 k) 8 =
      τ₂.mem.read (τ₁.sp + BitVec.ofNat 64 k) 8 := fun hk =>
    ov_read fun x hx => Ghost.below_none (by bv_omega)
  have hr₀ : 8 ≤ n → (ov (β.below τ₁.sp) τ₂.mem).read τ₁.sp 8 = τ₂.mem.read τ₁.sp 8 := fun hk =>
    ov_read fun x hx => Ghost.below_none (by bv_omega)
  have hl := lose_mix (m := τ₂.mem) (W := τ₂.unknowns) (V := V) (by omega_using [hn8]) ha hβ
  have hu := mixU_tail β τ₁.sp n τ₂.unknowns V
  cases isPop h <;> simp only [isa, pop, hs, hw, hf] at h ⊢
  case ldrLrPost bytes =>
    split at h <;> [rename_i hc; cases h]
    obtain ⟨h₀, -, h₁, -, -, h₂⟩ := hc
    cases h₂
    have : (τ₁.sp + 8 - τ₁.sp).toNat = 8 := by bv_omega
    dsimp only at hn
    omega_using [this, hn, hn8, h₀, h₁]
  case ldurFp =>
    split at h <;> [rename_i hc; cases h]
    cases hc.2.2
    rw [BitVec.sub_self] at hn
    exact absurd hn (Nat.ne_of_lt hn8.2)
  case freeDyn tmp =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
    have hn' : f.len + 16 = n := by rw [← hn, h₁]; bv_omega
    have h₂' : τ₂.sp = τ₁.sp := h₂
    have h₄' := h₄
    simp only [State.gh] at h₄'
    rw [h₂', hr₀ (by omega_using [hn'])] at h₄'
    refine ⟨_, ite_eq_left ⟨h₁, h₂, h₃, by rw [h₂']; exact h₄'⟩, ?_, by rw [hn']⟩
    simp only [State.gh, h₂', hn', hl, hu]; rfl
  case free bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hc
    cases h₅
    have hn' : bytes = n := by rw [← hn, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]
    subst hn'
    have h₃' : τ₂.sp = τ₁.sp := h₃
    refine ⟨_, ite_eq_left ⟨h₀, h₁, h₂, h₃, h₄, rfl⟩, ?_, rfl⟩
    simp only [State.gh, h₃', hl, hu]
  case pop r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h₃, h₄, h₅⟩ := hc
    cases h₅
    have hn' : 16 = n := by rw [← hn, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]
    subst hn'
    have h₃' : τ₂.sp = τ₁.sp := h₃
    refine ⟨_, ite_eq_left ⟨h₃, h₄, rfl⟩, ?_, rfl⟩
    simp only [State.gh, h₃', hl, hr₀ (by decide)]
    exact congrArg (fun u => { (τ₂.write .x r (τ₂.mem.read τ₁.sp 8)) with
      sp := τ₁.sp + 16, wr := τ₂.wr.tail, mem := ov β (lose τ₂.mem τ₁.sp 16 τ₂.unknowns), unknowns := u }) hu
  case popPair t₁ t₂ bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h₀, h₁, h₁', h₂, h₃, h₄, h₅⟩ := hc
    cases h₅
    have hn' : bytes = n := by
      obtain ⟨k, m, hk, hr, -⟩ := pairRegion_eq t₁ τ₁.sp h₁
      rw [← hn, hr]; bv_omega
    subst hn'
    have h₃' : τ₂.sp = τ₁.sp := h₃
    refine ⟨_, ite_eq_left ⟨h₀, h₁, h₁', h₂, h₃, h₄, rfl⟩, ?_, rfl⟩
    have h8 : (ov (β.below τ₁.sp) τ₂.mem).read (τ₁.sp + 8) 8 = τ₂.mem.read (τ₁.sp + 8) 8 := hr (k := 8) (by omega_using [h₁])
    simp only [State.gh, h₃', hl, hr₀ (by omega_using [h₁]), h8, hu]
    rfl

/-! ## The state of the code without the records -/

/-- `τ` as the code without frame records has it: with the stack pointer `p`,
the frame pointer `g`, the bytes `α` says and other unknowns. -/
def State.src (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) : State := (τ.tw p g U).gh α U

theorem src_self (τ : State) (α : Ghost) (U : Nat → BitVec 64) : τ.src τ.sp (τ.gpr .x29) α U = τ.gh α U := by
  have : (fun r => if r = Reg.x29 then τ.gpr .x29 else τ.gpr r) = τ.gpr := by
    funext r; by_cases h : r = .x29
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
  simp only [State.src, State.tw, State.gh, this]

theorem eq_src {σ τ : State} {p g : BitVec 64} {α : Ghost} {U : Nat → BitVec 64} (h₁ : σ.sp = p) (h₂ : σ.gpr .x29 = g)
    (h₃ : σ.unknowns = U) (h₄ : σ.mem = ov α τ.mem) (h₅ : ∀ r, r ≠ .x29 → σ.gpr r = τ.gpr r)
    (h₆ : { σ with sp := τ.sp, gpr := τ.gpr, mem := τ.mem, unknowns := τ.unknowns } = τ) : σ = τ.src p g α U := by
  have : σ.gpr = fun r => if r = Reg.x29 then g else τ.gpr r := by
    funext r; by_cases h : r = .x29
    · rw [ite_eq_left h, h, h₂]
    · rw [ite_eq_right h, h₅ r h]
  rw [← h₆]
  simp only [State.src, State.tw, State.gh]
  rw [← this, ← h₄, ← h₁, ← h₃]

theorem eval_src {c : Cond} {τ : State} {p g : BitVec 64} {α : Ghost} {U : Nat → BitVec 64}
    (h : plainC c = true ∨ τ.gpr .x29 = g) : eval c (τ.src p g α U) = eval c τ := by
  rcases h with h | rfl
  · exact (eval_withMem c (τ.tw p g U) (ov α τ.mem)).trans (eval_tw h τ)
  · cases c with
    | zero _ _ | nonzero _ _ =>
      simp only [eval, State.read, State.src, State.tw, State.gh]
      congr 3
      split
      all_goals first | rfl | (rename_i h; rw [h])
    | bitClear r _ | bitSet r _ =>
      have e : (if r = Reg.x29 then τ.gpr .x29 else τ.gpr r) = τ.gpr r := by
        split
        · rename_i h; rw [h]
        · rfl
      simp only [eval, State.read, State.src, State.tw, State.gh, e]
    | _ => rfl

/-- Every instruction leaves the frame pointer as it was, and no frame is
Go's, but for frames that save a frame record around code of which `P` holds. -/
def FpIdle (P : Prog isa → Prop) : Prog isa → Prop
  | .block is => ∀ i ∈ is, isa.KeepsFp i
  | .seq a b => FpIdle P a ∧ FpIdle P b
  | .ite _ t e => FpIdle P t ∧ FpIdle P e
  | .loop b _ => FpIdle P b
  | .call _ b => FpIdle P b
  | .frame i b j => (goPush i = false ∧ isa.KeepsFp i ∧ isa.KeepsFp j ∧ FpIdle P b ∧ isa.savesFp i = false) ∨
      ∃ c, i = .pushPair .x29 .x30 16 ∧ b = .seq (.block [.addSp .x29 0]) c ∧ j = .popPair .x29 .x30 16 ∧ P c
  | .icall _ _ b nx => FpIdle P b ∧ FpIdle P nx

/-- Whether every frame that saves a frame record is `framed`'s, and none is Go's. -/
def recordsOk : Prog isa → Bool
  | .block _ => true
  | .seq a b => recordsOk a && recordsOk b
  | .ite _ t e => recordsOk t && recordsOk e
  | .loop b _ => recordsOk b
  | .call _ b => recordsOk b
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) c) (.popPair .x29 .x30 16) => recordsOk c
  | .frame i b _ => !(isa.savesFp i || goPush i) && recordsOk b
  | .icall _ _ b nx => recordsOk b && recordsOk nx

theorem recordsOk_frame {i j : Instr} {b : Prog isa} (hi : (isa.savesFp i || goPush i) = false) (hb : recordsOk b = true) :
    recordsOk (.frame i b j) = true := by
  unfold recordsOk
  split <;> rename_i e <;> cases e
  · cases hi
  · rw [hi, hb]; rfl

theorem execBlock_fp : ∀ {is : List Instr} {s s' : State} {t : List Leak}, (∀ i ∈ is, isa.KeepsFp i) →
    execBlock isa is s = some (s', t) → s'.gpr .x29 = s.gpr .x29
  | [], _, _, _, _, h => by cases h; rfl
  | i :: is, s, s', t, hi, h => by
    simp only [execBlock] at h
    cases e : exec i s with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e] at h
      obtain ⟨⟨s₂, t₂⟩, h₂, h₃⟩ := Option.map_eq_some_iff.mp h
      cases h₃
      exact (execBlock_fp (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h₂).trans ((hi i (List.mem_cons_self ..)).exec _ _ e)

/-- A block, which finds the bytes `α` in none of its regions, with `j` records between the stack pointers. -/
theorem block_src {is : List Instr} {τ σ' : State} {p g : BitVec 64} {α : Ghost} {U : Nat → BitVec 64} {t : List Leak}
    {lo : Nat} (hfp : ∀ i ∈ is, isa.KeepsFp i) (hc : Clr lo p τ) (hα : Supp lo p α)
    {j : Nat} (hm : (is.all (fun i => plainI i || argI i) = true ∧ j < 1024 ∧ p = τ.sp + BitVec.ofNat 64 (16 * j)) ∨
      (j = 0 ∧ τ.sp = p ∧ τ.gpr .x29 = g))
    (h : execBlock isa is (τ.src p g α U) = some (σ', t)) :
    ∃ τ', execBlock isa (shifted j is) τ = some (τ', t) ∧ σ' = τ'.src p g α U ∧ τ'.unknowns = τ.unknowns ∧
      τ'.gpr .x29 = τ.gpr .x29 := by
  have hU : Unreached (fun x => α x ≠ none) 0 (τ.src p g α U) :=
    ⟨fun r hr x hx hn => hc r hr x hx (hα x hn), Nat.zero_le _,
      fun x hx => by simp only [Region.Contains] at hx; omega_using [hx]⟩
  obtain ⟨m, e, a⟩ := execBlock_unreached h hU (m := τ.mem) fun x hx => ov_eq (Classical.not_not.mp hx)
  have hs : (τ.src p g α U).withMem τ.mem = τ.tw p g U := rfl
  rw [hs] at e
  obtain ⟨-, -, hsp, hf⟩ := execBlock_regions h
  have hx : σ'.gpr .x29 = g := (execBlock_fp hfp h).trans (by simp only [State.src, State.tw, State.gh, ite_true])
  have hu : σ'.unknowns = U := (execBlock_unknowns h h).2.1
  have hback : (τ.tw p g U).tw τ.sp (τ.gpr .x29) τ.unknowns = τ := by
    have : (fun r => if r = Reg.x29 then τ.gpr .x29 else if r = Reg.x29 then g else τ.gpr r) = τ.gpr := by
      funext r; by_cases h : r = .x29
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h, ite_eq_right h]
    simp only [State.tw, this]
  refine ⟨(σ'.withMem m).tw τ.sp (τ.gpr .x29) τ.unknowns, ?_, ?_, rfl, by simp only [State.tw, ite_true]⟩
  · rcases hm with ⟨hm, hj, hp⟩ | ⟨rfl, rfl, rfl⟩
    · have := execBlock_shift (a := τ.sp) (f := τ.gpr .x29) (u := τ.unknowns) hj hm hp e
      rwa [hback, ← shifted_eq] at this
    · have := execBlock_unk (u := τ.unknowns) e
      have h₁ : (τ.tw τ.sp (τ.gpr .x29) U).unk τ.unknowns = τ := by
        have := src_self τ (fun _ => none) U
        have := congrArg (·.unk τ.unknowns) this
        exact this
      have h₂ : (σ'.withMem m).unk τ.unknowns = (σ'.withMem m).tw τ.sp (τ.gpr .x29) τ.unknowns := by
        have h₃ := src_self (σ'.withMem m) (fun _ => none) τ.unknowns
        have h₄ : (σ'.withMem m).sp = τ.sp := hsp
        have h₅ : (σ'.withMem m).gpr .x29 = τ.gpr .x29 := hx
        rw [h₄, h₅] at h₃
        exact h₃.symm
      rwa [h₁, h₂] at this
  · refine eq_src hsp hx hu (funext fun x => ?_) (fun r hr => ?_) rfl
    · by_cases hn : α x = none
      · rw [ov_eq hn]; exact a x (Classical.not_not.mpr hn)
      · have := hf x fun r hr hx => hc r (List.mem_append_right _ hr) x hx (hα x hn)
        rw [this]
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hn
        simp only [State.src, State.gh, ov, hv, Option.getD_some]
    · simp only [State.tw, hr, ite_false]; rfl

/-- The unknowns of a call instruction, then `U`. -/
def preCall (W U : Nat → BitVec 64) : Nat → BitVec 64 := fun n => if n < 4 then W n else U (n - 4)

theorem call_src {τ σ₁ : State} {p g : BitVec 64} {α : Ghost} {W U : Nat → BitVec 64} (hW : τ.unknowns = W)
    (h : isa.call (τ.src p g α (preCall W U)) = some σ₁) :
    ∃ τ₁, isa.call τ = some τ₁ ∧ σ₁ = τ₁.src p g α U ∧ τ₁.unknowns = (fun n => W (n + 4)) ∧ τ₁.sp = τ.sp ∧
      τ₁.gpr .x29 = τ.gpr .x29 ∧ τ₁.gpr .x30 = W 0 ∧ τ₁.rd = τ.rd ∧ τ₁.wr = τ.wr ∧ τ₁.syms = τ.syms := by
  subst hW
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [isa, call, Option.some.injEq] at h
  subst h
  refine eq_src rfl ?_ ?_ rfl (fun r hr => ?_) rfl
  · simp only [State.src, State.tw, State.gh, reduceCtorEq, ite_false, ite_true]
  · funext n
    simp only [State.src, State.gh, preCall, show ¬ (n + 4 < 4) by omega_using [], ite_false, Nat.add_sub_cancel]
  · simp only [State.src, State.tw, State.gh, preCall, hr, ite_false, show 0 < 4 by decide, show 1 < 4 by decide,
      show 2 < 4 by decide, ite_true]

/-! ## A block with data in a frame of its own -/

/-- `s` with another memory and other regions it may write, as well as `tw`'s. -/
def State.lf (s : State) (p g : BitVec 64) (m : Mem) (w : List Region) (U : Nat → BitVec 64) : State :=
  { s.tw p g U with mem := m, wr := w }

theorem exec_mw {i : Instr} (h : regI i = true) (s : State) (m : Mem) (w : List Region) :
    exec i { s with mem := m, wr := w } = (exec i s).map fun s => { s with mem := m, wr := w } := by
  have hr : ∀ sz r, ({ s with mem := m, wr := w } : State).read sz r = s.read sz r := fun _ _ => rfl
  have hc : ∀ c : CondCode, c.holds { s with mem := m, wr := w } = c.holds s := fun c => by cases c <;> rfl
  cases i
  case vop op =>
    have : op.eval { s with mem := m, wr := w } = op.eval s := by cases op <;> rfl
    simp only [exec, this, Option.map_map]; rfl
  all_goals try (cases h; done)
  all_goals try simp only [reduceExec, hr, hc, Option.map_some]
  all_goals try rfl
  case ccmp c | ccmpR c => split <;> [split <;> rfl; rfl]
  all_goals (rw [apply_ite (Option.map _)]; rfl)

theorem regI_plain {i : Instr} (h : regI i = true) : plainI i = true := by
  cases i <;> first | exact h | (cases h; done)

theorem exec_lf {i : Instr} (h : regI i = true) (s : State) (p g : BitVec 64) (m : Mem) (w : List Region) (U : Nat → BitVec 64) :
    exec i (s.lf p g m w U) = (exec i s).map (·.lf p g m w U) := by
  show exec i { s.tw p g U with mem := m, wr := w } = _
  rw [exec_mw h, exec_tw (regI_plain h), Option.map_map]; rfl

theorem tw_self (s : State) : s.tw s.sp (s.gpr .x29) s.unknowns = s := by
  have := src_self s (fun _ => none) s.unknowns
  exact this

theorem exec_regI {i : Instr} (h : regI i = true) {s s' : State} (e : exec i s = some s') :
    s'.mem = s.mem ∧ s'.wr = s.wr ∧ s'.rd = s.rd ∧ s'.sp = s.sp ∧ s'.unknowns = s.unknowns ∧ s'.gpr .x29 = s.gpr .x29 := by
  have h₁ := exec_mw h s s.mem s.wr
  have h₂ := exec_tw (a := s.sp) (f := s.gpr .x29) (u := s.unknowns) (regI_plain h) s
  rw [tw_self, e] at h₂
  have h₁ : some s' = some _ := e.symm.trans (h₁.trans (by rw [e]; rfl))
  have h₁ := Option.some.inj h₁
  have h₂ := Option.some.inj h₂
  exact ⟨congrArg (·.mem) h₁, congrArg (·.wr) h₁, (exec_regions e).1, exec_sp e, congrArg (·.unknowns) h₂,
    (congrArg (·.gpr .x29) h₂).trans (by simp only [State.tw, ite_true])⟩

/-- The addresses a block's instructions leak, from the stack pointer `a`, for those it leaks from another. -/
def leafTr (a : Addr) : List Instr → List Leak → List Leak
  | [], _ => []
  | .strSp _ off :: is, t => .addr (a + BitVec.ofNat 64 off) :: leafTr a is t.tail
  | .ldrSp _ off :: is, t => .addr (a + BitVec.ofNat 64 off) :: leafTr a is t.tail
  | .ldrTbl _ _ _ off _ _ :: is, t => .addr (BitVec.ofNat 64 off) :: leafTr a is t.tail
  | _ :: is, t => leafTr a is t

theorem addrs_regI {i : Instr} (h : regI i = true) (s : State) (a : Addr) (is : List Instr) (t : List Leak) :
    leafTr a (i :: is) ((addrs i s).map .addr ++ t) = (addrs i s).map .addr ++ leafTr a is t := by
  cases i <;> first | rfl | (cases h; done)

theorem addrs_lf {i : Instr} (h : regI i = true) (s s' : State) : addrs i s = addrs i s' := by
  cases i <;> first | rfl | (cases h; done)

theorem leafBlock_cons {n : Nat} {S : List Nat} {i : Instr} {is : List Instr} (h : leafBlock n S (i :: is) = true) :
    (∃ t off, i = .strSp t off ∧ t.isFp = false ∧ off + 8 ≤ n ∧ leafBlock n (if S.contains off then S else off :: S) is = true) ∨
    (∃ t off, i = .ldrSp t off ∧ t.isFp = false ∧ off ∈ S ∧ leafBlock n S is = true) ∨
    (regI i = true ∧ leafBlock n S is = true) := by
  cases i
  case strSp t off =>
    simp only [leafBlock, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact .inl ⟨t, off, rfl, h.1.1, h.1.2, h.2⟩
  case ldrSp t off =>
    simp only [leafBlock, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
    exact .inr (.inl ⟨t, off, rfl, h.1.1, h.1.2, h.2⟩)
  all_goals exact .inr (.inr (Bool.and_eq_true_iff.mp h))

theorem write_lf {s : State} {d : Reg} (h : d.isFp = false) (x : BitVec 64) (p g : BitVec 64) (m : Mem) (w : List Region)
    (U : Nat → BitVec 64) : (s.lf p g m w U).write .x d x = (s.write .x d x).lf p g m w U := by
  have := write_tw (a := p) (f := g) (u := U) (s := s) (sz := .x) h x
  exact congrArg (fun s : State => { s with mem := m, wr := w }) this

/-- The words written at offsets in the two frames. -/
def SlotsEq (n : Nat) (p a : Addr) (S : List Nat) (m m' : Mem) : Prop :=
  ∀ o ∈ S, o % 8 = 0 ∧ o + 8 ≤ n ∧ m.read (p + BitVec.ofNat 64 o) 8 = m'.read (a + BitVec.ofNat 64 o) 8

theorem SlotsEq.write {n : Nat} {p a : Addr} {S : List Nat} {m m' : Mem} (h : SlotsEq n p a S m m') (hp : p.toNat + n < 2 ^ 64)
    (ha : a.toNat + n < 2 ^ 64) {o : Nat} (ho : o % 8 = 0) (hn : o + 8 ≤ n) (v : BitVec 64) :
    SlotsEq n p a (if S.contains o then S else o :: S) (m.write (p + BitVec.ofNat 64 o) 8 v)
      (m'.write (a + BitVec.ofNat 64 o) 8 v) := by
  have key : ∀ q ∈ o :: S, q % 8 = 0 ∧ q + 8 ≤ n ∧ (m.write (p + BitVec.ofNat 64 o) 8 v).read (p + BitVec.ofNat 64 q) 8 =
      (m'.write (a + BitVec.ofNat 64 o) 8 v).read (a + BitVec.ofNat 64 q) 8 := fun q hq => by
    by_cases hqo : q = o
    · subst hqo
      exact ⟨ho, hn, by rw [read_write_self, read_write_self]⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h q ((List.mem_cons.mp hq).resolve_left hqo)
      refine ⟨h₁, h₂, ?_⟩
      have hs : ∀ (b : Addr), b.toNat + n < 2 ^ 64 → Mem.Sep (b + BitVec.ofNat 64 q) 8 (b + BitVec.ofNat 64 o) 8 := fun b hb =>
        VG.Offset.sep b (by omega_using [ho, h₁, hqo]) (by omega_using [hb, h₂]) (by omega_using [hb, hn])
      rw [Mem.read_write_sep (hs p hp) (by decide), Mem.read_write_sep (hs a ha) (by decide), h₃]
  split
  · exact fun q hq => key q (List.mem_cons_of_mem _ hq)
  · exact key

theorem load_in {s : State} {b : Addr} {n o : Nat} (h : ⟨b, n⟩ ∈ s.wr) (hb : b.toNat + n < 2 ^ 64) (ho : o + 8 ≤ n) :
    s.load (b + BitVec.ofNat 64 o) 8 = some (s.mem.read (b + BitVec.ofNat 64 o) 8) :=
  ite_eq_left ⟨_, List.mem_append_right _ h, VG.Offset.contains_base _ ho (by omega_using [ho, hb])⟩

theorem store_in {s : State} {b : Addr} {n o : Nat} (h : ⟨b, n⟩ ∈ s.wr) (hb : b.toNat + n < 2 ^ 64) (ho : o + 8 ≤ n) (v : BitVec 64) :
    s.store (b + BitVec.ofNat 64 o) 8 v = some { s with mem := s.mem.write (b + BitVec.ofNat 64 o) 8 v } :=
  ite_eq_left ⟨_, h, VG.Offset.contains_base _ ho (by omega_using [ho, hb])⟩

theorem write_out {m : Mem} {b x : Addr} {n o : Nat} (hb : b.toNat + n < 2 ^ 64) (ho : o + 8 ≤ n) (v : BitVec 64)
    (hx : ¬ (x - b).toNat < n) : m.write (b + BitVec.ofNat 64 o) 8 v x = m x := by
  refine ite_eq_right fun h => hx ?_
  bv_omega

/-- The block, from another stack pointer. -/
theorem leaf_src {n : Nat} {p a g : BitVec 64} {U : Nat → BitVec 64} {w : List Region} (hp : p.toNat + n < 2 ^ 64)
    (ha : a.toNat + n < 2 ^ 64) (hw : ⟨p, n⟩ ∈ w) : ∀ {is : List Instr} {S : List Nat} {τ σ₂ : State} {m : Mem} {t : List Leak},
    leafBlock n S is = true → τ.sp = a → ⟨a, n⟩ ∈ τ.wr → SlotsEq n p a S m τ.mem →
    execBlock isa is (τ.lf p g m w U) = some (σ₂, t) →
    ∃ τ₂ m₂, execBlock isa is τ = some (τ₂, leafTr a is t) ∧ σ₂ = τ₂.lf p g m₂ w U ∧ τ₂.sp = a ∧ τ₂.wr = τ.wr ∧
      τ₂.unknowns = τ.unknowns ∧ τ₂.gpr .x29 = τ.gpr .x29 ∧ (∀ x, ¬ (x - p).toNat < n → m₂ x = m x) ∧
      ∀ x, ¬ (x - a).toNat < n → τ₂.mem x = τ.mem x
  | [], _, τ, _, m, _, _, hs, _, _, h => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨τ, m, by rw [execBlock]; rfl, h.1.symm, hs, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | i :: is, S, τ, σ₂, m, t, hl, hs, hr, hS, h => by
    rw [execBlock] at h
    obtain ⟨σ₁, e⟩ : ∃ σ₁, isa.exec i (τ.lf p g m w U) = some σ₁ := by
      cases e : isa.exec i (τ.lf p g m w U) with
      | none => rw [e] at h; cases h
      | some σ₁ => exact ⟨σ₁, rfl⟩
    rw [e] at h
    obtain ⟨⟨q, t₁⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp h
    cases h₂
    -- The rest, from the state after the first instruction.
    have rest : ∀ {τ₁ : State} {m₁ : Mem} {S₁ : List Nat} {l : List Leak}, isa.exec i τ = some τ₁ → σ₁ = τ₁.lf p g m₁ w U →
        leafBlock n S₁ is = true → τ₁.sp = a → τ₁.wr = τ.wr → τ₁.unknowns = τ.unknowns → τ₁.gpr .x29 = τ.gpr .x29 →
        SlotsEq n p a S₁ m₁ τ₁.mem → (∀ x, ¬ (x - p).toNat < n → m₁ x = m x) → (∀ x, ¬ (x - a).toNat < n → τ₁.mem x = τ.mem x) →
        l = (addrs i τ).map .addr → leafTr a (i :: is) ((addrs i (τ.lf p g m w U)).map .addr ++ t₁) = l ++ leafTr a is t₁ →
        ∃ τ₂ m₂, execBlock isa (i :: is) τ = some (τ₂, leafTr a (i :: is) ((addrs i (τ.lf p g m w U)).map .addr ++ t₁)) ∧
          q = τ₂.lf p g m₂ w U ∧ τ₂.sp = a ∧ τ₂.wr = τ.wr ∧ τ₂.unknowns = τ.unknowns ∧ τ₂.gpr .x29 = τ.gpr .x29 ∧
          (∀ x, ¬ (x - p).toNat < n → m₂ x = m x) ∧ ∀ x, ¬ (x - a).toNat < n → τ₂.mem x = τ.mem x := by
      intro τ₁ m₁ S₁ l e₁ hσ hl₁ h₂ h₃ h₄ h₅ hS₁ h₆ h₇ hl hq
      subst hσ
      obtain ⟨τ₂, m₂, e₂, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := leaf_src hp ha hw hl₁ h₂ (h₃ ▸ hr) hS₁ h₁
      refine ⟨τ₂, m₂, ?_, k₁, k₂, k₃.trans h₃, k₄.trans h₄, k₅.trans h₅, fun x hx => (k₆ x hx).trans (h₆ x hx),
        fun x hx => (k₇ x hx).trans (h₇ x hx)⟩
      rw [execBlock, e₁]; simp only [e₂, Option.map_some, hq, hl]
    rcases leafBlock_cons hl with ⟨r, off, rfl, hf, ho, hl⟩ | ⟨r, off, rfl, hf, ho, hl⟩ | ⟨hi, hl⟩
    · simp only [isa, reduceExec] at e
      split at e <;> [rename_i ho'; cases e]
      have hg : (τ.lf p g m w U).read .x r = τ.read .x r := read_tw (a := p) (u := U) hf
      rw [hg, show (τ.lf p g m w U).sp = p from rfl, store_in (s := τ.lf p g m w U) hw hp ho] at e
      cases e
      refine rest (τ₁ := { τ with mem := τ.mem.write (a + BitVec.ofNat 64 off) 8 ((τ.read .x r).setWidth 64) })
        (m₁ := m.write (p + BitVec.ofNat 64 off) 8 ((τ.read .x r).setWidth 64)) ?_ rfl hl hs rfl rfl rfl (hS.write hp ha ho'.1 ho _)
        (fun x hx => write_out hp ho _ hx) (fun x hx => write_out ha ho _ hx) (l := [.addr (a + BitVec.ofNat 64 off)]) ?_ rfl
      · simp only [isa, reduceExec]
        exact (ite_eq_left ho').trans ((congrArg (fun q => τ.store (q + _) 8 _) hs).trans (store_in hr ha ho _))
      · simp only [addrs, hs, List.map_cons, List.map_nil]
    · obtain ⟨-, ho₂, ho₃⟩ := hS off ho
      simp only [isa, reduceExec] at e
      split at e <;> [rename_i ho'; cases e]
      rw [show (τ.lf p g m w U).sp = p from rfl, load_in (s := τ.lf p g m w U) hw hp ho₂] at e
      simp only [Option.map_some, Option.some.injEq] at e
      rw [show (τ.lf p g m w U).mem = m from rfl, ho₃, write_lf hf] at e
      refine rest (τ₁ := τ.write .x r (BitVec.setWidth 64 (τ.mem.read (a + BitVec.ofNat 64 off) 8))) ?_ e.symm hl hs rfl rfl ?_ hS (fun _ _ => rfl)
        (fun _ _ => rfl) (l := [.addr (a + BitVec.ofNat 64 off)]) ?_ rfl
      · simp only [isa, reduceExec]
        rw [ite_eq_left ho', hs, load_in hr ha ho₂, Option.map_some]
      · have : Reg.x29 ≠ r := by rintro rfl; cases hf
        simp only [State.write, this, ite_false]
      · simp only [addrs, hs, List.map_cons, List.map_nil]
    · have e' : exec i (τ.lf p g m w U) = some σ₁ := e
      rw [exec_lf hi] at e'
      obtain ⟨τ₁, e₁, rfl⟩ := Option.map_eq_some_iff.mp e'
      obtain ⟨j₁, j₂, -, j₄, j₅, j₆⟩ := exec_regI hi e₁
      exact rest e₁ rfl hl (j₄.trans hs) j₂ j₅ j₆ (j₁ ▸ hS) (fun _ _ => rfl) (fun _ _ => by rw [j₁]) rfl
        (by rw [addrs_regI hi, addrs_lf hi _ τ])


/-! ## Code with frame records in the functions it calls -/

/-- `c'` is `c` with `j` records between its stack pointer and that of `c`, and
some of the functions called that are `plain` save a frame record, in a frame of
Go's with `go`. -/
inductive Recs (fr : Frames) (lf : Bool) : Nat → Prog isa → Prog isa → Prop
  | block {j} (is) : Recs fr lf j (.block is) (.block (shifted j is))
  | seq {j a a' b b'} : Recs fr lf j a a' → Recs fr lf j b b' → Recs fr lf j (.seq a b) (.seq a' b')
  | ite {j c t t' e e'} : Recs fr lf j t t' → Recs fr lf j e e' → Recs fr lf j (.ite c t e) (.ite c t' e')
  | loop {j b b' c} : Recs fr lf j b b' → Recs fr lf j (.loop b c) (.loop b' c)
  | call {j n b b'} : isLeaf b = false → Recs fr lf j b b' → Recs fr lf j (.call n b) (.call n b')
  | leaf {j n b} : isLeaf b = true → Recs fr lf j (.call n b) (.call n b)
  | callRec {j n b b'} : plain b fr lf = true → j + 1 < 1024 → Recs fr lf (j + 1) b b' → Recs fr lf j (.call n b) (.call n (framedAs fr b'))
  | frame {j i b b' k} : Recs fr lf j b b' → Recs fr lf j (.frame i b k) (.frame i b' k)
  | icall {j i n b b' x x'} : Recs fr lf j b b' → Recs fr lf j x x' → Recs fr lf j (.icall i n b x) (.icall i n b' x')
  | icallRec {j i n b b' x x'} : plain b fr lf = true → j + 1 < 1024 → Recs fr lf (j + 1) b b' → Recs fr lf j x x' →
      Recs fr lf j (.icall i n b x) (.icall i n (framedAs fr b') x')

theorem recordNone_recs {fr : Frames} {lf : Bool} {j : Nat} : ∀ c, Recs fr lf j c (recordNone j c)
  | .block _ => .block _
  | .seq a b => .seq (recordNone_recs a) (recordNone_recs b)
  | .ite _ t e => .ite (recordNone_recs t) (recordNone_recs e)
  | .loop b _ => .loop (recordNone_recs b)
  | .frame _ b _ => .frame (recordNone_recs b)
  | .call _ b => by
    simp only [recordNone]
    cases h : isLeaf b with
    | false => exact .call h (recordNone_recs b)
    | true => exact .leaf h
  | .icall _ _ b nx => .icall (recordNone_recs b) (recordNone_recs nx)

theorem recordNone_zero : ∀ c, recordNone 0 c = c
  | .block _ => rfl
  | .seq a b | .ite _ a b | .icall _ _ a b => by rw [recordNone, recordNone_zero a, recordNone_zero b]
  | .loop b _ | .frame _ b _ => by rw [recordNone, recordNone_zero b]
  | .call _ b => by rw [recordNone, recordNone_zero b, ite_self]

theorem Recs.refl {fr : Frames} {lf : Bool} (c : Prog isa) : Recs fr lf 0 c c := by
  have := recordNone_recs (fr := fr) (lf := lf) (j := 0) c
  rwa [recordNone_zero] at this

/-- A function called by `plain` code is `plain`, or in a frame that holds its frame record already, or a block with data
in a frame of its own. -/
theorem plain_call {fr : Frames} {lf : Bool} {n : String} {b : Prog isa} (h : plain (.call n b) fr lf = true) :
    plain b fr lf = true ∨ (fr = .rust ∧ ((∃ c, b = framed c ∧ plain c fr lf = true) ∨ (lf = true ∧ leafOk b = true))) := by
  unfold plain at h
  split at h <;> rename_i e <;> cases e
  · rw [Bool.and_eq_true, Frames.isRust_eq_true] at h; exact .inr ⟨h.1, .inl ⟨_, rfl, h.2⟩⟩
  · rw [Bool.and_eq_true, Bool.and_eq_true, Frames.isRust_eq_true] at h; exact .inr ⟨h.1.1, .inr ⟨h.1.2, h.2⟩⟩
  · exact .inl h

theorem plain_icall {fr : Frames} {lf : Bool} {i : Instr} {n : String} {b nx : Prog isa} (h : plain (.icall i n b nx) fr lf = true) :
    plainT i = true ∧ (plain b fr lf = true ∨ (fr = .rust ∧ ∃ c, b = framed c ∧ plain c fr lf = true)) ∧ plain nx fr lf = true := by
  unfold plain at h
  split at h <;> rename_i e <;> cases e
  · simp only [Bool.and_eq_true, Frames.isRust_eq_true] at h; exact ⟨h.1.1, .inr ⟨h.1.2.1, _, rfl, h.1.2.2⟩, h.2⟩
  · simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, .inl h.1.2, h.2⟩

/-- Code whose functions called have only frames of Go's has only those. -/
theorem Recs.tight {fr : Frames} {lf : Bool} {j : Nat} {c c' : Prog isa} (h : Recs fr lf j c c') : fr = .go → plain c fr lf = true → VG.AArch64.tight c' = true := by
  induction h with
  | block => exact fun _ _ => rfl
  | seq _ _ ih₁ ih₂ =>
    intro hg hp
    (unfold_step plain at hp; simp only [Bool.and_eq_true] at hp)
    simp only [VG.AArch64.tight, ih₁ hg hp.1, ih₂ hg hp.2, Bool.and_self]
  | ite _ _ ih₁ ih₂ =>
    intro hg hp
    (unfold_step plain at hp; simp only [Bool.and_eq_true] at hp)
    simp only [VG.AArch64.tight, ih₁ hg hp.1.2, ih₂ hg hp.2, Bool.and_self]
  | loop _ ih => exact fun hg hp => ih hg (Bool.and_eq_true_iff.mp hp).2
  | call _ _ ih => exact fun hg hp => ih hg ((plain_call hp).resolve_right fun h => by rw [hg] at h; cases h.1)
  | leaf hl =>
    intro hg hp
    rcases plain_call hp with h | h
    · unfold isLeaf at hl
      split at hl
      · cases h
      · cases hl
    · rw [hg] at h; cases h.1
  | callRec => rintro rfl _; rfl
  | frame => exact fun _ hp => by cases hp
  | icall _ _ ih₁ ih₂ =>
    intro hg hp
    have hp := plain_icall hp
    simp only [VG.AArch64.tight, ih₁ hg (hp.2.1.resolve_right fun h => by rw [hg] at h; cases h.1), ih₂ hg hp.2.2, Bool.and_self]
  | icallRec _ _ _ _ _ ih₂ =>
    rintro rfl hp
    simp only [framedAs, goFramed, VG.AArch64.tight, ih₂ rfl (plain_icall hp).2.2, Bool.and_self]

/-- The frame pointer comes back, from a state with room for the frames. -/
theorem Exec.fpIdle {P : Prog isa → Prop} {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c s t s') :
    FpIdle P c → Room (16 * c.aarch64Depth) s → s'.gpr .x29 = s.gpr .x29 := by
  have hcall : ∀ {s s₁ s₂ s' : State}, isa.call s = some s₁ → isa.ret s₁ s₂ = some s' → s₂.gpr .x29 = s₁.gpr .x29 →
      s'.gpr .x29 = s.gpr .x29 := fun hc hr h => by
    obtain ⟨-, hr⟩ := Option.ite_none_right_eq_some.mp hr
    cases hr
    exact h.trans ((call_eq hc).2.2.2.2 _ (by decide))
  induction e with
  | block h => exact fun hi _ => execBlock_fp hi h
  | seq x _ ih₁ ih₂ =>
    intro h hr
    simp only [Code.aarch64Depth] at hr
    obtain ⟨-, w, p⟩ := Exec.rdwr x
    exact (ih₂ h.2 ((hr.mono (by omega_using [])).congr w p)).trans (ih₁ h.1 (hr.mono (by omega_using [])))
  | iteT _ _ ih => exact fun h hr => ih h.1 (hr.mono (by simp only [Code.aarch64Depth]; omega_using []))
  | iteF _ _ ih => exact fun h hr => ih h.2 (hr.mono (by simp only [Code.aarch64Depth]; omega_using []))
  | loopExit _ _ ih => exact fun h hr => ih h hr
  | loopNext x _ _ ih₁ ih₂ =>
    intro h hr
    obtain ⟨-, w, p⟩ := Exec.rdwr x
    exact (ih₂ h (hr.congr w p)).trans (ih₁ h hr)
  | call hc _ hr' ih => exact fun h hr => hcall hc hr' (ih h (hr.congr (call_eq hc).2.1 (call_eq hc).2.2.1))
  | frame hp x hq ih =>
    rintro (h | ⟨c, rfl, rfl, rfl, -⟩) hr
    · exact (h.2.2.1.pop _ _ _ hq).trans ((ih h.2.2.2.1 (Room.push hp (hr.mono (by simp only [Code.aarch64Depth]; omega_using [])))).trans (h.2.1.push _ _ hp))
    · exact Exec.fp_record (.frame hp x hq) (hr.mono (by simp only [Code.aarch64Depth, Instr.frameUnits]; omega_using []))
  | icall _ hc _ hr' ih =>
    intro h hr
    simp only [Code.aarch64Depth] at hr
    exact hcall hc hr' (ih h.1 ((hr.mono (by omega_using [])).congr (call_eq hc).2.1 (call_eq hc).2.2.1))
  | icallNext _ _ _ ih => exact fun h hr => ih h.2 (hr.mono (by simp only [Code.aarch64Depth]; omega_using []))

/-- `β` says every byte from `a` to below `p`, where frames other than Go's are: a
function without records may save there its own, and so must be told what the
bytes are to be once it has released them. -/
def Tot (fr : Frames) (lf : Bool) (lo : Nat) (a p : Addr) (β : Ghost) : Prop :=
  fr = .rust → ∀ x : Addr, (if lf = true then lo else a.toNat) ≤ x.toNat → x.toNat < p.toNat → β x ≠ none

/-- What the runs of `c` from `σ₀`'s stack pointer with the trace `t` say of
`c'`: from the stack pointer `a`, `j` records below it, with room above `lo` for its frames, it has
one trace `t'`, and uses `k` unknowns; and for unknowns `W`, there are unknowns
and bytes below the stack pointer with which `c` runs as `c'` does with `W`, but
for the bytes `β` and the unknowns `V` that it is to end with. -/
def Sim (fr : Frames) (lf : Bool) (j : Nat) (c c' : Prog isa) (σ₀ : State) (t : List Leak) : Prop :=
  ∀ (lo : Nat) (a : Addr), lo + 16 * c'.aarch64Depth ≤ a.toNat → a.toNat + 16 * j = σ₀.sp.toNat → j < 1024 →
    (j ≠ 0 ∨ lf = true → plain c fr lf = true) →
    ∃ t' k, ∀ (f g : BitVec 64) (W V : Nat → BitVec 64) (β : Ghost), (j = 0 → f = g) → Supp lo σ₀.sp β → Tot fr lf lo a σ₀.sp β →
      ∃ U α, Supp lo σ₀.sp α ∧ Tot fr lf lo a σ₀.sp α ∧ ∀ τ σ', τ.sp = a → τ.gpr .x29 = f → τ.unknowns = W → Clr lo σ₀.sp τ →
        (∀ n ∈ inames c, σ₀.syms n = τ.syms n) → Exec isa c (τ.src σ₀.sp g α U) t σ' →
        ∃ τ', Exec isa c' τ t' τ' ∧ σ' = τ'.src σ₀.sp g β V ∧ τ'.unknowns = (fun m => W (m + k)) ∧
          τ'.gpr .x29 = f

/-- `Sim` for a function called, which returns with the link register, `r`, it
is called with, from the stack pointer `a`, with room above `lo`. -/
def SimR (fr : Frames) (lf : Bool) (j : Nat) (b b' : Prog isa) (σ₀ : State) (t : List Leak) (lo : Nat) (a : Addr) : Prop :=
  ∃ t' k, ∀ (f g r : BitVec 64) (W V : Nat → BitVec 64) (β : Ghost), (j = 0 → f = g) → Supp lo σ₀.sp β → Tot fr lf lo a σ₀.sp β →
    ∃ U α, Supp lo σ₀.sp α ∧ Tot fr lf lo a σ₀.sp α ∧ ∀ τ σ', τ.sp = a → τ.gpr .x29 = f → τ.gpr .x30 = r → τ.unknowns = W →
      Clr lo σ₀.sp τ → (∀ n ∈ inames b, σ₀.syms n = τ.syms n) → Exec isa b (τ.src σ₀.sp g α U) t σ' → σ'.gpr .x30 = r →
      ∃ τ', Exec isa b' τ t' τ' ∧ σ' = τ'.src σ₀.sp g β V ∧ τ'.unknowns = (fun m => W (m + k)) ∧ τ'.gpr .x29 = f

theorem src_x30 (s : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) : (s.src p g α U).gpr .x30 = s.gpr .x30 := by
  simp only [State.src, State.tw, State.gh, reduceCtorEq, ite_false]

theorem Sim.toR {fr : Frames} {lf : Bool} {j : Nat} {b b' : Prog isa} {σ₀ : State} {t : List Leak} (h : Sim fr lf j b b' σ₀ t) {lo : Nat} {a : Addr}
    (hlo : lo + 16 * b'.aarch64Depth ≤ a.toNat) (ha : a.toNat + 16 * j = σ₀.sp.toNat) (hj : j < 1024)
    (hp : j ≠ 0 ∨ lf = true → plain b fr lf = true) : SimR fr lf j b b' σ₀ t lo a := by
  obtain ⟨t', k, h⟩ := h lo a hlo ha hj hp
  refine ⟨t', k, fun f g r W V β hfg hβ hT => ?_⟩
  obtain ⟨U, α, hα, hα', h⟩ := h f g W V β hfg hβ hT
  exact ⟨U, α, hα, hα', fun τ σ' h₁ h₂ _ h₃ h₄ h₅ e _ => h τ σ' h₁ h₂ h₃ h₄ h₅ e⟩

theorem Clr.congr {lo : Nat} {p : Addr} {s s' : State} (h : Clr lo p s) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr) :
    Clr lo p s' := by
  unfold Clr; rw [hr, hw]; exact h

/-- What the released record leaves in its bytes. -/
def recordBytes (a f r : BitVec 64) (W : Nat → BitVec 64) : Mem :=
  lose ((Mem.write (fun _ => 0) a 8 f).write (a + 8) 8 r) a 16 W

/-- `β`, but the bytes of the record at `a` as it leaves them. -/
def overRecord (β : Ghost) (a f r : BitVec 64) (W : Nat → BitVec 64) : Ghost := fun x =>
  if (Region.mk a 16).Contains x 1 then some ((β x).getD (recordBytes a f r W x)) else β x

theorem recordBytes_eq {fr : Frames} {s : State} {a : Addr} (ha : s.sp - BitVec.ofNat 64 (recOff fr) = a)
    (W : Nat → BitVec 64) {x : Addr} (hx : (Region.mk a 16).Contains x 1) :
    lose (withRecordAs fr s) (s.sp - BitVec.ofNat 64 (recOff fr)) 16 W x = recordBytes a (s.gpr .x29) (s.gpr .x30) W x := by
  subst ha
  have hx' : (x - (s.sp - BitVec.ofNat 64 (recOff fr))).toNat < 16 := hx
  have : withRecordAs fr s x = (Mem.write (fun _ => 0) (s.sp - BitVec.ofNat 64 (recOff fr)) 8 (s.gpr .x29)).write
      (s.sp - BitVec.ofNat 64 (recOff fr) + 8) 8 (s.gpr .x30) x := by
    simp only [withRecordAs, Mem.write]
    by_cases h₁ : (x - (s.sp - BitVec.ofNat 64 (recOff fr) + 8)).toNat < 8
    · simp only [h₁, ite_true]
    · have h₂ : (x - (s.sp - BitVec.ofNat 64 (recOff fr))).toNat < 8 := by bv_omega
      simp only [h₁, h₂, ite_true, ite_false]
  simp only [recordBytes, lose, this]

/-- How many units of 16 bytes `framedAs` takes. -/
def recUnits : Frames → Nat
  | .rust => 1
  | .go => 2

theorem depth_framedAs (fr : Frames) (c : Prog isa) : (framedAs fr c).aarch64Depth = c.aarch64Depth + recUnits fr := by
  cases fr
  · rw [framedAs, framed, Code.aarch64Depth, Code.aarch64Depth, Code.aarch64Depth, Nat.zero_max]; rfl
  · rw [framedAs, goFramed, Code.aarch64Depth, Code.aarch64Depth, Code.aarch64Depth, Code.aarch64Depth, Nat.zero_max]; rfl

/-- `b` run as `b'` in a frame that holds a frame record, if `b` is `plain`,
from a state whose link register is `r`, which `b` returns with. -/
theorem Sim.wrap {fr : Frames} {lf : Bool} {j : Nat} {b b' : Prog isa} {σ₀ : State} {t : List Leak} (h : Sim fr lf (j + 1) b b' σ₀ t) (hp : plain b fr lf = true)
    (ht : fr = .go → tight b' = true) {lo : Nat} {a : Addr}
    (hlo : lo + 16 * (framedAs fr b').aarch64Depth ≤ a.toNat) (ha : a.toNat + 16 * j = σ₀.sp.toNat) (hj : j + 1 < 1024) :
    SimR fr lf j b (framedAs fr b') σ₀ t lo a := by
  have h30 := src_x30
  rw [depth_framedAs] at hlo
  have hu : recOff fr ≤ 16 * recUnits fr ∧ 16 ≤ recOff fr := by cases fr <;> decide
  have hoff : recOff fr ≤ a.toNat := by omega_using [hlo, hu]
  have ha' : (a - BitVec.ofNat 64 16).toNat = a.toNat - 16 := toNat_sub_ofNat' (by omega_using [hoff, hu])
  have hb : (a - BitVec.ofNat 64 (recOff fr)).toNat = a.toNat - recOff fr := toNat_sub_ofNat' hoff
  have hsz := a.isLt
  obtain ⟨t', k, h⟩ := h lo (a - BitVec.ofNat 64 16) (by
    rw [ha']; have : 1 ≤ recUnits fr := by cases fr <;> decide
    omega_using [hlo, this]) (by rw [ha']; omega_using [ha, hoff, hu]) hj fun _ => hp
  refine ⟨openLeak fr a ++ t' ++ closeLeak fr a, k + recShift fr, fun f g r W V β _ hβ hT => ?_⟩
  have hrec : ∀ x, (Region.mk (a - BitVec.ofNat 64 (recOff fr)) 16).Contains x 1 → lo ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat := fun x hx => by
    have hx : (x - (a - BitVec.ofNat 64 (recOff fr))).toNat < 16 := hx
    have : x.toNat < a.toNat ∧ a.toNat - recOff fr ≤ x.toNat := by
      rw [← hb]; bv_omega
    omega_using [this, ha, hlo, hu]
  obtain ⟨U, α, hα, hα', h⟩ := h (a - BitVec.ofNat 64 (recOff fr)) g W V
    (overRecord β (a - BitVec.ofNat 64 (recOff fr)) f r (fun m => W (m + k))) (fun h => absurd h (Nat.succ_ne_zero j)) (fun x hx => by
      by_cases hr : (Region.mk (a - BitVec.ofNat 64 (recOff fr)) 16).Contains x 1
      · exact hrec x hr
      · simp only [overRecord, hr, ite_false] at hx; exact hβ x hx) (fun hg x hx hx' => by
      subst hg
      have hx : (if lf = true then lo else a.toNat - 16) ≤ x.toNat := by rw [← ha']; exact hx
      by_cases hr : (Region.mk (a - BitVec.ofNat 64 (recOff .rust)) 16).Contains x 1
      · simp only [overRecord, hr, ite_true]; exact Option.some_ne_none _
      · simp only [overRecord, hr, ite_false]
        refine hT rfl x ?_ hx'
        cases lf with
        | true => exact hx
        | false =>
          simp only [Region.Contains, recOff, Bool.false_eq_true, ite_false] at hr hb hx ⊢
          bv_omega)
  refine ⟨U, α, hα, fun hg x hx hx' => hα' hg x (by
    cases lf with
    | true => exact hx
    | false => simp only [Bool.false_eq_true, ite_false] at hx ⊢; rw [ha']; omega_using [hx]) hx', fun τ σ' h₁ h₂ hx₀ h₃ h₄ h₅ he hx => ?_⟩
  have hin : (innerAs fr τ).src σ₀.sp g α U = τ.src σ₀.sp g α U := by
    refine eq_src rfl (by simp only [State.src, State.tw, State.gh, ite_true]) rfl rfl (fun r hr => ?_) rfl
    simp only [State.src, State.tw, State.gh, innerAs, hr, ite_false]
  rw [← hin] at he
  obtain ⟨u, e, rfl, h₆, h₇⟩ := h (innerAs fr τ) σ' (by show _ - _ = _; rw [h₁]) (by simp only [innerAs, ite_true]; rw [h₁]) h₃
    (h₄.congr rfl rfl) h₅ he
  have hdis : ∀ r ∈ τ.rd ++ τ.wr, (recordAs fr τ).Disjoint r := fun r hr x hx hx' =>
    h₄ r hr x hx' (hrec x (by rw [← h₁]; exact hx))
  obtain ⟨m, e₂, hmem⟩ := framedAs_run ht (by
    rw [h₁]; cases fr
    · exact .inr ⟨rfl, hoff⟩
    · refine .inl ?_
      have : recUnits .go = 2 := rfl
      omega_using [hlo, this]) hdis e
  obtain ⟨r₁, r₂, r₃⟩ := Exec.rdwr e
  have hx' : u.gpr .x30 = r := by rw [h30] at hx; exact hx
  rw [h₁] at e₂
  refine ⟨_, e₂, ?_, ?_, ?_⟩
  · refine eq_src rfl (by simp only [State.src, State.tw, State.gh, ite_true]) rfl (funext fun x => ?_) (fun r hr => ?_) ?_
    · show ov _ u.mem x = ov β m x
      by_cases hr : (Region.mk (a - BitVec.ofNat 64 (recOff fr)) 16).Contains x 1
      · have hr' : (recordAs fr τ).Contains x 1 := by simp only [recordAs, h₁]; exact hr
        simp only [ov, overRecord, hr, ite_true, Option.getD_some]
        rw [hmem, ite_eq_left hr', recordBytes_eq (by rw [h₁]) _ hr, h₂, hx₀, h₆]
      · have hr' : ¬ (recordAs fr τ).Contains x 1 := by simp only [recordAs, h₁]; exact hr
        simp only [ov, overRecord, hr, ite_false]
        rw [hmem, ite_eq_right hr']
    · simp only [State.src, State.tw, State.gh, framedEndAs, hr, ite_false]
      by_cases hq : r = .x30
      · rw [ite_eq_left hq, hq, hx', hx₀]
      · rw [ite_eq_right hq]
    · simp only [State.src, State.tw, State.gh, framedEndAs, r₁, r₂]; rfl
  · funext m; show u.unknowns (m + recShift fr) = _; rw [h₆]; exact congrArg W (by omega_using [])
  · simp only [framedEndAs, reduceCtorEq, ite_false, ite_true]; exact h₂

/-- `mixU`'s unknowns leave in a frame the bytes `β` says. -/
theorem lose_mix_some {β : Ghost} {a : Addr} {n : Nat} {W V : Nat → BitVec 64} (hn : n % 8 = 0)
    (ha : a.toNat + n < 2 ^ 64) (hβ : ∀ x, β x ≠ none → x.toNat < a.toNat + n) (m : Mem) {x : Addr} (hx : (x - a).toNat < n)
    (hx' : β x ≠ none) : lose m a n (mixU β a n W V) x = (β x).getD 0 := by
  have h := congrFun (lose_mix (m := m) (W := W) (V := V) hn ha hβ) x
  have h₁ : ov (β.below a) m x = m x := ov_eq (Ghost.below_none (by bv_omega))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hx'
  simp only [ov, hb, Option.getD_some] at h ⊢
  rw [← h]
  simp only [lose, hx, ite_true]
  split
  · exact h₁.symm
  · rfl

/-- The frame record of a function called that saves one, above whose stack
pointer the other's has more. -/
theorem Sim.inFrame {lf : Bool} {j : Nat} {c c' : Prog isa} {σ₀ σ₀' : State} {t : List Leak}
    (h : ∀ {s s' : State} {t : List Leak}, Exec isa c s t s' → Sim .rust lf j c c' s t) (e₀ : Exec isa (framed c) σ₀ t σ₀')
    (hp : plain c .rust lf = true) (hj₀ : j ≠ 0 ∨ lf = true) {lo : Nat} {a : Addr}
    (hlo : lo + 16 * (framed c').aarch64Depth ≤ a.toNat) (ha : a.toNat + 16 * j = σ₀.sp.toNat) (hj : j < 1024) :
    SimR .rust lf j (framed c) (framed c') σ₀ t lo a := by
  obtain ⟨h16, t₁, u₀, rfl, x₀⟩ := framed_code e₀
  rw [depth_framed] at hlo
  have hsz := σ₀.sp.isLt
  have ha' : (a - BitVec.ofNat 64 16).toNat = a.toNat - 16 := toNat_sub_ofNat' (by omega_using [hlo])
  obtain ⟨p, hp'⟩ : ∃ p, p = σ₀.sp - BitVec.ofNat 64 16 := ⟨_, rfl⟩
  have hp₁ : p.toNat = σ₀.sp.toNat - 16 := by rw [hp']; exact toNat_sub_ofNat' h16
  obtain ⟨s₁, hs₁, hsp, hsy⟩ : ∃ s₁, s₁ = ((inner σ₀).withMem (withRecord σ₀)).withRegions σ₀.rd (noBytes σ₀ :: σ₀.wr) ∧
      s₁.sp = p ∧ s₁.syms = σ₀.syms := ⟨_, rfl, hp'.symm, rfl⟩
  rw [← hs₁] at x₀
  obtain ⟨t', k, h⟩ := h x₀ lo (a - BitVec.ofNat 64 16) (by rw [ha']; omega_using [hlo])
    (by rw [hsp, hp₁, ha']; omega_using [ha, hlo]) hj fun _ => hp
  rw [hsp, hsy] at h
  refine ⟨openLeak .rust a ++ t' ++ closeLeak .rust a, k + 4, fun f g r W V β _ hβ hT => ?_⟩
  have hap : a.toNat ≤ p.toNat + 16 := by omega_using [hp₁, ha, h16]
  have hge : ∀ {x : Addr}, p.toNat ≤ x.toNat → (if lf = true then lo else a.toNat) ≤ x.toNat := fun {x} hx => by
    cases lf with
    | true => show lo ≤ _; omega_using [hx, hap, hlo]
    | false =>
      have : j ≠ 0 := hj₀.resolve_right (by decide)
      show a.toNat ≤ _; omega_using [hx, hp₁, ha, this]
  obtain ⟨U, α, hα, hα', h⟩ := h (a - BitVec.ofNat 64 16) p W (mixU β p 16 V V)
    ((overRecord β (a - BitVec.ofNat 64 16) f r (fun m => W (m + k))).below p) (fun h => BitVec.eq_of_toNat_eq (by
      rw [ha', hp₁]; omega_using [ha, h]))
    (fun x hx => by
      by_cases h₁ : x.toNat < p.toNat
      · refine ⟨?_, h₁⟩
        simp only [Ghost.below, h₁, ite_true, overRecord] at hx
        by_cases hr : (Region.mk (a - BitVec.ofNat 64 16) 16).Contains x 1
        · simp only [Region.Contains] at hr; bv_omega
        · simp only [hr, ite_false] at hx; exact (hβ x hx).1
      · simp only [Ghost.below, h₁, ite_false] at hx; exact absurd rfl hx)
    (fun _ x hx hx' => by
      simp only [Ghost.below, hx', ite_true, overRecord]
      by_cases hr : (Region.mk (a - BitVec.ofNat 64 16) 16).Contains x 1
      · simp only [hr, ite_true]; exact Option.some_ne_none _
      · simp only [hr, ite_false]
        refine hT rfl x ?_ (by omega_using [hx', hp₁])
        cases lf with
        | true => exact hx
        | false =>
          simp only [Region.Contains, Bool.false_eq_true, ite_false] at hr hx ⊢
          bv_omega)
  refine ⟨U, fun x => if p.toNat ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat then some 0 else α x, fun x hx => ?_, fun hg x hx hx' => ?_,
    fun τ σ' h₁ h₂ hx₀ h₃ h₄ h₅ he hx => ?_⟩
  · by_cases h₁ : p.toNat ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat
    · exact ⟨by omega_using [h₁, hap, hlo], h₁.2⟩
    · simp only [h₁, ite_false] at hx
      have := hα x hx; exact ⟨this.1, by omega_using [this, hp₁]⟩
  · by_cases h₁ : p.toNat ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat
    · simp only [h₁, and_self, ite_true]; exact Option.some_ne_none _
    · simp only [h₁, ite_false]
      exact hα' rfl x (by
        cases lf with
        | true => exact hx
        | false => simp only [Bool.false_eq_true, ite_false] at hx ⊢; rw [ha']; omega_using [hx]) (by omega_using [h₁, hx'])
  generalize hγ : (fun x : Addr => if p.toNat ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat then some (0 : BitVec 8) else α x) = γ at he
  have hrec : ∀ x, (Region.mk p 16).Contains x 1 ↔ p.toNat ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat := fun x => by
    simp only [Region.Contains]; bv_omega
  -- The run of the code in the frame.
  obtain ⟨t₂, u, m, ht, x, rfl, hm⟩ := framed_inv (s := τ.src σ₀.sp g γ U) (fun q hq x hx hx' => h₄ q hq x hx' (by
    have hx : (Region.mk p 16).Contains x 1 := by rw [hp']; exact (show (Region.mk (σ₀.sp - BitVec.ofNat 64 16) 16).Contains x 1 from hx)
    have := (hrec x).mp hx
    exact ⟨by omega_using [this, hap, hlo], this.2⟩)) he
  simp only [List.append_assoc] at ht
  obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact RTaintCT.addrs_length _ _ _)
  obtain ⟨rfl, -⟩ := List.append_inj' ht (by simp only [List.length_map]; exact RTaintCT.addrs_length _ _ _)
  have hA : Above (fun x => (Region.mk p 16).Contains x 1) (inner (τ.src σ₀.sp g γ U)) := ⟨fun q hq x hx hx' => h₄ q hq x hx (by
    have := (hrec x).mp hx'
    exact ⟨by omega_using [this, hap, hlo], this.2⟩), fun x hx => by
      show (σ₀.sp - BitVec.ofNat 64 16).toNat ≤ _
      rw [← hp']; exact ((hrec x).mp hx).1⟩
  obtain ⟨m₁, x, a₁, -⟩ := Exec.above x hA (m := ov α τ.mem) fun x hx => by
    show ov γ τ.mem x = _
    simp only [ov, ← hγ, mt (hrec x).mpr hx, ite_false]
  have hin : (inner (τ.src σ₀.sp g γ U)).withMem (ov α τ.mem) = (innerAs .rust τ).src p p α U := by
    refine eq_src hp'.symm ?_ rfl rfl (fun r hr => ?_) rfl
    · simp only [State.withMem, inner, ite_true]; exact hp'.symm
    · simp only [State.withMem, inner, innerAs, State.src, State.tw, State.gh, hr, ite_false]
  rw [hin] at x
  obtain ⟨u', e, hu, h₆, h₇⟩ := h (innerAs .rust τ) _ (by show _ - _ = _; rw [h₁]) (by simp only [innerAs, ite_true]; rw [h₁]; rfl) h₃
    (fun q hq x hx hx' => h₄ q hq x hx ⟨hx'.1, by omega_using [hx'.2, hp₁]⟩) h₅ x
  obtain ⟨m₂, e₂, hm₂⟩ := framedAs_run (fr := .rust) (fun h => by cases h) (.inr ⟨rfl, by rw [h₁]; omega_using [hlo]⟩)
    (fun q hq x hx hx' => h₄ q hq x hx' (by
      have hx : (x - (τ.sp - BitVec.ofNat 64 16)).toNat < 16 := by simpa only [Region.Contains, recOff, Nat.lt_iff_add_one_le] using hx
      rw [h₁] at hx
      constructor <;> bv_omega)) e
  obtain ⟨r₁, r₂, r₃⟩ := Exec.rdwr e
  rw [h₁] at e₂
  have hug : ∀ r, r ≠ .x29 → u.gpr r = u'.gpr r := fun r hr => by
    have := congrArg (·.gpr r) hu
    simpa only [State.withMem, State.src, State.tw, State.gh, hr, ite_false] using this
  have huU : u.unknowns = mixU β p 16 V V := congrArg (·.unknowns) hu
  have hum : ∀ x, m₁ x = ov ((overRecord β (a - BitVec.ofNat 64 16) f r (fun m => W (m + k))).below p) u'.mem x := fun x =>
    congrFun (congrArg (·.mem) hu) x
  refine ⟨_, e₂, ?_, ?_, ?_⟩
  · refine eq_src rfl ?_ ?_ (funext fun x => ?_) (fun r hr => ?_) ?_
    · simp only [framedEnd, reduceCtorEq, ite_false, ite_true, State.src, State.tw, State.gh]
    · show (fun n => u.unknowns (n + 4)) = V
      rw [huU]; exact mixU_tail β p 16 V V
    · show m x = ov β m₂ x
      rw [hm x]
      have hr₀ : (record (τ.src σ₀.sp g γ U)).Contains x 1 ↔ (Region.mk p 16).Contains x 1 := by rw [hp']; rfl
      by_cases hr : (Region.mk p 16).Contains x 1
      · have hx' := (hrec x).mp hr
        have hs := hT rfl x (hge hx'.1) hx'.2
        rw [ite_eq_left (hr₀.mpr hr), huU]
        rw [show (τ.src σ₀.sp g γ U).sp - BitVec.ofNat 64 16 = p from hp'.symm]
        rw [lose_mix_some (a := p) (n := 16) rfl (by omega_using [hp₁, hsz, h16]) (fun x hx => by have := (hβ x hx).2; omega_using [this, hp₁]) _ hr hs]
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hs
        simp only [ov, hb, Option.getD_some]
      · rw [ite_eq_right (mt hr₀.mp hr), a₁ x hr, hum]
        by_cases hq : (Region.mk (a - BitVec.ofNat 64 16) 16).Contains x 1
        · have hq' : (recordAs .rust τ).Contains x 1 := by simp only [recordAs, h₁]; exact hq
          have hl : x.toNat < p.toNat := by
            have hr := mt (hrec x).mpr hr
            simp only [Region.Contains] at hq; bv_omega
          simp only [ov, Ghost.below, hl, overRecord, hq, ite_true, Option.getD_some]
          rw [hm₂, ite_eq_left hq', recordBytes_eq (fr := .rust) (by rw [h₁]; rfl) _ hq, h₂, hx₀, h₆]
        · have hq' : ¬ (recordAs .rust τ).Contains x 1 := by simp only [recordAs, h₁]; exact hq
          have := hm₂ x
          rw [ite_eq_right hq'] at this
          simp only [ov, Ghost.below, overRecord, hq, ite_false, this]
          by_cases hl : x.toNat < p.toNat
          · simp only [hl, ite_true]
          · simp only [hl, ite_false]
            have : β x = none := hβ.none (by clear this; have := mt (hrec x).mpr hr; omega_using [this, hl])
            rw [this]
    · simp only [framedEnd, framedEndAs, State.src, State.tw, State.gh, hr, reduceCtorEq, ite_false]
      by_cases hq : r = .x30
      · rw [ite_eq_left hq, ite_eq_left hq]
      · rw [ite_eq_right hq, ite_eq_right hq]; exact hug r hr
    · have : u = { u'.src p p ((overRecord β (a - BitVec.ofNat 64 16) f r (fun m => W (m + k))).below p) (mixU β p 16 V V) with mem := u.mem } := by
        rw [← hu]; rfl
      rw [this]
      rfl
  · funext m; show u'.unknowns (m + 4) = _; rw [h₆]; exact congrArg W (by omega_using [])
  · simp only [framedEndAs, reduceCtorEq, ite_false, ite_true]; exact h₂

/-- A function called, from its call instruction to its return. -/
theorem SimR.fn {fr : Frames} {lf : Bool} {j : Nat} {b b' : Prog isa} {σ₀ σ₁₀ : State} {t : List Leak} {lo : Nat} {a : Addr}
    (h : SimR fr lf j b b' σ₁₀ t lo a) (hsp : σ₁₀.sp = σ₀.sp) (hsy : σ₁₀.syms = σ₀.syms) :
    ∃ t' k, ∀ (f g : BitVec 64) (W V : Nat → BitVec 64) (β : Ghost), (j = 0 → f = g) → Supp lo σ₀.sp β → Tot fr lf lo a σ₀.sp β →
      ∃ U α, Supp lo σ₀.sp α ∧ Tot fr lf lo a σ₀.sp α ∧ ∀ τ σ₁ σ₂ σ', τ.sp = a → τ.gpr .x29 = f → τ.unknowns = W → Clr lo σ₀.sp τ →
        (∀ n ∈ inames b, σ₀.syms n = τ.syms n) → isa.call (τ.src σ₀.sp g α U) = some σ₁ → Exec isa b σ₁ t σ₂ →
        isa.ret σ₁ σ₂ = some σ' →
        ∃ τ₁ τ₂ τ', isa.call τ = some τ₁ ∧ Exec isa b' τ₁ t' τ₂ ∧ isa.ret τ₁ τ₂ = some τ' ∧
          σ' = τ'.src σ₀.sp g β V ∧ τ'.unknowns = (fun m => W (m + k)) ∧ τ'.gpr .x29 = f := by
  have h30 := src_x30
  unfold SimR at h
  rw [hsp, hsy] at h
  obtain ⟨t', k, h⟩ := h
  refine ⟨t', k + 4, fun f g W V β hfg hβ hT => ?_⟩
  obtain ⟨U, α, hα, hα', h⟩ := h f g (W 0) (fun n => W (n + 4)) V β hfg hβ hT
  refine ⟨preCall W U, α, hα, hα', fun τ σ₁ σ₂ σ' h₁ h₂ h₃ h₄ h₅ hc he hr => ?_⟩
  obtain ⟨τ₁, c₁, rfl, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := call_src h₃ hc
  obtain ⟨hx, hr⟩ := Option.ite_none_right_eq_some.mp hr
  cases hr
  rw [h30] at hx
  obtain ⟨τ', e, rfl, h₆, h₇⟩ := h τ₁ σ₂ (c₄.trans h₁) (c₅.trans h₂) c₆ c₃ (h₄.congr c₇ c₈) (by rw [c₉]; exact h₅) he (hx.trans c₆)
  rw [h30] at hx
  exact ⟨τ₁, τ', τ', c₁, e, ite_eq_left hx, rfl, h₆.trans (funext fun m => by rw [Nat.add_assoc]), h₇⟩

theorem plain_fp : ∀ {i : Instr}, plainI i = true → i.usesFp = false := by
  intro i h
  cases i
  case vop op => cases op <;> unfold_step plainI Instr.usesFp dstOf at h ⊢ <;> first | rfl | simp_all
  all_goals unfold_step plainI Instr.usesFp dstOf at h ⊢
  all_goals first | rfl | (cases h; done) | simp_all

theorem arg_fp {i : Instr} (h : (plainI i || argI i) = true) (j : Nat) : (shiftI j i).usesFp = false := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [shiftI_plain h]; exact plain_fp h
  · obtain ⟨t, off, rfl, ht, -⟩ := argI_cases h
    simp_all [shiftI, Instr.usesFp, dstOf]

theorem blr_of_icall {i : Instr} {s : State} {a : Addr} (h : isa.icall i s = some a) : ∃ r, i = .blr r := by
  cases i <;> first | exact ⟨_, rfl⟩ | (cases h; done)

theorem icall_src {r : Reg} {τ : State} {p g : BitVec 64} {α : Ghost} {U : Nat → BitVec 64}
    (h : plainT (.blr r) = true ∨ τ.gpr .x29 = g) : isa.icall (.blr r) (τ.src p g α U) = isa.icall (.blr r) τ := by
  show some (if r = .x29 then g else τ.gpr r) = some (τ.gpr r)
  by_cases hr : r = .x29
  · subst hr; rw [ite_eq_left rfl, h.resolve_left (by decide)]
  · rw [ite_eq_right hr]

theorem sp_of {a p : Addr} {j : Nat} (h : a.toNat + 16 * j = p.toNat) : p = a + BitVec.ofNat 64 (16 * j) := by
  have := p.isLt
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16 * j) (by omega_using [h, this]), h, Nat.mod_eq_of_lt this]

theorem addrs_gh (i : Instr) (s : State) (α : Ghost) (U : Nat → BitVec 64) : addrs i (s.gh α U) = addrs i s := by
  cases i <;> rfl

/-! ### Runs, taken apart -/

theorem ite_inv {c : Cond} {a b : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa (.ite c a b) s t s') :
    ∃ v t₁, t = .branch v :: t₁ ∧ eval c s = some v ∧ Exec isa (if v then a else b) s t₁ s' := by
  cases e with
  | iteT h x => exact ⟨true, _, rfl, h, x⟩
  | iteF h x => exact ⟨false, _, rfl, h, x⟩

theorem loop_inv {c : Cond} {b : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa (.loop b c) s t s') :
    ∃ t₁ m, Exec isa b s t₁ m ∧ ((t = t₁ ++ ([.branch false] : List Leak) ∧ eval c m = some false ∧ s' = m) ∨
      ∃ t₂, t = t₁ ++ .branch true :: t₂ ∧ eval c m = some true ∧ Exec isa (.loop b c) m t₂ s') := by
  cases e with
  | loopExit x h => exact ⟨_, _, x, .inl ⟨rfl, h, rfl⟩⟩
  | loopNext x h y => exact ⟨_, _, x, .inr ⟨_, rfl, h, y⟩⟩

theorem frame_inv {i j : Instr} {b : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa (.frame i b j) s t s') :
    ∃ s₁ t₁ s₂, t = (addrs i s).map .addr ++ t₁ ++ (addrs j s₂).map .addr ∧ isa.push i s = some s₁ ∧
      Exec isa b s₁ t₁ s₂ ∧ isa.pop j s₁ s₂ = some s' := by
  cases e with | frame h x h' => exact ⟨_, _, _, rfl, h, x, h'⟩

theorem icall_inv {i : Instr} {n : String} {b nx : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa (.icall i n b nx) s t s') :
    ∃ a t₁, isa.icall i s = some a ∧ t = (addrs i s).map .addr ++ .addr a :: t₁ ∧
      ((a = isa.fnAddr s n ∧ ∃ s₁ s₂, isa.call s = some s₁ ∧ Exec isa b s₁ t₁ s₂ ∧ isa.ret s₁ s₂ = some s') ∨
        (a ≠ isa.fnAddr s n ∧ ∃ m b' x, nx = .icall i m b' x ∧ Exec isa nx s t s')) := by
  cases e with
  | @icall _ _ _ _ _ _ _ _ t h h₁ x h₂ =>
    refine ⟨_, t, h, ?_, .inl ⟨rfl, _, _, h₁, x, h₂⟩⟩
    show _ ++ _ :: ([] ++ t ++ []) = _
    rw [List.nil_append, List.append_nil]
  | icallNext h hn x =>
    obtain ⟨a, r, h', ht⟩ := icall_trace x
    rw [h] at h'; cases h'
    exact ⟨_, r, h, ht, .inr ⟨hn, _, _, _, rfl, x⟩⟩

/-- `Sim` where the two codes have the same stack and frame pointers. -/
def Sim₀ (c c' : Prog isa) (σ₀ : State) (t : List Leak) : Prop :=
  ∀ lo : Nat, lo + 16 * c'.aarch64Depth ≤ σ₀.sp.toNat → ∃ t' k, ∀ (f : BitVec 64) (W V : Nat → BitVec 64) (β : Ghost),
    Supp lo σ₀.sp β → ∃ U α, Supp lo σ₀.sp α ∧ ∀ τ σ', τ.sp = σ₀.sp → τ.gpr .x29 = f → τ.unknowns = W →
      Clr lo σ₀.sp τ → (∀ n ∈ inames c, σ₀.syms n = τ.syms n) → Exec isa c (τ.gh α U) t σ' →
      ∃ τ', Exec isa c' τ t' τ' ∧ σ' = τ'.gh β V ∧ τ'.unknowns = (fun m => W (m + k))

theorem Sim.same {fr : Frames} {c c' : Prog isa} {σ₀ : State} {t : List Leak} (h : Sim fr false 0 c c' σ₀ t) : Sim₀ c c' σ₀ t := by
  intro lo hlo
  obtain ⟨t', k, h⟩ := h lo σ₀.sp hlo rfl (by decide) fun h => h.elim (absurd rfl) (nomatch ·)
  refine ⟨t', k, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, -, h⟩ := h f f W V β (fun _ => rfl) hβ fun _ x h₁ h₂ => absurd h₂ (Nat.not_lt.mpr h₁)
  refine ⟨U, α, hα, fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
  rw [← src_self, h₁, h₂] at e
  obtain ⟨τ', e', rfl, h₆, h₇⟩ := h τ σ' h₁ h₂ h₃ h₄ h₅ e
  refine ⟨τ', e', ?_, h₆⟩
  rw [← h₁, ← (Exec.rdwr e').2.2, ← h₇]; exact src_self τ' β V

/-- A frame around the two codes. -/
theorem Sim₀.frame {i j : Instr} {b b' : Prog isa} {s s₁ s₂ : State} {t : List Leak} (hp : isa.push i s = some s₁)
    (hg : goPush i = false) (hi : ∀ s s', isa.push i s = some s' → s'.gpr .x29 = s.gpr .x29)
    (x : Exec isa b s₁ t s₂) (ih : Sim₀ b b' s₁ t) :
    Sim₀ (.frame i b j) (.frame i b' j) s ((addrs i s).map .addr ++ t ++ (addrs j s₂).map .addr) := by
  intro lo hlo
  simp only [Code.aarch64Depth] at hlo
  have hsz := s.sp.isLt
  obtain ⟨_, n, f₀, hp₀, hs₀, hn₁, hn₂, hn₃, hn₄, -⟩ :=
    push_gh (τ := s) (α := fun _ => none) (U := s.unknowns) hg hp fun _ _ => rfl
  have hs₁ : s₁.sp = s.sp - BitVec.ofNat 64 n := by rw [hs₀]; exact hn₄
  have hlt : s₁.sp.toNat = s.sp.toNat - n := by rw [hs₁]; exact toNat_sub_ofNat' hn₂
  obtain ⟨t', k, ih⟩ := ih lo (by rw [hlt]; omega_using [hlo, hn₃])
  refine ⟨(addrs i s).map .addr ++ t' ++ (addrs j s₂).map .addr, k + n / 4, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, ih⟩ := ih f W (mixU β s₁.sp n (fun m => W (m + k)) V) (β.below s₁.sp) fun x hx => by
    by_cases hx' : x.toNat < s₁.sp.toNat
    · simp only [Ghost.below, hx', ite_true] at hx; exact ⟨(hβ x hx).1, hx'⟩
    · simp only [Ghost.below, hx', ite_false] at hx; exact absurd rfl hx
  refine ⟨U, α, fun x hx => ⟨(hα x hx).1, by have := (hα x hx).2; omega_using [this, hlt]⟩, fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
  simp only [inames] at h₅
  obtain ⟨σ₁, u, σ₂, ht, hp', y, hq'⟩ := frame_inv e
  simp only [List.append_assoc] at ht
  obtain ⟨ha₁, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact RTaintCT.addrs_length i s _)
  have hsp₁ : s₁.sp = σ₁.sp := push_sp_addrs hp hp' h₁.symm ha₁
  have hsy₁ : ∀ m ∈ inames b, s₁.syms m = σ₁.syms m := fun m hm => by
    rw [push_syms hp, push_syms hp']; exact h₅ m hm
  obtain rfl := Exec.trace_prefix x _ _ y hsy₁ hsp₁ ht
  have ha₂ := List.append_cancel_left ht
  obtain ⟨τ₁, n', fr, z₁, rfl, w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈⟩ := push_gh hg hp' fun x hx => hα.none (by rw [hsp₁]; exact hx)
  have hsp₁' : s₁.sp = τ₁.sp := hsp₁
  obtain rfl : n' = n := by
    have : (τ₁.sp).toNat = τ.sp.toNat - n' := by rw [w₄]; exact toNat_sub_ofNat' w₂
    rw [← hsp₁', hlt, h₁] at this
    rw [h₁] at w₂
    omega_using [this, w₂, hn₂]
  have hx₁ : τ₁.gpr .x29 = f := (hi _ _ z₁).trans h₂
  have hu₁ : τ₁.unknowns = W := (push_unknowns z₁).trans h₃
  have hcl : Clr lo s₁.sp τ₁ := fun q hq x hx hx' => by
    rw [w₅, w₆] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h₄ q (List.mem_append_left _ hq) x hx ⟨hx'.1, by have := hx'.2; omega_using [this, hlt]⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · have := w₇ x hx
        rw [← hsp₁'] at this
        exact absurd hx'.2 (Nat.not_lt.mpr this)
      · exact h₄ q (List.mem_append_right _ hq) x hx ⟨hx'.1, by have := hx'.2; omega_using [this, hlt]⟩
  obtain ⟨τ₂, z₂, rfl, p₁⟩ := ih τ₁ _ hsp₁'.symm hx₁ hu₁ hcl hsy₁ y
  have hwr : τ₁.wr.head? = some fr := by rw [w₆]; rfl
  rw [hsp₁'] at hq'
  obtain ⟨τ', z₃, rfl, p₃⟩ := pop_gh (τ₁ := τ₁) (σ₁ := τ₁.gh α U) rfl rfl hwr w₈ hn₁
    (by show τ₁.sp.toNat + _ < _; rw [← hsp₁', hlt]; omega_using [hn₂, hsz]) (fun x hx => by
      have := (hβ x hx).2; show _ < τ₁.sp.toNat + _; rw [← hsp₁', hlt]; omega_using [this, hn₂]) p₁ hq'
  have ex := Exec.frame (M := isa) z₁ z₂ z₃
  have ha₁' : (addrs i s).map Leak.addr = (addrs i τ).map Leak.addr := by rw [ha₁, addrs_gh]
  have ha₂' : (addrs j s₂).map Leak.addr = (addrs j τ₂).map Leak.addr := by rw [ha₂, addrs_gh]
  rw [ha₁', ha₂']
  exact ⟨τ', ex, rfl, p₃.trans (funext fun m => congrArg W (by omega_using []))⟩

theorem set_sp (s : State) : s.write .x .x29 (s.sp + BitVec.ofNat 64 0) =
    { s with gpr := fun r => if r = .x29 then s.sp else s.gpr r } := by
  simp only [State.write, BitVec.setWidth_eq, BitVec.add_zero]

/-- A frame that holds a frame record, around the two codes. -/
theorem Sim₀.framed {fr : Frames} {c c' : Prog isa} (ih : ∀ {s s' t}, Exec isa c s t s' → Sim fr false 0 c c' s t) {s s' : State} {t : List Leak}
    (e : Exec isa (framed c) s t s') : Sim₀ (framed c) (framed c') s t := by
  obtain ⟨s₁, u, s₂, rfl, hp, x, -⟩ := frame_inv e
  refine Sim₀.frame hp rfl (fun s s' h => ?_) x ?_
  · simp only [isa, push] at h
    split at h <;> cases h
    rfl
  obtain ⟨u₁, u₂, m, rfl, x₁, x₂⟩ := seq_inv x
  have hset : ∀ {σ σ' : State} {v : List Leak}, Exec isa (.block [.addSp .x29 0]) σ v σ' → v = [] ∧
      σ' = { σ with gpr := fun r => if r = .x29 then σ.sp else σ.gpr r } := fun e => by
    cases e with
    | block h =>
      cases h
      exact ⟨rfl, set_sp _⟩
  obtain ⟨rfl, rfl⟩ := hset x₁
  intro lo hlo
  obtain ⟨t', k, h⟩ := (ih x₂).same lo (by simpa only [Code.aarch64Depth, Nat.zero_max] using hlo)
  refine ⟨t', k, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h s₁.sp W V β hβ
  refine ⟨U, α, hα, fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
  obtain ⟨v₁, v₂, σ, ht, y₁, y₂⟩ := seq_inv e
  obtain ⟨rfl, rfl⟩ := hset y₁
  cases ht
  obtain ⟨τ', e', h₆⟩ := h { τ with gpr := fun r => if r = .x29 then τ.sp else τ.gpr r } σ' h₁ (by simp only [ite_true]; exact h₁)
    h₃ (h₄.congr rfl rfl) h₅ y₂
  refine ⟨τ', .seq (t₁ := []) (.block ?_) e', h₆⟩
  rw [← set_sp τ]; rfl

/-- Frame records in the functions `c` calls only add to its stack. -/
theorem Recs.depth_le {fr : Frames} {lf : Bool} {j : Nat} {c c' : Prog isa} (h : Recs fr lf j c c') : c.aarch64Depth ≤ c'.aarch64Depth := by
  induction h with
  | block => exact Nat.le_refl _
  | seq _ _ ih₁ ih₂ | ite _ _ ih₁ ih₂ | icall _ _ ih₁ ih₂ => simp only [Code.aarch64Depth]; omega_using [ih₁, ih₂]
  | loop _ ih | call _ _ ih => exact ih
  | leaf => exact Nat.le_refl _
  | callRec _ _ _ ih => simp only [Code.aarch64Depth, depth_framedAs]; omega_using [ih]
  | frame _ ih => simp only [Code.aarch64Depth]; omega_using [ih]
  | icallRec _ _ _ _ ih₁ ih₂ => simp only [Code.aarch64Depth, depth_framedAs]; omega_using [ih₁, ih₂]

theorem Clr.room {lo n : Nat} {s : State} (h : Clr lo s.sp s) (hn : lo + n ≤ s.sp.toNat) : Room n s :=
  ⟨by omega_using [hn], fun r hr x hx hb => h r (List.mem_append_right _ hr) x hx ⟨by omega_using [hb.1, hn], hb.2⟩⟩

/-- The runs of `c` are runs of any code with frame records in the functions `c` calls. -/
def Recorded (fr : Frames) (lf : Bool) (c : Prog isa) : Prop :=
  ∀ {s s' : State} {t : List Leak} {j : Nat} {c' : Prog isa}, Exec isa c s t s' → Recs fr lf j c c' → Sim fr lf j c c' s t

theorem cond_src {j : Nat} {P : Prop} {f g x : BitVec 64} (hm : j ≠ 0 → P) (hfg : j = 0 → f = g) (hx : x = f) : P ∨ x = g := by
  by_cases h : j = 0
  · exact .inr (hx.trans (hfg h))
  · exact .inl (hm h)

theorem leafOk_eq {b : Prog isa} (h : leafOk b = true) :
    ∃ n is, b = .frame (.alloc n) (.block is) (.free n) ∧ leafBlock n [] is = true := by
  unfold leafOk at h
  split at h
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨_, _, rfl, h⟩
  · cases h

/-- A function called that is a block with data in a frame of its own. -/
theorem SimR.leaf {j : Nat} {b : Prog isa} {σ₀ : State} {t : List Leak} {lo : Nat} {a : Addr} (hb : leafOk b = true)
    (hlo : lo + 16 * b.aarch64Depth ≤ a.toNat) (ha : a.toNat + 16 * j = σ₀.sp.toNat) :
    SimR .rust true j b b σ₀ t lo a := by
  obtain ⟨n, is, rfl, hl⟩ := leafOk_eq hb
  have hsz := σ₀.sp.isLt
  refine ⟨leafTr (a - BitVec.ofNat 64 n) is t, n / 4, fun f g r W V β _ hβ hT =>
    ⟨mixU β (σ₀.sp - BitVec.ofNat 64 n) n V V, β, hβ, hT, fun τ σ' h₁ h₂ _ h₃ h₄ _ e _ => ?_⟩⟩
  obtain ⟨s₁, t₁, s₂, rfl, hp, x, hq⟩ := frame_inv e
  simp only [isa, push] at hp
  split at hp <;> [rename_i hc; cases hp]
  cases hp
  have hc' : 0 < n ∧ n ≤ frameMax ∧ n % 16 = 0 ∧ n ≤ σ₀.sp.toNat := hc
  have hna : lo + n ≤ a.toNat := by
    simp only [Code.aarch64Depth, Instr.frameUnits] at hlo; omega_using [hlo, hc']
  have hp₁ : (σ₀.sp - BitVec.ofNat 64 n).toNat = σ₀.sp.toNat - n := toNat_sub_ofNat' hc'.2.2.2
  have ha₁ : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := toNat_sub_ofNat' (by omega_using [hna])
  have hcp : ∀ x : Addr, (x - (σ₀.sp - BitVec.ofNat 64 n)).toNat < n ↔ σ₀.sp.toNat - n ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat := fun x => by
    rw [← hp₁]; bv_omega
  have hca : ∀ x : Addr, (x - (a - BitVec.ofNat 64 n)).toNat < n → lo ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat := fun x hx => by
    have := a.isLt
    have : a.toNat - n ≤ x.toNat ∧ x.toNat < a.toNat := by rw [← ha₁]; bv_omega
    omega_using [this, ha, hna]
  cases x with
  | block x =>
  obtain ⟨τ₂, m₂, x', rfl, k₁, k₂, k₃, k₄, k₅, k₆⟩ := leaf_src (n := n) (p := σ₀.sp - BitVec.ofNat 64 n) (a := a - BitVec.ofNat 64 n)
    (g := g) (U := mixU β (σ₀.sp - BitVec.ofNat 64 n) n V V) (w := ⟨σ₀.sp - BitVec.ofNat 64 n, n⟩ :: τ.wr) (m := ov β τ.mem)
    (τ := { τ with sp := a - BitVec.ofNat 64 n, wr := ⟨a - BitVec.ofNat 64 n, n⟩ :: τ.wr })
    (by rw [hp₁]; omega_using [hsz, hc']) (by rw [ha₁]; omega_using [hsz, hna, ha]) (List.mem_cons_self ..) hl rfl (List.mem_cons_self ..)
    (fun _ h => by cases h) x
  simp only [isa, pop] at hq
  split at hq <;> [skip; cases hq]
  cases hq
  refine ⟨{ τ₂ with
    sp := τ₂.sp + BitVec.ofNat 64 n, wr := τ₂.wr.tail
    mem := lose τ₂.mem τ₂.sp n τ₂.unknowns
    unknowns := fun m => τ₂.unknowns (m + n / 4) }, ?_, ?_, ?_, ?_⟩
  · have ex := Exec.frame (M := isa) (i := .alloc n) (j := .free n) (s := τ)
      (s₁ := { τ with sp := a - BitVec.ofNat 64 n, wr := ⟨a - BitVec.ofNat 64 n, n⟩ :: τ.wr }) (by
        simp only [isa, push]
        rw [ite_eq_left ⟨hc'.1, hc'.2.1, hc'.2.2.1, by rw [h₁]; omega_using [hna]⟩, h₁]) (.block x') (by
        simp only [isa, pop]
        exact ite_eq_left ⟨hc'.1, hc'.2.1, hc'.2.2.1, k₁, k₂, rfl⟩)
    simpa only [addrs, isa, List.map_nil, List.nil_append, List.append_nil] using ex
  · refine eq_src ?_ ?_ ?_ (funext fun x => ?_) (fun r hr => ?_) ?_
    · exact BitVec.sub_add_cancel _ _
    · simp only [State.lf, State.tw, ite_true]
    · exact mixU_tail β _ n V V
    · show lose m₂ (σ₀.sp - BitVec.ofNat 64 n) n (mixU β (σ₀.sp - BitVec.ofNat 64 n) n V V) x = ov β (lose τ₂.mem τ₂.sp n τ₂.unknowns) x
      have hu : ∀ {m : Mem} {b : Addr} {u : Nat → BitVec 64}, ¬ (x - b).toNat < n → lose m b n u x = m x := fun h => by
        simp only [lose, h, ite_false]
      by_cases hx : lo ≤ x.toNat ∧ x.toNat < σ₀.sp.toNat
      · have hs := hT rfl x hx.1 hx.2
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hs
        by_cases hx' : (x - (σ₀.sp - BitVec.ofNat 64 n)).toNat < n
        · rw [lose_mix_some (by omega_using [hc']) (by rw [hp₁]; omega_using [hsz, hc'])
            (fun x hx => by have := (hβ x hx).2; rw [hp₁]; omega_using [this, hc']) _ hx' hs]
          simp only [ov, hv, Option.getD_some]
        · rw [hu hx', k₅ x hx']; simp only [ov, hv, Option.getD_some]
      · have hn : β x = none := Classical.byContradiction fun h => hx (hβ x h)
        have hx' : ¬ (x - (σ₀.sp - BitVec.ofNat 64 n)).toNat < n := fun h => hx (by
          have := (hcp x).mp h; omega_using [this, ha, hna])
        have hx'' : ¬ (x - (a - BitVec.ofNat 64 n)).toNat < n := fun h => hx (hca x h)
        rw [hu hx', k₅ x hx', ov_eq hn, ov_eq hn, k₁, hu hx'', k₆ x hx'']
    · simp only [State.lf, State.tw, hr, ite_false]
    · simp only [State.lf, State.tw, k₂]; rfl
  · funext m; show τ₂.unknowns _ = _; rw [k₃]; exact congrFun h₃ _
  · exact k₄.trans h₂

/-- A function called that keeps the frame record it has, if it has one. -/
theorem recs_fn {fr : Frames} {lf : Bool} {j : Nat} {b b' : Prog isa} {σ₀ σ₀' : State} {t : List Leak} {lo : Nat} {a : Addr}
    (h : (j ≠ 0 ∨ lf = true → plain b fr lf = true) → SimR fr lf j b b' σ₀ t lo a) (e : Exec isa b σ₀ t σ₀') (r : Recs fr lf j b b')
    (hfp : FpIdle (Recorded fr lf) b) (hm : j ≠ 0 ∨ lf = true → plain b fr lf = true ∨ (fr = .rust ∧ ∃ c, b = framed c ∧ plain c fr lf = true))
    (hlo : lo + 16 * b'.aarch64Depth ≤ a.toNat) (ha : a.toNat + 16 * j = σ₀.sp.toNat) (hj : j < 1024) :
    SimR fr lf j b b' σ₀ t lo a := by
  by_cases hj₀ : ¬ (j ≠ 0 ∨ lf = true)
  · exact h fun h => absurd h hj₀
  replace hj₀ := Classical.not_not.mp hj₀
  rcases hm hj₀ with hp | ⟨rfl, c, rfl, hp⟩
  · exact h fun _ => hp
  rcases hfp with hfp | ⟨c₀, -, hc, -, hrec⟩
  · cases hfp.2.2.2.2
  cases hc
  obtain ⟨c', rfl, r'⟩ : ∃ c', b' = framed c' ∧ Recs .rust lf j c c' := by
    cases r with
    | frame r => cases r with
      | seq r₁ r₂ => cases r₁; exact ⟨_, by rw [shifted_eq]; rfl, r₂⟩
  exact Sim.inFrame (fun e => hrec e r') e hp hj₀ hlo ha hj

/-- The runs of `c` from one stack pointer with one trace are runs of code
with frame records in the functions `c` calls. -/
theorem Exec.recs {fr : Frames} {lf : Bool} {c : Prog isa} {σ₀ σ₀' : State} {t : List Leak} (e₀ : Exec isa c σ₀ t σ₀') :
    ∀ {j : Nat} {c' : Prog isa}, Recs fr lf j c c' → FpIdle (Recorded fr lf) c → Sim fr lf j c c' σ₀ t := by
  induction e₀ with
  | @block is s s' t hb =>
    intro j c' hr hfp lo a hlo ha hj hm
    cases hr
    refine ⟨t, 0, fun f g W V β hfg hβ hT => ⟨V, β, hβ, hT, fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩⟩
    cases e with
    | block h =>
      obtain ⟨τ', e, h₆, h₇, h₈⟩ := block_src (j := j) hfp h₄ hβ (by
        have hp : s.sp = τ.sp + BitVec.ofNat 64 (16 * j) := by rw [h₁]; exact sp_of ha
        by_cases hj₀ : j = 0
        · subst hj₀
          exact .inr ⟨rfl, by rw [hp]; exact (BitVec.add_zero _).symm, h₂.trans (hfg rfl)⟩
        · exact .inl ⟨hm (.inl hj₀), hj, hp⟩) h
      exact ⟨τ', .block e, h₆, h₇.trans h₃, h₈.trans h₂⟩
  | @seq c₁ c₂ s₁ s₂ s₃ t₁ t₂ x₁ x₂ ih₁ ih₂ =>
    intro j c' hr hfp lo a hlo ha hj hm
    cases hr with
    | @seq _ _ a' _ b' r₁ r₂ =>
      simp only [Code.aarch64Depth] at hlo
      (unfold_step plain at hm; simp only [Bool.and_eq_true] at hm)
      have hsp := (Exec.rdwr x₁).2.2
      have hsy := Exec.syms x₁
      obtain ⟨t₁', k₁, ih₁⟩ := ih₁ r₁ hfp.1 lo a (by omega_using [hlo]) ha hj (fun h => (hm h).1)
      obtain ⟨t₂', k₂, ih₂⟩ := ih₂ r₂ hfp.2 lo a (by omega_using [hlo]) (hsp ▸ ha) hj (fun h => (hm h).2)
      rw [hsp, hsy] at ih₂
      refine ⟨t₁' ++ t₂', k₁ + k₂, fun f g W V β hfg hβ hT => ?_⟩
      obtain ⟨U₂, α₂, hα₂, hT₂, ih₂⟩ := ih₂ f g (fun m => W (m + k₁)) V β hfg hβ (by first | exact hT | (rw [hsp]; exact hT))
      obtain ⟨U₁, α₁, hα₁, hT₁, ih₁⟩ := ih₁ f g W U₂ α₂ hfg hα₂ hT₂
      refine ⟨U₁, α₁, hα₁, hT₁, fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
      simp only [inames, List.mem_append] at h₅
      obtain ⟨u₁, u₂, m, ht, y₁, y₂⟩ := seq_inv e
      obtain rfl := Exec.trace_prefix x₁ t₂ u₂ y₁ (fun n hn => h₅ n (.inl hn)) rfl ht
      obtain rfl := List.append_cancel_left ht
      obtain ⟨τ₁, z₁, rfl, p₁, p₂⟩ := ih₁ τ _ h₁ h₂ h₃ h₄ (fun n hn => h₅ n (.inl hn)) y₁
      obtain ⟨q₁, q₂, q₃⟩ := Exec.rdwr z₁
      obtain ⟨τ₂, z₂, h₆, p₃, p₄⟩ := ih₂ τ₁ _ (q₃.trans h₁) p₂ p₁ (h₄.congr q₁ q₂)
        (fun n hn => (h₅ n (.inr hn)).trans (congrFun (Exec.syms z₁) n).symm) y₂
      exact ⟨τ₂, .seq z₁ z₂, h₆, p₃.trans (funext fun m => congrArg W (by omega_using [])), p₄⟩
  | @iteT b th el s s' t hc x ih =>
    intro j c' hr hfp lo a hlo ha hj hm
    cases hr with
    | @ite _ _ _ th' _ el' r₁ r₂ =>
      simp only [Code.aarch64Depth] at hlo
      (unfold_step plain at hm; simp only [Bool.and_eq_true] at hm)
      obtain ⟨t', k, ih⟩ := ih r₁ hfp.1 lo a (by omega_using [hlo]) ha hj (fun h => (hm h).1.2)
      refine ⟨.branch true :: t', k, fun f g W V β hfg hβ hT => ?_⟩
      obtain ⟨U, α, hα, hT', ih⟩ := ih f g W V β hfg hβ hT
      refine ⟨U, α, hα, hT', fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
      simp only [inames, List.mem_append] at h₅
      obtain ⟨v, u, ht, hc', y⟩ := ite_inv e
      cases ht
      obtain ⟨τ', z, h₆⟩ := ih τ _ h₁ h₂ h₃ h₄ (fun n hn => h₅ n (.inl hn)) y
      exact ⟨τ', .iteT ((eval_src (cond_src (fun h => (hm (.inl h)).1.1) hfg h₂)).symm.trans hc') z, h₆⟩
  | @iteF b th el s s' t hc x ih =>
    intro j c' hr hfp lo a hlo ha hj hm
    cases hr with
    | @ite _ _ _ th' _ el' r₁ r₂ =>
      simp only [Code.aarch64Depth] at hlo
      (unfold_step plain at hm; simp only [Bool.and_eq_true] at hm)
      obtain ⟨t', k, ih⟩ := ih r₂ hfp.2 lo a (by omega_using [hlo]) ha hj (fun h => (hm h).2)
      refine ⟨.branch false :: t', k, fun f g W V β hfg hβ hT => ?_⟩
      obtain ⟨U, α, hα, hT', ih⟩ := ih f g W V β hfg hβ hT
      refine ⟨U, α, hα, hT', fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
      simp only [inames, List.mem_append] at h₅
      obtain ⟨v, u, ht, hc', y⟩ := ite_inv e
      cases ht
      obtain ⟨τ', z, h₆⟩ := ih τ _ h₁ h₂ h₃ h₄ (fun n hn => h₅ n (.inr hn)) y
      exact ⟨τ', .iteF ((eval_src (cond_src (fun h => (hm (.inl h)).1.1) hfg h₂)).symm.trans hc') z, h₆⟩
  | @loopExit body b s s' t x hc ih =>
    intro j c' hr hfp lo a hlo ha hj hm
    cases hr with
    | @loop _ _ b' _ r =>
      simp only [Code.aarch64Depth] at hlo
      (unfold_step plain at hm; simp only [Bool.and_eq_true] at hm)
      obtain ⟨t', k, ih⟩ := ih r hfp lo a hlo ha hj (fun h => (hm h).2)
      refine ⟨t' ++ [.branch false], k, fun f g W V β hfg hβ hT => ?_⟩
      obtain ⟨U, α, hα, hT', ih⟩ := ih f g W V β hfg hβ hT
      refine ⟨U, α, hα, hT', fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
      simp only [inames] at h₅
      obtain ⟨u, m, y, ⟨ht, hc', rfl⟩ | ⟨u₂, ht, -, -⟩⟩ := loop_inv e
      · obtain rfl := Exec.trace_prefix x _ _ y h₅ rfl ht
        obtain ⟨τ', z, rfl, h₆⟩ := ih τ _ h₁ h₂ h₃ h₄ h₅ y
        exact ⟨τ', .loopExit z ((eval_src (cond_src (fun h => (hm (.inl h)).1) hfg h₆.2)).symm.trans hc'), rfl, h₆⟩
      · obtain rfl := Exec.trace_prefix x _ _ y h₅ rfl ht
        cases List.append_cancel_left ht
  | @loopNext body b s₁ s₂ s₃ t₁ t₂ x₁ hc x₂ ih₁ ih₂ =>
    intro j c' hr hfp lo a hlo ha hj hm
    cases hr with
    | @loop _ _ b' _ r =>
      have hsp := (Exec.rdwr x₁).2.2
      have hsy := Exec.syms x₁
      obtain ⟨t₂', k₂, ih₂⟩ := ih₂ (.loop r) hfp lo a hlo (hsp ▸ ha) hj hm
      simp only [Code.aarch64Depth] at hlo
      rw [hsp, hsy] at ih₂
      (unfold_step plain at hm; simp only [Bool.and_eq_true] at hm)
      obtain ⟨t₁', k₁, ih₁⟩ := ih₁ r hfp lo a hlo ha hj (fun h => (hm h).2)
      refine ⟨t₁' ++ .branch true :: t₂', k₁ + k₂, fun f g W V β hfg hβ hT => ?_⟩
      obtain ⟨U₂, α₂, hα₂, hT₂, ih₂⟩ := ih₂ f g (fun m => W (m + k₁)) V β hfg hβ (by first | exact hT | (rw [hsp]; exact hT))
      obtain ⟨U₁, α₁, hα₁, hT₁, ih₁⟩ := ih₁ f g W U₂ α₂ hfg hα₂ hT₂
      refine ⟨U₁, α₁, hα₁, hT₁, fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
      simp only [inames] at h₅ ih₂
      obtain ⟨u, m, y, ⟨ht, -, -⟩ | ⟨u₂, ht, hc', y₂⟩⟩ := loop_inv e
      · obtain rfl := Exec.trace_prefix x₁ _ _ y h₅ rfl ht
        cases List.append_cancel_left ht
      · obtain rfl := Exec.trace_prefix x₁ _ _ y h₅ rfl ht
        cases List.append_cancel_left ht
        obtain ⟨τ₁, z₁, rfl, p₁, p₂⟩ := ih₁ τ _ h₁ h₂ h₃ h₄ h₅ y
        obtain ⟨q₁, q₂, q₃⟩ := Exec.rdwr z₁
        obtain ⟨τ₂, z₂, h₆, p₃, p₄⟩ := ih₂ τ₁ _ (q₃.trans h₁) p₂ p₁ (h₄.congr q₁ q₂)
          (fun n hn => (h₅ n hn).trans (congrFun (Exec.syms z₁) n).symm) y₂
        exact ⟨τ₂, .loopNext z₁ ((eval_src (cond_src (fun h => (hm (.inl h)).1) hfg p₂)).symm.trans hc') z₂, h₆,
          p₃.trans (funext fun m => congrArg W (by omega_using [])), p₄⟩
  | @call n b s s₁ s₂ s' t hc x hq ih =>
    intro j c' hr hfp lo a hlo ha hj hm
    obtain ⟨b'', rfl, hR⟩ : ∃ b'', c' = .call n b'' ∧ SimR fr lf j b b'' s₁ t lo a := by
      rw [← (call_eq hc).2.2.1] at ha
      cases hr with
      | call hl r =>
        refine ⟨_, rfl, recs_fn (fun hp => (ih r hfp).toR hlo ha hj hp) x r hfp (fun h => ?_) hlo ha hj⟩
        rcases plain_call (hm h) with h | ⟨hg, h | h⟩
        · exact .inl h
        · exact .inr ⟨hg, h⟩
        · obtain ⟨_, _, rfl, -⟩ := leafOk_eq h.2; cases hl
      | leaf hl =>
        refine ⟨_, rfl, ?_⟩
        by_cases hj₀ : j ≠ 0 ∨ lf = true
        · rcases plain_call (hm hj₀) with h | ⟨rfl, ⟨_, rfl, -⟩ | ⟨rfl, h⟩⟩
          · unfold isLeaf at hl
            split at hl
            · cases h
            · cases hl
          · cases hl
          · exact .leaf h hlo ha
        · obtain rfl : j = 0 := Classical.byContradiction fun h => hj₀ (.inl h)
          exact (ih (Recs.refl b) hfp).toR hlo ha hj fun h => absurd h hj₀
      | callRec hp hj' r => exact ⟨_, rfl, (ih r hfp).wrap hp (fun hg => r.tight hg hp) hlo ha hj'⟩
    obtain ⟨t', k, h⟩ := hR.fn (call_eq hc).2.2.1 (call_syms hc)
    refine ⟨[] ++ t' ++ [], k, fun f g W V β hfg hβ hT => ?_⟩
    obtain ⟨U, α, hα, hT', h⟩ := h f g W V β hfg hβ hT
    refine ⟨U, α, hα, hT', fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
    generalize ht : List.map Leak.addr (isa.callAddrs s) ++ t ++ List.map Leak.addr (isa.retAddrs s₂) = t₀ at e
    cases e with
    | call hc' y hq' =>
      have ht' : t ++ [] = _ ++ [] := ht
      rw [List.append_nil, List.append_nil] at ht'
      subst ht'
      obtain ⟨τ₁, τ₂, τ', z₁, z₂, z₃, h₆⟩ := h τ _ _ _ h₁ h₂ h₃ h₄ h₅ hc' y hq'
      exact ⟨τ', .call z₁ z₂ z₃, h₆⟩
  | @frame i k₀ b s s₁ s₂ s' t hp x hq ih =>
    intro j c' hr hfp lo a hlo ha hj hm
    cases hr with
    | @frame _ _ _ b' _ r =>
      obtain rfl : lf = false := by
        cases lf with
        | true => cases hm (.inr rfl)
        | false => rfl
      obtain rfl : j = 0 := Classical.byContradiction fun h => by cases hm (.inl h)
      obtain rfl : a = s.sp := BitVec.eq_of_toNat_eq ha
      have hd := (Recs.frame (i := i) (k := k₀) r).depth_le
      have h₀ : Sim₀ (.frame i b k₀) (.frame i b' k₀) s ((addrs i s).map .addr ++ t ++ (addrs k₀ s₂).map .addr) := by
        rcases hfp with hfp | ⟨c, rfl, rfl, rfl, hc⟩
        · exact Sim₀.frame (j := k₀) (s₂ := s₂) hp hfp.1 hfp.2.1.push x (ih r hfp.2.2.2.1).same
        · cases r with
          | seq r₁ r₂ => cases r₁; exact Sim₀.framed (fun e => hc e r₂) (.frame hp x hq)
      obtain ⟨t', k, h⟩ := h₀ lo hlo
      refine ⟨t', k, fun f g W V β hfg hβ hT => ?_⟩
      obtain rfl := hfg rfl
      obtain ⟨U, α, hα, h⟩ := h f W V β hβ
      refine ⟨U, α, hα, fun _ x h₁ h₂ => absurd h₂ (Nat.not_lt.mpr h₁), fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
      have hself : τ.src s.sp f α U = τ.gh α U := by rw [← h₁, ← h₂]; exact src_self τ α U
      rw [hself] at e
      obtain ⟨τ', e', rfl, h₆⟩ := h τ σ' h₁ h₂ h₃ h₄ h₅ e
      have h₇ : τ'.gpr .x29 = f := (Exec.fpIdle e hfp (Clr.room (lo := lo) (h₁.symm ▸ h₄.congr rfl rfl) (by
        have h₁ : (τ.gh α U).sp = s.sp := h₁
        rw [h₁]; omega_using [hlo, hd]))).trans h₂
      refine ⟨τ', e', ?_, h₆, h₇⟩
      rw [← h₁, ← (Exec.rdwr e').2.2, ← h₇]; exact (src_self τ' β V).symm
  | @icall i n b nx s s₁ s₂ s' t hi hc x hq ih =>
    intro j c' hr hfp lo a hlo ha hj hm
    have hm := fun h => plain_icall (hm h)
    obtain ⟨b'', nx', rfl, hR⟩ : ∃ b'' nx', c' = .icall i n b'' nx' ∧ SimR fr lf j b b'' s₁ t lo a := by
      rw [← (call_eq hc).2.2.1] at ha
      cases hr with
      | icall r _ =>
        have hlo := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_max_left _ _)) lo) hlo
        exact ⟨_, _, rfl, recs_fn (fun hp => (ih r hfp.1).toR hlo ha hj hp) x r hfp.1 (fun h => (hm h).2.1) hlo ha hj⟩
      | icallRec hp hj' r _ =>
        have hlo := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_max_left _ _)) lo) hlo
        exact ⟨_, _, rfl, (ih r hfp.1).wrap hp (fun hg => r.tight hg hp) hlo ha hj'⟩
    obtain ⟨r₀, rfl⟩ := blr_of_icall hi
    obtain ⟨t', k, h⟩ := hR.fn (call_eq hc).2.2.1 (call_syms hc)
    refine ⟨.addr (isa.fnAddr s n) :: ([] ++ t' ++ []), k, fun f g W V β hfg hβ hT => ?_⟩
    obtain ⟨U, α, hα, hT', h⟩ := h f g W V β hfg hβ hT
    refine ⟨U, α, hα, hT', fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
    have hn : isa.fnAddr s n = isa.fnAddr τ n := h₅ n (List.mem_cons_self ..)
    obtain ⟨v, u, hi', ht, hcase⟩ := icall_inv e
    rw [icall_src (cond_src (fun h => (hm (.inl h)).1) hfg h₂)] at hi'
    have hv : isa.fnAddr s n = v := by cases ht; rfl
    have ht : [] ++ t ++ [] = u := by cases ht; rfl
    rw [List.nil_append, List.append_nil] at ht
    subst ht hv
    rcases hcase with ⟨-, σ₁, σ₂, hc', y, hq'⟩ | ⟨hne, -⟩
    · obtain ⟨τ₁, τ₂, τ', z₁, z₂, z₃, h₆⟩ := h τ _ _ _ h₁ h₂ h₃ h₄
        (fun m hm => h₅ m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))) hc' y hq'
      refine ⟨τ', ?_, h₆⟩
      rw [hn]
      rw [hn] at hi'
      exact .icall hi' z₁ z₂ z₃
    · exact absurd hn hne
  | @icallNext i n b n₂ b₂ x₂ s s' t a₀ hi hne x ih =>
    intro j c' hr hfp lo a hlo ha hj hm
    obtain ⟨b', nx', rfl, r⟩ : ∃ b' nx', c' = .icall i n b' nx' ∧ Recs fr lf j (.icall i n₂ b₂ x₂) nx' := by
      cases hr with
      | icall _ r => exact ⟨_, _, rfl, r⟩
      | icallRec _ _ _ r => exact ⟨_, _, rfl, r⟩
    obtain ⟨n₂', b₂', x₂', rfl⟩ : ∃ n₂' b₂' x₂', nx' = .icall i n₂' b₂' x₂' := by cases r <;> exact ⟨_, _, _, rfl⟩
    obtain ⟨r₀, rfl⟩ := blr_of_icall hi
    rw [Code.aarch64Depth] at hlo
    have hm := fun h => plain_icall (hm h)
    obtain ⟨t', k, ih⟩ := ih r hfp.2 lo a (by omega_using [hlo]) ha hj (fun h => (hm h).2.2)
    refine ⟨t', k, fun f g W V β hfg hβ hT => ?_⟩
    obtain ⟨U, α, hα, hT', ih⟩ := ih f g W V β hfg hβ hT
    refine ⟨U, α, hα, hT', fun τ σ' h₁ h₂ h₃ h₄ h₅ e => ?_⟩
    have hn : isa.fnAddr s n = isa.fnAddr τ n := h₅ n (List.mem_cons_self ..)
    obtain ⟨v₀, u₀, hi₀, ht₀, -⟩ := icall_inv x
    rw [hi] at hi₀; cases hi₀
    obtain ⟨v, u, hi', ht, hcase⟩ := icall_inv e
    rw [icall_src (cond_src (fun h => (hm (.inl h)).1) hfg h₂)] at hi'
    rw [ht₀] at ht
    obtain rfl : a₀ = v := by cases ht; rfl
    rcases hcase with ⟨hv, -⟩ | ⟨-, -, -, -, -, y⟩
    · exact absurd (hv.trans hn.symm) hne
    · obtain ⟨τ', z, h₆⟩ := ih τ _ h₁ h₂ h₃ h₄
        (fun m hm => h₅ m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) y
      exact ⟨τ', .icallNext hi' (by rw [← hn]; exact hne) z, h₆⟩

/-- Code that keeps the frame pointer (`Code.fpSafe`), with its frame records in frames like `framed`'s. -/
theorem fpIdle_of {fr : Frames} {lf : Bool} : ∀ {c : Prog isa}, c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false → recordsOk c = true →
    FpIdle (Recorded fr lf) c
  | .block [], _, _ => fun _ h => by cases h
  | .block (_ :: _), h, _ => fun j hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact h.2 j hj
  | .seq _ _, h, hn => by
    rw [recordsOk, Bool.and_eq_true] at hn
    exact ⟨fpIdle_of h.1 hn.1, fpIdle_of h.2 hn.2⟩
  | .ite _ _ _, h, hn => by
    rw [recordsOk, Bool.and_eq_true] at hn
    exact ⟨fpIdle_of h.2.1 hn.1, fpIdle_of h.2.2 hn.2⟩
  | .loop b _, h, hn => fpIdle_of (c := b) h.2 hn
  | .call _ b, h, hn => fpIdle_of (c := b) h.2 hn
  | .frame i b j, h, hn => by
    unfold recordsOk at hn
    split at hn <;> rename_i e <;> cases e
    · exact .inr ⟨_, rfl, rfl, rfl, fun e r => Exec.recs e r (fpIdle_of h.2.2.2.2 hn)⟩
    · rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hn
      have hb := h.2.2.2
      rw [hn.1.1] at hb
      exact .inl ⟨hn.1.2, (h.2.2.1 hn.1.1).1, (h.2.2.1 hn.1.1).2, fpIdle_of hb hn.2, hn.1.1⟩
  | .icall _ _ _ _, h, hn => by
    rw [recordsOk, Bool.and_eq_true] at hn
    exact ⟨fpIdle_of h.2.1 hn.1, fpIdle_of h.2.2 hn.2⟩

theorem keepsFp_strLrPre (n : Nat) : isa.KeepsFp (.strLrPre n) := by
  refine ⟨fun _ _ h => (by cases h), fun _ _ h => ?_, fun _ _ _ h => (by cases h)⟩
  simp only [isa, push] at h
  split at h <;> cases h
  rfl

theorem keepsFp_ldrLrPost (n : Nat) : isa.KeepsFp (.ldrLrPost n) := by
  refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ h => ?_⟩
  simp only [isa, pop] at h
  split at h <;> cases h
  rfl

theorem framedAs_fpSafe (fr : Frames) {b : Prog isa} (hb : b.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    (framedAs fr b).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
  cases fr
  · exact ⟨rfl, rfl, fun h => (Bool.noConfusion h), ⟨rfl, fun _ h => by cases h⟩, hb⟩
  · exact ⟨rfl, rfl, fun _ => ⟨keepsFp_strLrPre _, keepsFp_ldrLrPost _⟩, rfl, rfl, fun h => (Bool.noConfusion h),
      ⟨rfl, fun _ h => by cases h⟩, hb⟩

/-- A load of an argument leaves the frame pointer as it does from further away. -/
theorem shiftI_keepsFp {i : Instr} (h : isa.KeepsFp i) (j : Nat) : isa.KeepsFp (shiftI j i) := by
  cases i
  case ldrSp t off =>
    refine ⟨fun s s' e => ?_, fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    simp only [shiftI, isa, reduceExec] at e
    split at e <;> [rename_i ho; cases e]
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
    refine (h.exec { s with sp := s.sp + BitVec.ofNat 64 (16 * j) }
      ({ s with sp := s.sp + BitVec.ofNat 64 (16 * j) }.write .x t (v.setWidth 64)) ?_ :)
    simp only [isa, reduceExec]
    rw [ite_eq_left (show off % 8 = 0 ∧ off < 32768 by omega_using [ho])]
    have hv : s.load (s.sp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 off) 8 = some v := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm (16 * j)]; exact hv
    exact Option.map_eq_some_iff.mpr ⟨v, hv, rfl⟩
  all_goals exact h

/-- Frame records in functions called keep `FpSafe.sets`. -/
theorem Recs.fpSafe {fr : Frames} {lf : Bool} {j : Nat} {c c' : Prog isa} (h : Recs fr lf j c c') : ∀ {first : Bool},
    c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp first → c'.fpSafe isa.KeepsFp isa.setsFp isa.savesFp first := by
  induction h with
  | @block j is =>
    intro first h
    rw [shifted_eq]
    cases is with
    | nil => exact h
    | cons i is =>
      refine ⟨?_, fun k hk' => ?_⟩
      · have h := h.1
        split at h
        · next hf =>
          simp only [hf, ite_true]
          cases i <;> first | exact h | (cases h; done)
        · next hf => simp only [hf]; exact shiftI_keepsFp h j
      · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hk'
        exact shiftI_keepsFp (h.2 i' hi') j
  | seq _ _ ih₁ ih₂ => exact fun h => ⟨ih₁ h.1, ih₂ h.2⟩
  | ite _ _ ih₁ ih₂ => exact fun h => ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | loop _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | call _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | leaf => exact fun h => h
  | callRec _ _ _ ih => exact fun h => ⟨h.1, framedAs_fpSafe fr (ih h.2)⟩
  | frame _ ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
  | icall _ _ ih₁ ih₂ => exact fun h => ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | icallRec _ _ _ _ ih₁ ih₂ => exact fun h => ⟨h.1, framedAs_fpSafe fr (ih₁ h.2.1), ih₂ h.2.2⟩

/-- What a run of `c` says of `c'`, for `c` whose frame pointer is idle or
that saves a frame record around such code. -/
theorem Recs.same {fr : Frames} {c c' : Prog isa} (hr : Recs fr false 0 c c') (hs : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false)
    (hn : recordsOk c = true) {s s' : State} {t : List Leak} (e : Exec isa c s t s') : Sim₀ c c' s t :=
  (Exec.recs e hr (fpIdle_of hs hn)).same

/-! ## A function with frame records in those it calls is verified -/

/-- The bytes `α` says are among the `D` below the stack pointer of `s`. -/
abbrev Stk (D : Nat) (s : State) (α : Ghost) : Prop := Supp (s.sp.toNat - D) s.sp α

/-- What the records need of the contracts `k` of the code without them, and
`k'` of the code with them: `k'` has `D` bytes of stack, which no buffer holds,
and `k`, whose stack they may exceed, reads neither them nor the unknowns. -/
structure GhostOk (k k' : Contract isa) (D : Nat) : Prop where
  room : ∀ s, k'.pre s → D ≤ s.sp.toNat
  clr : ∀ s, k'.pre s → Clr (s.sp.toNat - D) s.sp s
  pre : ∀ s α U, k'.pre s → Stk D s α → k.pre (s.gh α U)
  refl : ∀ s, k'.pre s → k'.pub s s
  pub : ∀ s₁ s₂ α₁ α₂ U₁ U₂, k'.pre s₁ → k'.pre s₂ → k'.pub s₁ s₂ → Stk D s₁ α₁ → Stk D s₂ α₂ →
    k.pub (s₁.gh α₁ U₁) (s₂.gh α₂ U₂)
  sp : ∀ s₁ s₂, k'.pub s₁ s₂ → s₁.sp = s₂.sp
  post : ∀ s u α U V, k'.pre s → Stk D s α → k.post (s.gh α U) (u.gh (fun _ => none) V) → k'.post s u
  sat : ∃ s, k'.pre s

/-- `Sim₀` for runs that return with the link register, `r`, they started with,
with room for `d` bytes of stack, which the memory `m₀` has as they find them. -/
def Sim₁ (d : Nat) (c c' : Prog isa) (σ₀ : State) (t : List Leak) : Prop :=
  ∀ lo : Nat, lo + d ≤ σ₀.sp.toNat → ∃ t' k, ∀ (f r : BitVec 64) (m₀ : Mem) (W V : Nat → BitVec 64) (β : Ghost),
    Supp lo σ₀.sp β → ∃ U α, Supp lo σ₀.sp α ∧ ∀ τ σ', τ.sp = σ₀.sp → τ.gpr .x29 = f → τ.gpr .x30 = r → τ.unknowns = W →
      (∀ x : Addr, lo ≤ x.toNat → x.toNat < σ₀.sp.toNat → τ.mem x = m₀ x) →
      Clr lo σ₀.sp τ → (∀ n ∈ inames c, σ₀.syms n = τ.syms n) → Exec isa c (τ.gh α U) t σ' → σ'.gpr .x30 = r →
      ∃ τ', Exec isa c' τ t' τ' ∧ σ' = τ'.gh β V ∧ τ'.unknowns = (fun m => W (m + k))

theorem Sim₀.ret {c c' : Prog isa} {σ₀ : State} {t : List Leak} (h : Sim₀ c c' σ₀ t) :
    Sim₁ (16 * c'.aarch64Depth) c c' σ₀ t := by
  intro lo hlo
  obtain ⟨t', k, h⟩ := h lo hlo
  refine ⟨t', k, fun f r _ W V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h f W V β hβ
  exact ⟨U, α, hα, fun τ σ' h₁ h₂ _ h₃ _ h₄ h₅ e _ => h τ σ' h₁ h₂ h₃ h₄ h₅ e⟩

/-- `plain` code run with a frame record of its own. -/
theorem Sim.own {fr : Frames} {c c' : Prog isa} {σ₀ : State} {t : List Leak} (h : Sim fr false 1 c c' σ₀ t) (hp : plain c fr = true)
    (ht : fr = .go → tight c' = true) : Sim₁ (16 * (framedAs fr c').aarch64Depth) c (framedAs fr c') σ₀ t := by
  intro lo hlo
  obtain ⟨t', k, h⟩ := h.wrap (j := 0) hp ht hlo rfl (by decide)
  refine ⟨t', k, fun f r _ W V β hβ => ?_⟩
  obtain ⟨U, α, hα, -, h⟩ := h f f r W V β (fun _ => rfl) hβ fun _ x h₁ h₂ => absurd h₂ (Nat.not_lt.mpr h₁)
  refine ⟨U, α, hα, fun τ σ' h₁ h₂ h₃ h₄ _ h₅ h₆ e hr => ?_⟩
  rw [← src_self, h₁, h₂] at e
  obtain ⟨τ', e', rfl, h₇, h₈⟩ := h τ σ' h₁ h₂ h₃ h₄ h₅ h₆ e hr
  refine ⟨τ', e', ?_, h₇⟩
  rw [← h₁, ← (Exec.rdwr e').2.2, ← h₈]; exact src_self τ' β V

/-- The runs of the code with the records, `c'`, and of that without them, `c`,
from every state that agrees with `s₀` on what is public. -/
theorem Recs.run {c c' : Prog isa} {k k' : Contract isa} {d D : Nat}
    (hsim : ∀ {s s' t}, Exec isa c s t s' → Sim₁ d c c' s t)
    (h : Verified target c k) (hfp : FpSafe isa c k) (hd : d ≤ D)
    (hk : GhostOk k k' D) (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n) :
    ∀ s₀, k'.pre s₀ → ∃ t', ∀ (f r : BitVec 64) (m₀ : Mem) W, ∃ U α V, Stk D s₀ α ∧ ∀ s, k'.pre s → k'.pub s₀ s →
      s.gpr .x29 = f → s.gpr .x30 = r → (∀ x, (∀ r ∈ s.rd ++ s.wr, ¬ r.Contains x 1) → s.mem x = m₀ x) → s.unknowns = W →
      ∃ t σ' u, Exec isa c (s.gh α U) t σ' ∧ abiPreserved (s.gh α U) σ' ∧ k.post (s.gh α U) σ' ∧ Exec isa c' s t' u ∧
        σ' = u.gh (fun _ => none) V ∧ u.gpr .x29 = f := by
  obtain ⟨hcor, hct, -⟩ := h
  have hkept := hfp.kept
  have hno : ∀ s, Stk D s fun _ => none := fun s x hx => absurd rfl hx
  intro s₀ h₀
  obtain ⟨t, σ₀', e₀, -, -⟩ := hcor _ (hk.pre s₀ _ s₀.unknowns h₀ (hno s₀))
  have hroom := hk.room s₀ h₀
  obtain ⟨t', n, h⟩ := hsim e₀ (s₀.sp.toNat - D) (by show _ ≤ s₀.sp.toNat; omega_using [hroom, hd])
  refine ⟨t', fun f r m₀ W => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h f r m₀ W (fun m => W (m + n)) (fun _ => none) (hno s₀)
  refine ⟨U, α, fun m => W (m + n), hα, fun s hs hp hx hr hm hu => ?_⟩
  have hsp := hk.sp _ _ hp
  have hα' : Stk D s α := by unfold Stk; rw [← hsp]; exact hα
  have hs' := hk.pre s α U hs hα'
  obtain ⟨t₂, σ', e, ha, hq⟩ := hcor _ hs'
  obtain rfl := hct _ _ _ _ _ _ (hk.pre s₀ _ s₀.unknowns h₀ (hno s₀)) hs' (hk.pub _ _ _ _ _ _ h₀ hs hp (hno s₀) hα') e₀ e
  have hclr : Clr (s₀.sp.toNat - D) s₀.sp s := by have := hk.clr s hs; rw [← hsp] at this; exact this
  obtain ⟨u, e', rfl, -⟩ := h s σ' hsp.symm hx hr hu (fun x h₁ h₂ => hm x fun r hr hx => hclr r hr x hx ⟨h₁, h₂⟩) hclr (hf _ _ hp) e
    ((ha.1 .x30 (by decide)).trans hr)
  exact ⟨t, _, u, e, ha, hq, e', rfl, (hkept _ _ _ hs' e).trans hx⟩

/-- Code verified for a function, whose called functions' records are in its
stack, is verified with them. -/
theorem Recs.verifiedOf {c c' : Prog isa} {k k' : Contract isa} {d D : Nat}
    (hsim : ∀ {s s' t}, Exec isa c s t s' → Sim₁ d c c' s t)
    (h : Verified target c k) (hfp : FpSafe isa c k) (hd : d ≤ D)
    (hk : GhostOk k k' D) (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n) :
    Verified target c' k' := by
  have hrun := Recs.run hsim h hfp hd hk hf
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hk.sat⟩
  · obtain ⟨t', h⟩ := hrun s hs
    obtain ⟨U, α, V, hα, h⟩ := h _ _ s.mem _
    obtain ⟨t, σ', u, -, ha, hq, e, rfl, -⟩ := h s hs (hk.refl s hs) rfl rfl (fun _ _ => rfl) rfl
    exact ⟨t', u, e, ha, hk.post s u α U V hs hα hq⟩
  · obtain ⟨t', h⟩ := hrun s₁ h₁
    obtain ⟨_, _, _, -, h'⟩ := h (s₁.gpr .x29) (s₁.gpr .x30) s₁.mem s₁.unknowns
    obtain ⟨_, _, _, -, -, -, x₁, -⟩ := h' s₁ h₁ (hk.refl s₁ h₁) rfl rfl (fun _ _ => rfl) rfl
    obtain ⟨_, _, _, -, h'⟩ := h (s₂.gpr .x29) (s₂.gpr .x30) s₂.mem s₂.unknowns
    obtain ⟨_, _, _, -, -, -, x₂, -⟩ := h' s₂ h₂ hp rfl rfl (fun _ _ => rfl) rfl
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]

/-- And so is a function with its cleanup, which leaves no secret either. -/
theorem Recs.scrubbed {c c' : Prog isa} {k k' : Contract isa} {rb d D : Nat}
    (hr : c'.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false)
    (hsim : ∀ {s s' t}, Exec isa c s t s' → Sim₁ d c c' s t)
    (h : VerifiedScrubbed target c k rb) (hd : d ≤ D)
    (hk : GhostOk k k' D) (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n) :
    VerifiedScrubbed target c' k' rb := by
  have hrun := Recs.run hsim h.verified h.fpSafe hd hk hf
  have hres := h.noResidue
  refine ⟨Recs.verifiedOf hsim h.verified h.fpSafe hd hk hf,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, (fun ty _ h => by cases ty <;> cases h),
    ⟨hr, fun s t s' hs e => ?_⟩⟩
  · obtain ⟨t', h⟩ := hrun s₁ h₁
    obtain ⟨U, α, V, hα, h⟩ := h (s₁.gpr .x29) (s₁.gpr .x30) s₁.mem s₁.unknowns
    have h29 := ho.2.2.1 .x29 (by decide)
    have h30 := ho.2.2.1 .x30 (by decide)
    have hsp := hk.sp _ _ hp
    have hα' : Stk D s₂ α := by unfold Stk; rw [← hsp]; exact hα
    obtain ⟨u₁, _, v₁, f₁, -, -, x₁, rfl, y₁⟩ := h s₁ h₁ (hk.refl s₁ h₁) rfl rfl (fun _ _ => rfl) rfl
    obtain ⟨u₂, _, v₂, f₂, -, -, x₂, rfl, y₂⟩ := h s₂ h₂ hp h29.symm h30.symm
      (fun x hx => (ho.2.2.2.2.2.2.2.2.2.2.2 x (by rw [ho.1, ho.2.1]; exact hx)).symm) hu.symm
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂⟩ := ho
    have o := hres _ _ _ _ _ _ (hk.pre s₁ α U h₁ hα) (hk.pre s₂ α U h₂ hα') (hk.pub _ _ _ _ _ _ h₁ h₂ hp hα hα') ?_ rfl f₁ f₂
    · exact o
    exact ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, fun x hx => congrArg (Option.getD (α x)) (r₁₂ x hx)⟩
  · obtain ⟨t', h⟩ := hrun s hs
    obtain ⟨_, _, _, -, h'⟩ := h (s.gpr .x29) (s.gpr .x30) s.mem s.unknowns
    obtain ⟨_, _, _, -, -, -, x, -, y⟩ := h' s hs (hk.refl s hs) rfl rfl (fun _ _ => rfl) rfl
    rw [(Exec.det e x).2]; exact y

/-! ## The contracts of `Sig.contract` -/

/-- What the records need of a calling convention: that it reads neither the
unknowns nor the bytes below the stack pointer. -/
structure RecAbi (A : Abi isa) : Prop where
  args : ∀ ws f, A.args ws = some f → ∀ n s α U, A.wf ws n s → (∀ x, s.sp.toNat ≤ x.toNat → α x = none) →
    f (s.gh α U) = f s
  len : ∀ ws f, A.args ws = some f → ∀ s, (f s).length = ws.length
  area : ∀ ws s α U, A.argArea ws (s.gh α U) = A.argArea ws s
  reserved : ∀ n s, A.reserved n s = stackBelow s.sp n
  room : ∀ ws n s, A.wf ws n s → n ≤ s.sp.toNat
  wf : ∀ ws n N s α U, A.wf ws N s → n ≤ N → Stk N s α → A.wf ws n (s.gh α U)
  regions : ∀ ws n s, A.wf ws n s → ∀ r ∈ s.rd ++ s.wr,
    r ∈ A.rd s ++ A.wr s ∨ ∀ q ∈ stackBelow s.sp n, r.Disjoint q
  pub : ∀ s₁ s₂ α₁ α₂ U₁ U₂, A.pub s₁ s₂ → A.pub (s₁.gh α₁ U₁) (s₂.gh α₂ U₂)
  pubRefl : ∀ s, A.pub s s
  pubSp : ∀ s₁ s₂, A.pub s₁ s₂ → s₁.sp = s₂.sp
  mem : ∀ s, A.mem s = s.mem
  rd : ∀ s α U, A.rd (s.gh α U) = A.rd s
  wr : ∀ s, A.wr s = s.wr
  ret : ∀ s, A.ret s = s.gpr .x0
  sym : ∀ f, A.sym = some f → ∀ s α U, f (s.gh α U) = f s

theorem Stk.below {N : Nat} {s : State} {α : Ghost} (h : Stk N s α) (hN : N ≤ s.sp.toNat) {x : Addr} (hx : α x ≠ none) :
    ∀ q, q = below s.sp N → q.Contains x 1 := by
  rintro q rfl
  obtain ⟨h₁, h₂⟩ := h x hx
  have := s.sp.isLt
  simp only [Region.Contains]
  bv_omega

/-- A region the `N` bytes below the stack pointer are apart from holds none
of the bytes. -/
theorem Stk.none_of {N : Nat} {s : State} {α : Ghost} (h : Stk N s α) (hN : N ≤ s.sp.toNat) {r : Region}
    (hr : ∀ q ∈ stackBelow s.sp N, r.Disjoint q) {x : Addr} (hx : r.Contains x 1) : α x = none := by
  by_contra hn
  have h0 : 0 < N := by
    obtain ⟨h₁, h₂⟩ := h x hn; omega_using [h₁, h₂]
  exact hr _ (by rw [stackBelow_pos _ h0]; exact List.mem_singleton_self _) x hx (h.below hN hn _ rfl)

theorem RecAbi.abi : RecAbi abi where
  args ws f h n s α U hw hα := by
    simp only [VG.AArch64.abi] at h hw
    have hst : ¬ ws.length ≤ argRegs.length → ∀ i < ws.length - argRegs.length, stackArg (s.gh α U) i = stackArg s i := by
      intro hl i hi
      rw [ite_eq_right hl] at hw
      simp only [stackArg, stackArgAddr, Mem.readW]
      refine congrArg (BitVec.setWidth 64) (ov_read fun x hx => hα x ?_)
      have := hw.2
      have h' : s.sp.toNat + 8 * i + 8 ≤ 2 ^ 64 := by omega_using [hi, this]
      have hx : (x - (s.sp + BitVec.ofNat 64 (8 * i))).toNat < 8 := hx
      bv_omega
    by_cases hl : ws.length ≤ argRegs.length
    · rw [ite_eq_left hl] at h; cases h; rfl
    · rw [ite_eq_right hl] at h
      split at h
      · cases h
        exact congrArg _ (List.map_congr_left fun i hi => hst hl i (List.mem_range.mp hi))
      · split at h
        · cases h
          exact congrArg _ (List.map_congr_left fun i hi => hst hl i (List.mem_range.mp hi))
        · cases h
  len ws f h s := by
    simp only [VG.AArch64.abi] at h
    by_cases hl : ws.length ≤ argRegs.length
    · rw [ite_eq_left hl] at h; cases h
      rw [List.length_map, List.length_take]; exact Nat.min_eq_left hl
    · have : argRegs.length + (ws.length - argRegs.length) = ws.length := Nat.add_sub_cancel' (Nat.le_of_not_le hl)
      rw [ite_eq_right hl] at h
      split at h
      · cases h; rw [List.length_append, List.length_map, List.length_map, List.length_range]; exact this
      · split at h
        · cases h; rw [List.length_append, List.length_map, List.length_map, List.length_range]; exact this
        · cases h
  area _ _ _ _ := rfl
  reserved _ _ := rfl
  room ws n s h := by
    simp only [VG.AArch64.abi] at h
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      split at h
      · exact h
      · exact h.1
  wf ws n N s α U h hn _ := by
    simp only [VG.AArch64.abi] at h ⊢
    cases n with
    | zero =>
      split
      · trivial
      · rename_i hl; rw [ite_eq_right hl] at h; exact ⟨trivial, h.2⟩
    | succ n =>
      cases N with
      | zero => exact absurd hn (Nat.not_succ_le_zero _)
      | succ N =>
        split
        · rename_i hl; rw [ite_eq_left hl] at h; exact Nat.le_trans hn h
        · rename_i hl; rw [ite_eq_right hl] at h; exact ⟨Nat.le_trans hn h.1, h.2⟩
  regions _ _ _ _ _ hr := .inl hr
  pub _ _ _ _ _ _ h := h
  pubRefl _ := ⟨rfl, rfl⟩
  pubSp _ _ h := h.1
  mem _ := rfl
  rd _ _ _ := rfl
  wr _ := rfl
  ret _ := rfl
  sym f h _ _ _ := by cases h; rfl

/-- A contract some state satisfies is satisfied with less stack
(`FrameAbi.stackMono` with arguments on the stack too). -/
theorem RecAbi.stackMono {A : Abi isa} (h : RecAbi A) {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {n N : Nat}
    (hn : n ≤ N) (hs : ∃ s, (sig.contract A pre post wa N leak).pre s) :
    ∃ s, (sig.contract A pre post wa n leak).pre s := by
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, preMono_of hn (fun n => h.reserved n s) (fun hw => ⟨.inr (h.room _ _ _ hw),
    h.wf _ n N s (fun _ => none) s.unknowns hw hn fun x hx => absurd rfl hx⟩) hs⟩

/-- `RecAbi.stackMono` for a function that is passed the tables of functions `ts`. -/
theorem RecAbi.stackMonoT {A : Abi isa} (h : RecAbi A) {sig : Sig} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words (A.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (A.withTables sig ts).ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words (A.withTables sig ts).ptrBits) (Mem → List Nat))} {n N : Nat}
    (hn : n ≤ N) (hs : ∃ s, (sig.contract (A.withTables sig ts) pre post wa N leak).pre s) :
    ∃ s, (sig.contract (A.withTables sig ts) pre post wa n leak).pre s := by
  cases ts with
  | nil => exact h.stackMono hn hs
  | cons t ts =>
    obtain ⟨s, hs⟩ := hs
    exact ⟨s, preMono_of hn (fun n => h.reserved n s) (fun hw => ⟨.inr (h.room _ _ _ hw.1),
      h.wf _ n N s (fun _ => none) s.unknowns hw.1 hn fun x hx => absurd rfl hx, hw.2⟩) hs⟩

theorem RecAbi.withFns {A : Abi isa} (h : RecAbi A) (fns : List String) : RecAbi (A.withFns fns) := by
  cases fns with
  | nil => exact h
  | cons f fns => exact { h with
      pub := fun _ _ _ _ _ _ hp => ⟨h.pub _ _ _ _ _ _ hp.1, hp.2⟩
      pubRefl := fun _ => ⟨h.pubRefl _, fun _ _ => rfl⟩
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1 }

theorem RecAbi.withConsts {A : Abi isa} (h : RecAbi A) (cs : List (String × List (BitVec 64))) :
    RecAbi (A.withConsts cs) := by
  unfold Abi.withConsts
  split
  · exact h
  · exact h
  · rename_i f hf _
    have hs := h.sym f hf
    exact { h with
      args := fun ws g hg n s α U hw hα => h.args ws g hg n s α U hw.1 hα
      room := fun ws n s hw => h.room ws n s hw.1
      wf := fun ws n N s α U hw hn hα => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
        have hN := h.room _ _ _ h₁
        refine ⟨h.wf ws n N s α U h₁ hn hα, by rw [h.rd, hs]; exact h₂, ?_, ?_, by rw [hs]; exact h₅⟩
        · rw [hs]
          intro c hc i hi
          rw [← h₃ c hc i hi, h.mem, h.mem]
          obtain ⟨hb, -, hd⟩ := h₄ ⟨f s c.1, 8 * c.2.length⟩ (List.mem_map_of_mem hc)
          rw [h.reserved] at hd
          refine congrArg (BitVec.setWidth 64) (ov_read fun x hx => hα.none_of hN hd ?_)
          have hx : (x - (f s c.1 + BitVec.ofNat 64 (8 * i))).toNat < 8 := hx
          simp only [Region.Contains]
          bv_omega
        · rw [hs]
          intro t ht
          obtain ⟨p, q, r⟩ := h₄ t ht
          refine ⟨p, by rw [h.wr] at q ⊢; exact q, fun x hx => ?_⟩
          rw [h.reserved] at r hx
          have hx : x ∈ stackBelow s.sp n := hx
          rcases Nat.eq_zero_or_pos n with rfl | h0
          · cases hx
          rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
          exact (r _ (by rw [stackBelow_pos _ (by omega_using [h0, hn])]; exact List.mem_singleton_self _)).sub_right
            (below_sub hn (Nat.lt_of_le_of_lt hN s.sp.isLt))
      regions := fun ws n s hw r hr => by
        obtain ⟨h₁, h₂, -, h₄, -⟩ := hw
        rcases h.regions ws n s h₁ r hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · rw [← List.take_append_drop ((A.rd s).length - _) (A.rd s)] at hr
            rcases List.mem_append.mp hr with hr | hr
            · exact .inl (List.mem_append_left _ hr)
            · rw [h₂] at hr
              have := (h₄ r hr).2.2
              rw [h.reserved] at this
              exact .inr this
          · exact .inl (List.mem_append_right _ hr)
        · exact .inr hr
      pub := fun _ _ _ _ _ _ hp => ⟨h.pub _ _ _ _ _ _ hp.1, by rw [hs, hs]; exact hp.2⟩
      pubRefl := fun _ => ⟨h.pubRefl _, fun _ _ => rfl⟩
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1
      rd := fun s α U => by show List.take _ _ = List.take _ _; rw [h.rd] }

/-! ## Lists of slices and tables of functions -/

theorem descRegion_reads {pb : Nat} {m m' : Mem} {p : Addr} {n i j : Nat} (hi : i < n) (hj : j ≤ 1)
    (h : ∀ a, (Sig.descRegion pb p n).Contains a 1 → m a = m' a) :
    m.readW (p + BitVec.ofNat 64 (i * (2 * (pb / 8))) + BitVec.ofNat 64 (pb / 8 * j)) pb =
      m'.readW (p + BitVec.ofNat 64 (i * (2 * (pb / 8))) + BitVec.ofNat 64 (pb / 8 * j)) pb := by
  refine EntryLocal.readW_ctx fun k hk => EntryLocal.byte_ctx (n := n * (2 * (pb / 8))) h
    (EntryLocal.off_ofNat (EntryLocal.off_ofNat rfl)) ?_
  have h₁ : (i + 1) * (2 * (pb / 8)) ≤ n * (2 * (pb / 8)) := Nat.mul_le_mul_right _ hi
  have h₂ : pb / 8 * j ≤ pb / 8 * 1 := Nat.mul_le_mul_left _ hj
  rw [Nat.add_mul] at h₁
  omega_using [h₁, h₂, hk]

theorem lists_congr {pb : Nat} {m m' : Mem} : ∀ {ps : List (String × Param)} {vs : List (BitVec 64)},
    (∀ r ∈ Sig.lists pb m ps vs, ∀ a, r.Contains a 1 → m a = m' a) → Sig.lists pb m' ps vs = Sig.lists pb m ps vs
  | [], _, _ => by simp only [Sig.lists]
  | (_, .int ..) :: ps, _ :: vs, h | (_, .array ..) :: ps, _ :: vs, h | (_, .slice ..) :: ps, _ :: _ :: vs, h
  | (_, .inOutSlice ..) :: ps, _ :: _ :: _ :: vs, h => by
    simp only [Sig.lists] at h ⊢; exact lists_congr h
  | (_, .table _) :: ps, _ :: vs, h => by
    simp only [Sig.lists] at h ⊢; rw [lists_congr (List.forall_mem_cons.mp h).2]
  | (_, .slices e _) :: ps, p :: n :: vs, h => by
    simp only [Sig.lists, List.cons_append] at h ⊢
    obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.mp h
    rw [lists_congr (List.forall_mem_append.mp h₂).2]
    refine congrArg (fun l => _ :: (l ++ _)) (List.map_congr_left fun i hi => ?_)
    have hi := List.mem_range.mp hi
    have e₀ := descRegion_reads (j := 0) hi (Nat.zero_le _) h₁
    have e₁ := descRegion_reads (j := 1) hi (Nat.le_refl _) h₁
    rw [Nat.mul_zero, BitVec.add_zero] at e₀
    rw [Nat.mul_one] at e₁
    simp only [e₀, e₁]
  | (_, .int ..) :: _, [], _ | (_, .array ..) :: _, [], _ | (_, .slice ..) :: _, [], _ | (_, .inOutSlice ..) :: _, [], _
  | (_, .table ..) :: _, [], _ | (_, .slices ..) :: _, [], _ | (_, .slices ..) :: _, [_], _
  | (_, .slice ..) :: _, [_], _ | (_, .inOutSlice ..) :: _, [_], _ | (_, .inOutSlice ..) :: _, [_, _], _ => rfl

theorem descs_lists {pb : Nat} {m : Mem} : ∀ {ps : List (String × Param)} {vs : List (BitVec 64)},
    ∀ r ∈ Sig.descs pb ps vs, r ∈ Sig.lists pb m ps vs
  | [], _, _, h => by simp only [Sig.descs] at h; cases h
  | (_, .int ..) :: ps, _ :: vs, r, h | (_, .array ..) :: ps, _ :: vs, r, h | (_, .slice ..) :: ps, _ :: _ :: vs, r, h
  | (_, .inOutSlice ..) :: ps, _ :: _ :: _ :: vs, r, h => by
    simp only [Sig.descs, Sig.lists] at h ⊢; exact descs_lists r h
  | (_, .table _) :: ps, _ :: vs, r, h => by
    simp only [Sig.descs, Sig.lists] at h ⊢; exact .tail _ (descs_lists r h)
  | (_, .slices e _) :: ps, p :: n :: vs, r, h => by
    simp only [Sig.descs, Sig.lists, List.cons_append] at h ⊢
    cases h with
    | head => exact .head _
    | tail _ h => exact .tail _ (List.mem_append_right _ (descs_lists r h))
  | (_, .int ..) :: _, [], _, h | (_, .array ..) :: _, [], _, h | (_, .slice ..) :: _, [], _, h
  | (_, .inOutSlice ..) :: _, [], _, h | (_, .table ..) :: _, [], _, h | (_, .slices ..) :: _, [], _, h
  | (_, .slices ..) :: _, [_], _, h | (_, .slice ..) :: _, [_], _, h | (_, .inOutSlice ..) :: _, [_], _, h
  | (_, .inOutSlice ..) :: _, [_, _], _, h => by cases h

/-- Each table of `ts` is passed in a parameter for a table that has as many
words as each of those it may be. -/
def tablesFit (ps : List (String × Param)) (ts : List (String × List FnTable)) : Bool :=
  ts.all fun t => match ps.find? (·.1 = t.1) with
    | some (_, .table I) => t.2.all fun T => T.fns.length + T.data.length ≤ I.words
    | _ => false

theorem table_mem {pb : Nat} {m : Mem} {x : String} {I : TableIface} : ∀ {ps : List (String × Param)} {k : Nat}
    {vs : List (BitVec 64)} {y : String}, vs.length = (ps.flatMap fun p => p.2.words pb).length →
      ps.find? (·.1 = x) = some (y, .table I) → Sig.wordIndex ps x = some k →
      Sig.tableRegion pb (vs.getD k 0) I.words ∈ Sig.lists pb m ps vs
  | [], _, _, _, _, h, _ => by cases h
  | (n, p) :: ps, k, vs, y, hl, h, hk => by
    rw [List.flatMap_cons, List.length_append] at hl
    simp only [List.find?_cons, Sig.wordIndex] at h hk
    by_cases hn : n = x
    · simp only [hn, decide_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h hk
      obtain ⟨-, rfl⟩ := h
      subst hk
      cases vs with
      | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
      | cons v vs => exact .head _
    · simp only [hn, decide_false, ite_false, Option.map_eq_some_iff] at h hk
      obtain ⟨k, hk, rfl⟩ := hk
      cases p with
      | int | array =>
        cases vs with
        | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        | cons v vs => exact table_mem (vs := vs) (Nat.succ.inj (hl.trans (Nat.add_comm 1 _))) h hk
      | table =>
        cases vs with
        | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        | cons v vs => exact .tail _ (table_mem (vs := vs) (Nat.succ.inj (hl.trans (Nat.add_comm 1 _))) h hk)
      | slice | slices =>
        rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        have hl : vs.length = _ := Nat.succ.inj (Nat.succ.inj (hl.trans (Nat.add_comm 2 _)))
        first
        | exact table_mem (vs := vs) hl h hk
        | exact .tail _ (List.mem_append_right _ (table_mem (vs := vs) hl h hk))
      | inOutSlice =>
        rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨z, vs⟩⟩⟩
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        exact table_mem (vs := vs) (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (hl.trans (Nat.add_comm 3 _))))) h hk

/-- Memories that agree on the function's tables hold the same tables there. -/
theorem tableHeld_congr {pb n : Nat} {m m' : Mem} {p : Addr} {ws : List (BitVec 64)} (hn : ws.length ≤ n)
    (h : ∀ a, (Sig.tableRegion pb p n).Contains a 1 → m a = m' a) : Abi.tableHeld pb m p ws ↔ Abi.tableHeld pb m' p ws := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [EntryLocal.readW_ctx (m := m) (m' := m') fun j hj => EntryLocal.byte_ctx (n := n * (pb / 8)) h
    (EntryLocal.off_ofNat rfl) ?_]
  have : (i + 1) * (pb / 8) ≤ n * (pb / 8) := Nat.mul_le_mul_right _ (Nat.le_trans hi hn)
  rw [Nat.add_mul, Nat.mul_comm i] at this
  omega_using [this, hj]

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack N : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- What a state that meets the contract with `N` bytes of stack says of those bytes. -/
theorem RecAbi.entry (hA : RecAbi A) (hloc : EntryLocal A.ptrBits sig pre post leak) (hN : stack ≤ N) {s : State}
    (hs : (sig.contract A pre post wa N leak).pre s) :
    ∃ f, A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some f ∧
      N ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, ∀ q ∈ stackBelow s.sp N, r.Disjoint q) ∧
      (f s).length = (sig.words A.ptrBits).length ∧ Curry.apply (sig.words A.ptrBits) pre (f s) s.mem ∧
      (∀ α, Stk N s α → EntryLocal.AgreeAll A.ptrBits s.mem (ov α s.mem) sig.params (f s)) ∧
      (∀ α, Stk N s α → ∀ r ∈ Sig.lists A.ptrBits s.mem sig.params (f s), ∀ a, r.Contains a 1 → α a = none) ∧
      ∀ α U, Stk N s α → f (s.gh α U) = f s ∧ (sig.contract A pre post wa stack leak).pre (s.gh α U) := by
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e, hA.mem] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
    have hroom := hA.room _ _ _ hwf
    have hlen := (hA.len _ f e s).trans (List.length_map _)
    rw [hA.reserved] at hres
    have hpre : Curry.apply (sig.words A.ptrBits) pre (f s) s.mem := by
      cases h : A.alignsBufs with
      | true => rw [h] at hpr; exact hpr.1
      | false => rw [h] at hpr; exact hpr
    have hno : ∀ α, Stk N s α → ∀ r ∈ Sig.lists A.ptrBits s.mem sig.params (f s), ∀ a, r.Contains a 1 → α a = none :=
      fun α hα r hr a ha => hα.none_of hroom (fun q hq x hx hx' => hres q hq (r, false)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr))) x hx' hx) ha
    have hag : ∀ α, Stk N s α → EntryLocal.AgreeAll A.ptrBits s.mem (ov α s.mem) sig.params (f s) :=
      fun α hα => ⟨fun b hb a ha => (ov_eq (hα.none_of hroom
        (fun q hq x hx hx' => hres q hq b (List.mem_append_left _ (List.mem_append_left _ hb)) x hx' hx) ha)).symm,
        fun r hr a ha => (ov_eq (hno α hα r hr a ha)).symm⟩
    refine ⟨f, rfl, hroom, fun r hr q hq => ?_, hlen, hpre, hag, hno, fun α U hα => ?_⟩
    · rcases hA.regions _ _ _ hwf r hr with hr | hr
      · rw [hrd, hwr] at hr
        rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr <;>
          exact (hres q hq a (List.mem_filter.mp ha).1).symm
      · exact hr q hq
    · have hf := hA.args _ f e N s α U hwf fun x hx => hα.none hx
      have hls : Sig.lists A.ptrBits (s.gh α U).mem sig.params (f s) = Sig.lists A.ptrBits s.mem sig.params (f s) :=
        lists_congr (hag α hα).2
      refine ⟨hf, ?_⟩
      rw [hf, hA.area, hA.rd, hA.wr, hA.reserved, hls]
      refine ⟨hA.wf _ _ _ _ _ _ hwf hN hα, hrd, by rw [hA.wr] at hwr; exact hwr, hpw, fun r hr a ha => ?_, hnw, ?_⟩
      · have hr : r ∈ stackBelow s.sp stack := hr
        rcases Nat.eq_zero_or_pos stack with h0 | h0
        · rw [h0] at hr; cases hr
        rw [stackBelow_pos _ h0, List.mem_singleton] at hr; subst hr
        exact (hres _ (by rw [stackBelow_pos _ (by omega_using [h0, hN])]; exact List.mem_singleton_self _) a ha).sub_left
          (below_sub hN (Nat.lt_of_le_of_lt hroom s.sp.isLt))
      · have := hloc.onPre _ _ _ hlen (hag α hα) hpre
        cases h : A.alignsBufs with
        | true => rw [h] at hpr; exact ⟨this, hpr.2⟩
        | false => exact this

/-- The contract with `N` bytes of stack is what the records need, of one with
as many or fewer. -/
theorem RecAbi.ghostOk (hA : RecAbi A) (hloc : EntryLocal A.ptrBits sig pre post leak) (hN : stack ≤ N)
    (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) :
    GhostOk (sig.contract A pre post wa stack leak) (sig.contract A pre post wa N leak) N := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s α U hs hα => ?_, fun s hs => ?_, fun s₁ s₂ α₁ α₂ U₁ U₂ h₁ h₂ hp hα₁ hα₂ => ?_,
    fun s₁ s₂ hp => hA.pubSp _ _ (contract_pub hp), fun s u α U V hs hα hq => ?_, hsat⟩
  · obtain ⟨_, _, h, _⟩ := hA.entry hloc hN hs; exact h
  · obtain ⟨_, -, h, hd, -⟩ := hA.entry hloc hN hs
    intro r hr x hx hx'
    have h0 : 0 < N := by omega_using [hx'.1, hx'.2]
    refine hd r hr _ (by rw [stackBelow_pos _ h0]; exact List.mem_singleton_self _) x hx ?_
    obtain ⟨h₁, h₂⟩ := hx'
    have := s.sp.isLt
    simp only [Region.Contains]
    bv_omega
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hA.entry hloc hN hs; exact (h α U hα).2
  · obtain ⟨f, e, _⟩ := hA.entry hloc hN hs
    simp only [Sig.contract, e]
    cases leak <;> exact ⟨by first | exact hA.pubRefl s | exact ⟨hA.pubRefl s, trivial⟩, fun _ _ => trivial, fun _ _ _ _ => trivial⟩
  · obtain ⟨f, e, _, _, hl₁, hp₁, ha₁, hn₁, hf₁⟩ := hA.entry hloc hN h₁
    obtain ⟨f', e', _, _, hl₂, hp₂, ha₂, -, hf₂⟩ := hA.entry hloc hN h₂
    rw [e] at e'; cases e'
    have hsp := hA.pubSp _ _ (contract_pub hp)
    simp only [Sig.contract, e, hA.mem] at hp ⊢
    rw [(hf₁ α₁ U₁ hα₁).1, (hf₂ α₂ U₂ hα₂).1]
    refine ⟨?_, hp.2.1, fun r hr i hi => ?_⟩
    · cases leak with
      | none => exact hA.pub _ _ _ _ _ _ hp.1
      | some g =>
        refine ⟨hA.pub _ _ _ _ _ _ hp.1.1, ?_⟩
        exact (hloc.onLeak g rfl _ _ _ hl₁ (ha₁ α₁ hα₁) hp₁).symm.trans
          (hp.1.2.trans (hloc.onLeak g rfl _ _ _ hl₂ (ha₂ α₂ hα₂) hp₂))
    · have hc : r.Contains (r.base + BitVec.ofNat 64 i) 1 := by
        simp only [Region.Contains]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
      have h (α : Ghost) (hα : Stk N s₁ α) := hn₁ α hα r (descs_lists r hr) _ hc
      exact (ov_eq (h α₁ hα₁)).trans ((hp.2.2 r hr i hi).trans (ov_eq (h α₂ (by unfold Stk; rw [hsp]; exact hα₂))).symm)
  · obtain ⟨f, e, _, _, hl₁, hp₁, ha₁, -, hf₁⟩ := hA.entry hloc hN hs
    simp only [Sig.contract, e] at hq ⊢
    rw [(hf₁ α U hα).1, hA.mem, hA.mem, hA.ret] at hq
    rw [hA.mem, hA.mem, hA.ret]
    have ha := ha₁ α hα
    exact hloc.onPost _ _ _ _ _ hl₁ ⟨fun b hb a h => (ha.1 b hb a h).symm, fun r hr a h => by
      rw [lists_congr ha.2] at hr; exact (ha.2 r hr a h).symm⟩
      (hloc.onPre _ _ _ hl₁ ha hp₁) hp₁ hq

end

/-- The bytes below the stack pointer are not among the tables' that the function is passed. -/
theorem tables_gh {sig : Sig} {ts : List (String × List FnTable)} {pb : Nat} {s : State} {α : Ghost}
    {U : Nat → BitVec 64} {vs : List (BitVec 64)} (hl : vs.length = (sig.words pb).length)
    (hn : ∀ r ∈ Sig.lists pb s.mem sig.params vs, ∀ a, r.Contains a 1 → α a = none)
    (ht : tablesFit sig.params ts = true) : ∀ t ∈ ts, ∀ p, (Sig.wordIndex sig.params t.1).map (fun k => vs.getD k 0) = some p →
      ∀ T ∈ t.2, (Abi.tableHeld pb s.mem p (T.words isa s) ↔ Abi.tableHeld pb (ov α s.mem) p (T.words isa (s.gh α U))) := by
  intro t h p hp T hT
  have h := List.all_eq_true.mp ht t h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
  split at h
  · next y I e =>
    have hT := of_decide_eq_true (List.all_eq_true.mp h T hT)
    refine tableHeld_congr (n := I.words) ?_ fun a ha => (ov_eq (hn _ (table_mem hl e hk) a ha)).symm
    rw [FnTable.words, List.length_append, List.length_map]; exact hT
  · cases h

/-- `ghostOk` of a function that is passed tables of functions. -/
theorem RecAbi.ghostOkT {A : Abi isa} {sig : Sig} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words (A.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (A.withTables sig ts).ptrBits}
    {wa : Bool} {stack N : Nat} {leak : Option (Curry (sig.words (A.withTables sig ts).ptrBits) (Mem → List Nat))}
    (hA : RecAbi A) (hloc : EntryLocal (A.withTables sig ts).ptrBits sig pre post leak) (hN : stack ≤ N)
    (ht : tablesFit sig.params ts = true) (hsat : ∃ s, (sig.contract (A.withTables sig ts) pre post wa N leak).pre s) :
    GhostOk (sig.contract (A.withTables sig ts) pre post wa stack leak)
      (sig.contract (A.withTables sig ts) pre post wa N leak) N := by
  cases ts with
  | nil => exact hA.ghostOk hloc hN hsat
  | cons t ts =>
    change Curry (sig.words A.ptrBits) (Mem → Prop) at pre
    change sig.Post A.ptrBits at post
    change Option (Curry (sig.words A.ptrBits) (Mem → List Nat)) at leak
    change EntryLocal A.ptrBits sig pre post leak at hloc
    have hpre : ∀ {n s}, (sig.contract (A.withTables sig (t :: ts)) pre post wa n leak).pre s →
        (sig.contract A pre post wa n leak).pre s := by
      intro n s h
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · exact ⟨h.1.1, h.2⟩
    have hpub : ∀ {n n' s₁ s₂}, (sig.contract (A.withTables sig (t :: ts)) pre post wa n leak).pub s₁ s₂ →
        (sig.contract A pre post wa n' leak).pub s₁ s₂ := by
      intro n n' s₁ s₂ h
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · cases leak with
        | none => exact ⟨h.1.1, h.2⟩
        | some g => exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩
    have g := hA.ghostOk hloc hN (hsat.imp fun s h => hpre h)
    refine ⟨fun s hs => g.room s (hpre hs), fun s hs => g.clr s (hpre hs), fun s α U hs hα => ?_, fun s hs => ?_,
      fun s₁ s₂ α₁ α₂ U₁ U₂ h₁ h₂ hp hα₁ hα₂ => ?_, fun s₁ s₂ hp => g.sp _ _ (hpub hp),
      fun s u α U V hs hα hq => g.post s u α U V (hpre hs) hα hq, hsat⟩
    · have hg := g.pre s α U (hpre hs) hα
      obtain ⟨f, e, -, -, hl, -, -, hn, hf⟩ := hA.entry hloc hN (hpre hs)
      have hT := tables_gh (U := U) hl (hn α hα) ht
      simp only [Sig.contract, Abi.withTables, e, hA.mem] at hs hg ⊢
      refine ⟨⟨hg.1, fun u hu => ?_, hs.1.2.2⟩, hg.2⟩
      obtain ⟨p, hp, T, hT', h⟩ := hs.1.2.1 u hu
      exact ⟨p, by rw [(hf α U hα).1]; exact hp, T, hT', (hT u hu p hp T hT').mp h⟩
    · have hg := g.refl s (hpre hs)
      obtain ⟨f, e, -⟩ := hA.entry hloc hN (hpre hs)
      have hP : (∀ x ∈ (t :: ts).flatMap (fun t => t.2.flatMap (·.fns)), isa.fnAddr s x = isa.fnAddr s x) ∧
        ∀ u ∈ t :: ts, ∀ p₁ p₂, (Sig.wordIndex sig.params u.1).map (fun k => (f s).getD k 0) = some p₁ →
          (Sig.wordIndex sig.params u.1).map (fun k => (f s).getD k 0) = some p₂ →
          ∀ T ∈ u.2, (Abi.tableHeld A.ptrBits s.mem p₁ (T.words isa s) ↔ Abi.tableHeld A.ptrBits s.mem p₂ (T.words isa s)) :=
        ⟨fun _ _ => rfl, fun _ _ _ _ h₁ h₂ _ _ => by rw [h₁] at h₂; cases h₂; exact Iff.rfl⟩
      simp only [Sig.contract, Abi.withTables, e, hA.mem] at hg ⊢
      cases leak with
      | none => exact ⟨⟨hg.1, fun _ _ => trivial, hP.2⟩, hg.2⟩
      | some g => exact ⟨⟨⟨hg.1.1, fun _ _ => trivial, hP.2⟩, hg.1.2⟩, hg.2⟩
    · have hg := g.pub s₁ s₂ α₁ α₂ U₁ U₂ (hpre h₁) (hpre h₂) (hpub hp) hα₁ hα₂
      obtain ⟨f, e, -, -, hl₁, -, -, hn₁, hf₁⟩ := hA.entry hloc hN (hpre h₁)
      obtain ⟨f', e', -, -, hl₂, -, -, hn₂, hf₂⟩ := hA.entry hloc hN (hpre h₂)
      rw [e] at e'; cases e'
      have hT₁ := tables_gh (U := U₁) hl₁ (hn₁ α₁ hα₁) ht
      have hT₂ := tables_gh (U := U₂) hl₂ (hn₂ α₂ hα₂) ht
      have hP : (∀ x ∈ (t :: ts).flatMap (fun t => t.2.flatMap (·.fns)), isa.fnAddr s₁ x = isa.fnAddr s₂ x) ∧
        ∀ u ∈ t :: ts, ∀ p₁ p₂, (Sig.wordIndex sig.params u.1).map (fun k => (f s₁).getD k 0) = some p₁ →
          (Sig.wordIndex sig.params u.1).map (fun k => (f s₂).getD k 0) = some p₂ →
          ∀ T ∈ u.2, (Abi.tableHeld A.ptrBits s₁.mem p₁ (T.words isa s₁) ↔ Abi.tableHeld A.ptrBits s₂.mem p₂ (T.words isa s₂)) := by
        simp only [Sig.contract, Abi.withTables, e, hA.mem] at hp
        cases leak with
        | none => exact ⟨fun x hx => hp.1.2.1 x hx, fun u hu => hp.1.2.2 u hu⟩
        | some g => exact ⟨fun x hx => hp.1.1.2.1 x hx, fun u hu => hp.1.1.2.2 u hu⟩
      have hP' : (∀ x ∈ (t :: ts).flatMap (fun t => t.2.flatMap (·.fns)), isa.fnAddr s₁ x = isa.fnAddr s₂ x) ∧
        ∀ u ∈ t :: ts, ∀ p₁ p₂, (Sig.wordIndex sig.params u.1).map (fun k => (f s₁).getD k 0) = some p₁ →
          (Sig.wordIndex sig.params u.1).map (fun k => (f s₂).getD k 0) = some p₂ →
          ∀ T ∈ u.2, (Abi.tableHeld A.ptrBits (ov α₁ s₁.mem) p₁ (T.words isa s₁) ↔
            Abi.tableHeld A.ptrBits (ov α₂ s₂.mem) p₂ (T.words isa s₂)) :=
        ⟨hP.1, fun t ht p₁ p₂ h₁ h₂ T hT => (hT₁ t ht p₁ h₁ T hT).symm.trans
          ((hP.2 t ht p₁ p₂ h₁ h₂ T hT).trans (hT₂ t ht p₂ h₂ T hT))⟩
      simp only [Sig.contract, Abi.withTables, e, hA.mem, (hf₁ α₁ U₁ hα₁).1, (hf₂ α₂ U₂ hα₂).1] at hg ⊢
      cases leak with
      | none => exact ⟨⟨hg.1, hP'⟩, hg.2⟩
      | some g => exact ⟨⟨⟨hg.1.1, hP'⟩, hg.1.2⟩, hg.2⟩

/-! ## `recordCalls` -/

section
variable {skip : List String} {fr : Frames} {lf : Bool}

theorem recordWith_recs {f : Nat → Prog isa → Prog isa} (hf : ∀ j c, Recs fr lf j c (f j c)) {j : Nat} :
    ∀ c, Recs fr lf j c (recordWith f skip fr lf j c)
  | .block _ => .block _
  | .seq a b => .seq (recordWith_recs hf a) (recordWith_recs hf b)
  | .ite _ t e => .ite (recordWith_recs hf t) (recordWith_recs hf e)
  | .loop b _ => .loop (recordWith_recs hf b)
  | .frame _ b _ => .frame (recordWith_recs hf b)
  | .call n b => by
    simp only [recordWith]
    cases hl : isLeaf b with
    | true => exact .leaf hl
    | false =>
    simp only [Bool.false_eq_true, ite_false]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .callRec h.1.1.2 (by omega_using [h.2]) (hf _ b)
    · exact .call hl (recordWith_recs hf b)
  | .icall _ _ b nx => by
    simp only [recordWith]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .icallRec h.1.1.2 (by omega_using [h.2]) (hf _ b) (recordWith_recs hf nx)
    · exact .icall (recordWith_recs hf b) (recordWith_recs hf nx)

theorem recordFrom_recs : ∀ d j c, Recs fr lf j c (recordFrom skip fr lf d j c)
  | 0, 0, c => Recs.refl c
  | 0, _ + 1, c => recordNone_recs c
  | d + 1, _, c => recordWith_recs (recordFrom_recs d) c

theorem recordCalls_recs {j : Nat} (d : Nat) (c : Prog isa) : Recs fr lf j c (recordCalls d c skip fr j lf) := recordFrom_recs d j c

theorem inames_framedAs (c : Prog isa) : inames (framedAs fr c) = inames c := by cases fr <;> rfl

theorem recordNone_inames {j : Nat} : ∀ c, inames (recordNone j c) = inames c
  | .block _ => rfl
  | .seq a b | .ite _ a b | .icall _ _ a b => by simp only [recordNone, inames, recordNone_inames a, recordNone_inames b]
  | .loop b _ | .frame _ b _ => recordNone_inames b
  | .call _ b => by simp only [recordNone, inames]; split <;> [rfl; exact recordNone_inames b]

theorem recordWith_inames {f : Nat → Prog isa → Prog isa} (hf : ∀ j c, inames (f j c) = inames c) {j : Nat} :
    ∀ c, inames (recordWith f skip fr lf j c) = inames c
  | .block _ => rfl
  | .seq a b | .ite _ a b => by simp only [recordWith, inames, recordWith_inames hf a, recordWith_inames hf b]
  | .loop b _ | .frame _ b _ => recordWith_inames hf b
  | .call n b => by
    simp only [recordWith, inames]
    split
    · rfl
    split
    · exact (inames_framedAs _).trans (hf _ b)
    · exact recordWith_inames hf b
  | .icall i n b nx => by
    simp only [recordWith, inames, recordWith_inames hf nx]
    split
    · rw [inames_framedAs, hf]
    · rw [recordWith_inames hf b]

theorem recordFrom_inames : ∀ d j c, inames (recordFrom skip fr lf d j c) = inames c
  | 0, 0, _ => rfl
  | 0, _ + 1, c => recordNone_inames c
  | d + 1, _, c => recordWith_inames (recordFrom_inames d) c

theorem recordCalls_inames {j : Nat} (d : Nat) (c : Prog isa) : inames (recordCalls d c skip fr j lf) = inames c :=
  recordFrom_inames d j c

theorem recordNone_depth {j : Nat} : ∀ c, (recordNone j c).aarch64Depth = c.aarch64Depth
  | .block _ => rfl
  | .seq a b | .ite _ a b | .icall _ _ a b => by simp only [recordNone, Code.aarch64Depth, recordNone_depth a, recordNone_depth b]
  | .frame _ b _ => by simp only [recordNone, Code.aarch64Depth, recordNone_depth b]
  | .loop b _ => recordNone_depth b
  | .call _ b => by simp only [recordNone, Code.aarch64Depth]; split <;> [rfl; exact recordNone_depth b]

theorem recordWith_depth {f : Nat → Prog isa → Prog isa} {d : Nat}
    (hf : ∀ j c, (f j c).aarch64Depth ≤ c.aarch64Depth + d * recUnits fr) {j : Nat} :
    ∀ c, (recordWith f skip fr lf j c).aarch64Depth ≤ c.aarch64Depth + (d + 1) * recUnits fr
  | .block _ => Nat.zero_le _
  | .seq a b | .ite _ a b => by
    have h₁ := recordWith_depth hf (j := j) a
    have h₂ := recordWith_depth hf (j := j) b
    simp only [recordWith, Code.aarch64Depth]
    omega_using [h₁, h₂]
  | .loop b _ => recordWith_depth hf b
  | .frame i b _ => by
    have h := recordWith_depth hf (j := j) b
    simp only [recordWith, Code.aarch64Depth]
    omega_using [h]
  | .call n b => by
    simp only [recordWith, Code.aarch64Depth]
    split
    · exact Nat.le_add_right _ _
    split
    · have h := hf (j + 1) b
      rw [depth_framedAs, Nat.add_mul, Nat.one_mul]
      omega_using [h]
    · exact recordWith_depth hf b
  | .icall i n b nx => by
    have h₂ := recordWith_depth hf (j := j) nx
    simp only [recordWith, Code.aarch64Depth]
    split
    · have h := hf (j + 1) b
      rw [depth_framedAs]
      rw [Nat.add_mul, Nat.one_mul] at h₂ ⊢
      omega_using [h, h₂]
    · have h := recordWith_depth hf (j := j) b
      omega_using [h, h₂]

theorem recordFrom_depth : ∀ d j c, (recordFrom skip fr lf d j c).aarch64Depth ≤ c.aarch64Depth + d * recUnits fr
  | 0, 0, _ => Nat.le_add_right _ _
  | 0, _ + 1, c => by rw [recordFrom, recordNone_depth]; exact Nat.le_add_right _ _
  | d + 1, _, c => recordWith_depth (recordFrom_depth d) c

theorem recordCalls_depth {j : Nat} (d : Nat) (c : Prog isa) :
    (recordCalls d c skip fr j lf).aarch64Depth ≤ c.aarch64Depth + d * recUnits fr := recordFrom_depth d j c

theorem recordCalls_depth₁ (d : Nat) (c : Prog isa) : (recordCalls d c skip).aarch64Depth ≤ c.aarch64Depth + d :=
  Nat.le_trans (recordCalls_depth d c) (Nat.le_of_eq (congrArg _ (Nat.mul_one d)))

end

/-! ## Verified functions with `recordCalls` -/

section
variable {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {stack N rb d : Nat} {c : Prog isa} {skip : List String}
  {ts : List (String × List FnTable)}

/-- What `recorded` needs of the code: `W` bytes hold its frames, it saves no
frame record itself and calls indirectly only the functions of the tables `ts`. -/
def recordable (W : Nat) (c : Prog isa) (ts : List (String × List FnTable) := []) : Bool :=
  decide (16 * c.aarch64Depth ≤ W) && recordsOk c && tablesCall c ts

/-- The contracts of the signature `sig` that read the memory only within the function's buffers
hold with other bytes below the stack pointer. -/
def Ghosts (A : Abi isa) (sig : Sig) : Prop :=
  ∀ {pre post wa leak stack N}, EntryLocal A.ptrBits sig pre post leak → stack ≤ N →
    (∃ s, (sig.contract A pre post wa N leak).pre s) →
    GhostOk (sig.contract A pre post wa stack leak) (sig.contract A pre post wa N leak) N

/-- `Recs.scrubbed` for a contract that reads the memory on entry only within
the function's buffers. -/
theorem Recs.recorded {c' : Prog isa} {w : Nat} (hr : c'.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false)
    (hs : ∀ {s s' t}, Exec isa c s t s' → Sim₁ w c c' s t)
    (hG : Ghosts A sig) (hl : LocalContract A sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hN : stack ≤ N) (hd : w ≤ N) (hsat : ∃ s, (K N).pre s) :
    VerifiedScrubbed target c' (K N) rb := by
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat ⊢
  exact Recs.scrubbed hr hs h hd (hG hl hN hsat) fun s₁ s₂ hp => hy s₁ s₂ (contract_pub hp)

theorem tablesCall_pub {c : Prog isa} (h : tablesCall c ts = true) :
    ∀ s₁ s₂, (A.withTables sig ts).pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n :=
  fun _ _ hp n hn => tables_pub_syms hp n (of_decide_eq_true (List.all_eq_true.mp h n hn))

/-- `LocalContract` of a contract that reads the memory on entry, and on return, only within the function's
buffers. -/
theorem _root_.VG.LocalContract.of_bufs {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) pre vs m₁ → Curry.apply (sig.words A.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m₁ m' x → Curry.apply (sig.words A.ptrBits) post vs m₂ m' x)
    (hpostR : PostOut A sig pre post) (hleak : Sig.LeakLocal A.ptrBits sig leak := by trivial) :
    LocalContract A sig fun n => sig.contract A pre post wa n leak :=
  ⟨pre, post, wa, leak, fun _ => rfl,
    ⟨fun vs m m' hlen hb => hpre vs m m' hlen hb.1,
      fun vs m m' m₁ x hlen hb _ _ => hpost vs m m' m₁ x hlen hb.1,
      fun vs m m₁ m₂ x hlen hb hp => hpostR vs m m₁ m₂ x hlen hp hb,
      fun g hg vs m m' hlen hb _ => by subst hg; exact hleak vs m m' hlen hb.1⟩⟩

/-- `recorded` for a function that is passed the tables of functions `ts`. -/
theorem recordedT (hA : RecAbi A) (hl : LocalContract (A.withTables sig ts) sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hc : recordable stack c ts = true) (ht : tablesFit sig.params ts = true) (hsat : ∃ s, (K (stack + 16 * d)).pre s) :
    VerifiedScrubbed target (recordCalls d c skip) (K (stack + 16 * d)) rb := by
  simp only [recordable, Bool.and_eq_true, decide_eq_true_eq] at hc
  have := recordCalls_depth₁ (skip := skip) d c
  exact Recs.recorded ((recordCalls_recs (fr := .rust) d c).fpSafe h.fpSafe.sets)
    (fun e => (Exec.recs e (recordCalls_recs (skip := skip) d c) (fpIdle_of h.fpSafe.sets hc.1.2)).same.ret)
    (fun hl hN hs => hA.ghostOkT hl hN ht hs) hl h (tablesCall_pub hc.2) (Nat.le_add_right _ _) (by omega_using [this, hc]) hsat

/-- The function whose code is `c` is verified with a frame record in the
functions it calls that call others (`recordCalls`), with 16 bytes of stack
more for each of the `d` records. -/
theorem recorded (hA : RecAbi A) (hl : LocalContract A sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hc : recordable stack c = true) (hsat : ∃ s, (K (stack + 16 * d)).pre s) :
    VerifiedScrubbed target (recordCalls d c skip) (K (stack + 16 * d)) rb :=
  recordedT (ts := []) hA hl h hc rfl hsat

/-- `recorded` for a function that calls others by addresses that are public. -/
theorem recordedF (hA : RecAbi A) (hl : LocalContract A sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hd : 16 * c.aarch64Depth ≤ stack) (hn : recordsOk c = true)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n) (hsat : ∃ s, (K (stack + 16 * d)).pre s) :
    VerifiedScrubbed target (recordCalls d c skip) (K (stack + 16 * d)) rb := by
  have := recordCalls_depth₁ (skip := skip) d c
  exact Recs.recorded ((recordCalls_recs (fr := .rust) d c).fpSafe h.fpSafe.sets)
    (fun e => (Exec.recs e (recordCalls_recs (skip := skip) d c) (fpIdle_of h.fpSafe.sets hn)).same.ret)
    hA.ghostOk hl h hy (Nat.le_add_right _ _) (by omega_using [this, hd]) hsat

/-- `recorded` in frames of any other function's, for a function that is passed the tables of functions `ts`:
its arguments may be on the stack. -/
theorem ownRecordedT (hA : RecAbi A) (hl : LocalContract (A.withTables sig ts) sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hc : recordable stack c ts = true) (hp : plain c = true) (ht : tablesFit sig.params ts = true)
    (hsat : ∃ s, (K (stack + 16 * d + 16)).pre s) :
    VerifiedScrubbed target (framed (recordCalls d c skip .rust 1)) (K (stack + 16 * d + 16)) rb := by
  simp only [recordable, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hr := recordCalls_recs (j := 1) (skip := skip) (fr := .rust) (lf := false) d c
  have hd := recordCalls_depth (j := 1) (skip := skip) (fr := .rust) (lf := false) d c
  refine Recs.recorded (framedAs_fpSafe .rust (hr.fpSafe h.fpSafe.sets))
    (fun e => (Exec.recs e hr (fpIdle_of h.fpSafe.sets hc.1.2)).own (fr := .rust) hp fun h => nomatch h)
    (fun hl hN hs => hA.ghostOkT hl hN ht hs) hl h (tablesCall_pub hc.2) (by omega_using []) ?_ hsat
  have : recUnits .rust = 1 := rfl
  rw [this] at hd
  rw [depth_framedAs, this]
  omega_using [hd, hc]

/-- `ownRecordedT` for a function that is passed no tables of functions. -/
theorem ownRecorded (hA : RecAbi A) (hl : LocalContract A sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hc : recordable stack c = true) (hp : plain c = true) (hsat : ∃ s, (K (stack + 16 * d + 16)).pre s) :
    VerifiedScrubbed target (framed (recordCalls d c skip .rust 1)) (K (stack + 16 * d + 16)) rb :=
  ownRecordedT (ts := []) hA hl h hc hp rfl hsat


theorem arrays_mem : ∀ {ps : List (String × Param)} {vs : List (BitVec 64)}, ∀ b ∈ Sig.arrays ps vs,
    ∃ w, (b.2, w) ∈ Sig.bufs ps vs
  | [], _, _, h => by simp only [Sig.arrays] at h; cases h
  | (_, .int ..) :: ps, _ :: vs, b, h | (_, .slices ..) :: ps, _ :: _ :: vs, b, h | (_, .table ..) :: ps, _ :: vs, b, h => by
    simp only [Sig.arrays, Sig.bufs] at h ⊢; exact arrays_mem b h
  | (_, .array ..) :: ps, _ :: vs, b, h => by
    simp only [Sig.arrays, Sig.bufs] at h ⊢
    cases h with
    | head => exact ⟨_, .head _⟩
    | tail _ h => exact (arrays_mem b h).imp fun _ h => .tail _ h
  | (_, .slice ..) :: ps, _ :: _ :: vs, b, h => by
    simp only [Sig.arrays, Sig.bufs] at h ⊢; exact (arrays_mem b h).imp fun _ h => .tail _ h
  | (_, .inOutSlice ..) :: ps, _ :: _ :: _ :: vs, b, h => by
    simp only [Sig.arrays, Sig.bufs] at h ⊢
    split
    · exact (arrays_mem b h).imp fun _ h => .tail _ h
    · exact (arrays_mem b h).imp fun _ h => .tail _ (.tail _ h)
  | (_, .int ..) :: _, [], _, h | (_, .array ..) :: _, [], _, h | (_, .slice ..) :: _, [], _, h
  | (_, .inOutSlice ..) :: _, [], _, h | (_, .table ..) :: _, [], _, h | (_, .slices ..) :: _, [], _, h
  | (_, .slices ..) :: _, [_], _, h | (_, .slice ..) :: _, [_], _, h | (_, .inOutSlice ..) :: _, [_], _, h
  | (_, .inOutSlice ..) :: _, [_, _], _, h => by cases h

/-- With the records, a function writes as much of its arrays as without them
(`Registration.writtenOk`). -/
theorem recorded_written (hA : RecAbi A) (hl : LocalContract A sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hc : recordable stack c = true) {w : List (String × Nat)}
    (hw : ∀ s t s', (K stack).pre s → Exec isa c s t s' → Sig.writtenWithin A sig w s s') :
    ∀ s t s', (K (stack + 16 * d)).pre s → Exec isa (recordCalls d c skip) s t s' → Sig.writtenWithin A sig w s s' := by
  intro s t s' hs e
  simp only [recordable, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hd := recordCalls_depth₁ (skip := skip) d c
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  have hN := Nat.le_add_right stack (16 * d)
  rw [hK] at h hs hw
  have g := hA.ghostOk hl hN ⟨s, hs⟩
  obtain ⟨t', hr⟩ := Recs.run (c' := recordCalls d c skip)
    (fun e => (Exec.recs e (recordCalls_recs (skip := skip) d c) (fpIdle_of h.fpSafe.sets hc.1.2)).same.ret) h.verified h.fpSafe
    (by omega_using [hd, hc]) g (fun s₁ s₂ _ n hn => by
      have := List.all_eq_true.mp hc.2 n hn; simp only [tableFns, List.flatMap_nil, List.not_mem_nil, decide_false] at this; cases this) s hs
  obtain ⟨U, α, V, hα, hr⟩ := hr _ _ s.mem _
  obtain ⟨_, _, u, x, -, -, y, rfl, -⟩ := hr s hs (g.refl s hs) rfl rfl (fun _ _ => rfl) rfl
  obtain rfl := (Exec.det e y).2
  have hw := hw _ _ _ (g.pre s α U hs hα) x
  obtain ⟨f, he, -, -, -, -, ha, -, hf⟩ := hA.entry hl hN hs
  cases w with
  | nil => trivial
  | cons w ws =>
    simp only [Sig.writtenWithin, he, hA.mem, (hf α U hα).1] at hw ⊢
    intro w hm b hb hn i h₁ h₂
    refine (hw w hm b hb hn i h₁ h₂).trans ?_
    obtain ⟨z, hz⟩ := arrays_mem b hb
    refine ((ha α hα).1 _ hz _ ?_).symm
    simp only [Region.Contains]
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h₂

/-- A function writes as much of its arrays in a frame that holds its frame record as without it
(`Registration.writtenOk`). -/
theorem framed_written (hA : FrameAbi A) (hl : LocalContract A sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hk : (sig.words A.ptrBits).length ≤ 8) {w : List (String × Nat)}
    (hw : ∀ s t s', (K stack).pre s → Exec isa c s t s' → Sig.writtenWithin A sig w s s') :
    ∀ s t s', (K (stack + 16)).pre s → Exec isa (framed c) s t s' → Sig.writtenWithin A sig w s s' := by
  intro s t s' hs e
  obtain ⟨pre, post, wa, leak, hK, -⟩ := hl
  rw [hK] at h hs hw
  obtain ⟨h₁, h₂, h₃⟩ := hA.contractPre hk hs
  obtain ⟨t', u, he, -, -⟩ := h.verified.1 _ h₃
  obtain ⟨m, x, hm⟩ := framed_run h₁ h₂ he
  rw [(Exec.det e x).2]
  have hw := hw _ _ _ h₃ he
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  cases w with
  | nil => trivial
  | cons w ws =>
    simp only [Sig.contract] at hs
    cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
    | none => rw [e] at hs; exact hs.elim
    | some f =>
      simp only [Sig.writtenWithin, e, hA.args _ f hk' e, hA.mem, inner_mem] at hs hw ⊢
      obtain ⟨hwf, -, -, -, hres, -, -⟩ := hs
      rw [hA.reserved] at hres
      have hroom : stack + 16 ≤ s.sp.toNat := by
        rcases hA.room _ _ _ hk' hwf with h | h
        · exact absurd h (Nat.succ_ne_zero _)
        · exact h
      intro w hm' b hb hn i h₁ h₂
      obtain ⟨z, hz⟩ := arrays_mem b hb
      refine Eq.trans ?_ (hw w hm' b hb hn i h₁ h₂)
      refine (hm _).trans (ite_eq_right fun hc => ?_)
      refine hres _ (by rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _) (b.2, z)
        (List.mem_append_left _ (List.mem_append_left _ hz)) _
        (below_sub (by omega_using []) (Nat.lt_of_le_of_lt hroom s.sp.isLt) _ hc) ?_
      simp only [Region.Contains]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h₂

/-- `Verified.framed`, for a contract that is `EntryLocal`: of code that is not
a function as emitted, such as an internal function with data on the stack. -/
theorem _root_.VG.Verified.framedL (hA : FrameAbi A) (hl : LocalContract A sig K) (h : Verified target c (K stack))
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (K (stack + 16)).pre s) :
    Verified target (framed c) (K (stack + 16)) := by
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat ⊢
  exact VG.AArch64.Verified.framed hA h hk
    (hA.kept_of_out hk fun vs m m₁ m₂ r hv hp ha hq => hl.onExit vs m m₁ m₂ r hv ha hp hq) hsat

theorem framed_recs (hB : FrameAbi A) (hG : Ghosts A sig) (hl : LocalContract A sig K)
    (h : VerifiedScrubbed target c (K stack) rb) (hd : 16 * c.aarch64Depth ≤ stack) (hn : recordsOk c = true)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (K (stack + 16 * d + 16)).pre s) :
    VerifiedScrubbed target (framed (recordCalls d c skip)) (K (stack + 16 * d + 16)) rb := by
  have h : VerifiedScrubbed target (framed c) (K (stack + 16)) rb := by
    obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
    rw [hK] at h hsat ⊢
    exact framed_keptS hB h hy hk
      (hB.kept_of_out hk fun vs m m₁ m₂ r hv hp ha hq => hl.onExit vs m m₁ m₂ r hv ha hp hq)
      (hsat.imp fun s hs => hB.preMono hk (by omega_using []) hs)
  have := recordCalls_depth₁ (skip := skip) d c
  have hr : Recs .rust false 0 (framed c) (framed (recordCalls d c skip)) := .frame (.seq (.block _) (recordCalls_recs (skip := skip) d c))
  refine Recs.recorded (hr.fpSafe h.fpSafe.sets)
    (fun e => (Sim₀.framed (fun e => Exec.recs e (recordCalls_recs (skip := skip) d c) (fpIdle_of h.fpSafe.sets.2.2.2.2 hn)) e).ret)
    hG hl h hy (by omega_using []) ?_ hsat
  rw [depth_framed]
  omega_using [this, hd]

/-- `framed_recorded` for a function that calls functions through pointers which are
addresses of functions the contract gives (`Abi.withFns`). -/
theorem framed_recordedF (hB : FrameAbi A) (hA : RecAbi A) (hl : LocalContract A sig K)
    (h : VerifiedScrubbed target c (K stack) rb) (hd : 16 * c.aarch64Depth ≤ stack) (hn : recordsOk c = true)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (K (stack + 16 * d + 16)).pre s) :
    VerifiedScrubbed target (framed (recordCalls d c skip)) (K (stack + 16 * d + 16)) rb :=
  framed_recs hB hA.ghostOk hl h hd hn hy hk hsat

/-- `framed_recorded` for a function that is passed the tables of functions `ts`. -/
theorem framed_recordedT (hB : FrameAbi (A.withTables sig ts)) (hA : RecAbi A) (hl : LocalContract (A.withTables sig ts) sig K)
    (h : VerifiedScrubbed target c (K stack) rb) (hc : recordable stack c ts = true)
    (ht : tablesFit sig.params ts = true) (hk : (sig.words (A.withTables sig ts).ptrBits).length ≤ 8)
    (hsat : ∃ s, (K (stack + 16 * d + 16)).pre s) :
    VerifiedScrubbed target (framed (recordCalls d c skip)) (K (stack + 16 * d + 16)) rb := by
  simp only [recordable, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact framed_recs hB (fun hl hN hs => hA.ghostOkT hl hN ht hs) hl h hc.1.1 hc.1.2 (tablesCall_pub hc.2) hk hsat

/-- `recorded`, and the function itself in a frame that holds its frame record. -/
theorem framed_recorded (hB : FrameAbi A) (hA : RecAbi A) (hl : LocalContract A sig K)
    (h : VerifiedScrubbed target c (K stack) rb) (hc : recordable stack c = true)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (K (stack + 16 * d + 16)).pre s) :
    VerifiedScrubbed target (framed (recordCalls d c skip)) (K (stack + 16 * d + 16)) rb :=
  framed_recordedT (ts := []) hB hA hl h hc rfl hk hsat

/-- With the records, a function writes as much of its arrays as without them
(`Registration.writtenOk`). -/
theorem framed_recorded_written (hB : FrameAbi A) (hA : RecAbi A) (hl : LocalContract A sig K)
    (h : VerifiedScrubbed target c (K stack) rb) (hc : recordable stack c = true)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (K (stack + 16 * d + 16)).pre s) {w : List (String × Nat)}
    (hw : ∀ s t s', (K stack).pre s → Exec isa c s t s' → Sig.writtenWithin A sig w s s') :
    ∀ s t s', (K (stack + 16 * d + 16)).pre s → Exec isa (framed (recordCalls d c skip)) s t s' →
      Sig.writtenWithin A sig w s s' := by
  refine framed_written hB hl (recorded hA hl h hc ?_) hk (recorded_written hA hl h hc hw)
  obtain ⟨pre, post, wa, leak, hK, -⟩ := hl
  rw [hK] at hsat ⊢
  exact hsat.imp fun s hs => hB.preMono hk (Nat.le_add_right _ _) hs

end

/-! ## Code whose functions called may keep data in frames of their own

A block with data in a frame of its own leaves it below the stack pointer, further down with
records above it: so the bytes there differ after the two codes' runs, and this is about code
without its cleanup, which is around that with the records. -/

theorem regI_fp {i : Instr} (h : regI i = true) : i.usesFp = false := plain_fp (regI_plain h)

theorem leafBlock_fp {n : Nat} : ∀ {is : List Instr} {S : List Nat}, leafBlock n S is = true → ∀ i ∈ is, i.usesFp = false
  | [], _, _ => fun _ h => by cases h
  | i :: is, S, h => fun k hk => by
    rcases leafBlock_cons h with ⟨r, off, rfl, hf, -, h⟩ | ⟨r, off, rfl, hf, -, h⟩ | ⟨hi, h⟩ <;>
      (rcases List.mem_cons.mp hk with rfl | hk <;> [skip; exact leafBlock_fp h k hk])
    · rfl
    · simp only [Instr.usesFp, dstOf, hf]
    · exact regI_fp hi

/-- `plain` code keeps the frame pointer. -/
theorem fpIdle_of_plain {fr : Frames} {lf : Bool} (c : Prog isa) (h : plain c fr lf = true) : FpIdle (Recorded fr lf) c := by
  fun_induction plain c fr lf with
  | case1 is => exact fun i hi => keepsFp (by
      have := arg_fp (List.all_eq_true.mp h i hi) 0
      cases i <;> exact this)
  | case2 _ _ _ _ iha ihb => rw [Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | case3 _ _ _ _ _ iha ihb => rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact ⟨iha h.1.2, ihb h.2⟩
  | case4 _ _ _ _ ih => rw [Bool.and_eq_true] at h; exact ih h.2
  | case5 _ _ _ _ ih =>
    rw [Bool.and_eq_true] at h
    exact .inr ⟨_, rfl, rfl, rfl, fun e r => Exec.recs e r (ih h.2)⟩
  | case6 _ n is m _ _ =>
    rw [Bool.and_eq_true] at h
    obtain ⟨_, _, e, hl⟩ := leafOk_eq h.2
    cases e
    exact .inl ⟨rfl, keepsFp rfl, keepsFp rfl, fun i hi => keepsFp (leafBlock_fp hl i hi), rfl⟩
  | case7 _ _ _ _ _ _ ih => exact ih h
  | case8 _ _ _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨.inr ⟨_, rfl, rfl, rfl, fun e r => Exec.recs e r (ih₁ h.1.2.2)⟩, ih₂ h.2⟩
  | case9 _ _ _ _ _ _ _ ih₁ ih₂ => rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact ⟨ih₁ h.1.2, ih₂ h.2⟩
  | case10 => cases h

/-- Verified code whose functions called may be blocks with data in frames of their own is
verified with frame records in those it calls. -/
theorem Recs.verified {c c' : Prog isa} {k k' : Contract isa} {D : Nat} (hr : Recs .rust true 0 c c')
    (hp : plain c .rust true = true) (h : Verified target c k) (hd : 16 * c'.aarch64Depth ≤ D) (hk : GhostOk k k' D)
    (hpost : ∀ s u α β U V, k'.pre s → Stk D s α → Stk D s β → k.post (s.gh α U) (u.gh β V) → k'.post s u)
    (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n) : Verified target c' k' := by
  obtain ⟨hcor, hct, -⟩ := h
  have hno : ∀ s, Stk D s fun _ => none := fun s x hx => absurd rfl hx
  have hrun : ∀ s₀, k'.pre s₀ → ∃ t', ∀ s, k'.pre s → k'.pub s₀ s → ∃ u, Exec isa c' s t' u ∧ abiPreserved s u ∧ k'.post s u := by
    intro s₀ h₀
    obtain ⟨t, σ₀', e₀, -, -⟩ := hcor _ (hk.pre s₀ _ s₀.unknowns h₀ (hno s₀))
    have hroom := hk.room s₀ h₀
    obtain ⟨t', n, h⟩ := Exec.recs e₀ hr (fpIdle_of_plain c hp) (s₀.sp.toNat - D) s₀.sp (by omega_using [hroom, hd]) rfl (by decide) fun _ => hp
    refine ⟨t', fun s hs hq => ?_⟩
    obtain ⟨U, α, hα, -, h⟩ := h (s.gpr .x29) (s.gpr .x29) s.unknowns s.unknowns
      (fun x => if s₀.sp.toNat - D ≤ x.toNat ∧ x.toNat < s₀.sp.toNat then some 0 else none) (fun _ => rfl)
      (fun x hx => Classical.byContradiction fun h => hx (ite_eq_right h)) (fun _ x h₁ h₂ => by
        intro h; exact Option.some_ne_none _ ((ite_eq_left ⟨h₁, h₂⟩).symm.trans h))
    have hsp := hk.sp _ _ hq
    have hα' : Stk D s α := by unfold Stk; rw [← hsp]; exact hα
    have hs' := hk.pre s α U hs hα'
    obtain ⟨t₂, σ', e, ha, hq'⟩ := hcor _ hs'
    obtain rfl := hct _ _ _ _ _ _ (hk.pre s₀ _ s₀.unknowns h₀ (hno s₀)) hs' (hk.pub _ _ _ _ _ _ h₀ hs hq (hno s₀) hα') e₀ e
    rw [← src_self, ← hsp] at e
    obtain ⟨u, e', hσ, -, h29⟩ := h s σ' hsp.symm rfl rfl (by have := hk.clr s hs; rw [← hsp] at this; exact this) (hf _ _ hq) e
    have hsp' : u.sp = s.sp := (Exec.rdwr e').2.2
    have hsrc : u.src s₀.sp (s.gpr .x29) = u.gh := by
      funext β V
      show u.src s₀.sp (s.gpr .x29) β V = _
      rw [hsp, ← hsp', ← h29]; exact src_self u β V
    obtain rfl := hσ.trans (congrFun (congrFun hsrc _) _)
    refine ⟨u, e', ha, hpost s u α _ U _ hs hα' ?_ hq'⟩
    unfold Stk; rw [← hsp]
    exact fun x hx => Classical.byContradiction fun h => hx (ite_eq_right h)
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hq e₁ e₂ => ?_, hk.sat⟩
  · obtain ⟨t', h⟩ := hrun s hs
    obtain ⟨u, h⟩ := h s hs (hk.refl s hs)
    exact ⟨t', u, h⟩
  · obtain ⟨t', h⟩ := hrun s₁ h₁
    obtain ⟨_, x₁, -⟩ := h s₁ h₁ (hk.refl s₁ h₁)
    obtain ⟨_, x₂, -⟩ := h s₂ h₂ hq
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]

/-- `RecAbi.ghostOk`'s `post`, with other bytes below the stack pointer on return too. -/
theorem RecAbi.ghostPost {A : Abi isa} (hA : RecAbi A) {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack N : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hloc : EntryLocal A.ptrBits sig pre post leak) (hN : stack ≤ N) {s u : State} {α β : Ghost} {U V : Nat → BitVec 64}
    (hs : (sig.contract A pre post wa N leak).pre s) (hα : Stk N s α) (hβ : Stk N s β)
    (hq : (sig.contract A pre post wa stack leak).post (s.gh α U) (u.gh β V)) : (sig.contract A pre post wa N leak).post s u := by
  obtain ⟨f, e, hroom, _, hl₁, hp₁, ha₁, -, hf₁⟩ := hA.entry hloc hN hs
  simp only [Sig.contract, e] at hq ⊢
  rw [(hf₁ α U hα).1, hA.mem, hA.mem, hA.ret] at hq
  rw [hA.mem, hA.mem, hA.ret]
  have ha := ha₁ α hα
  have hq := hloc.onPost _ _ _ _ _ hl₁ ⟨fun b hb a h => (ha.1 b hb a h).symm, fun r hr a h => by
    rw [lists_congr ha.2] at hr; exact (ha.2 r hr a h).symm⟩
    (hloc.onPre _ _ _ hl₁ ha hp₁) hp₁ hq
  refine hloc.onExit _ _ _ _ _ hl₁ (fun b hb a h => ?_) hp₁ hq
  -- The bytes `β` says are in no buffer.
  have hT : Stk N s fun x => (β x).map fun _ => s.mem x + 1 := fun x hx => hβ x fun h => hx (congrArg (Option.map _) h)
  have := (ha₁ _ hT).1 b hb a h
  refine ov_eq (Classical.byContradiction fun hn => ?_)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hn
  simp only [ov, hv, Option.map_some, Option.getD_some] at this
  exact absurd this (by generalize s.mem a = y; revert y; decide)

/-- Code verified for a contract that reads the memory only within the function's buffers is
verified with a frame record in the functions it calls that call others. -/
theorem _root_.VG.Verified.recordCalls {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {stack d : Nat} {c : Prog isa}
    {skip : List String} (hA : RecAbi A) (hl : LocalContract A sig K) (h : Verified target c (K stack))
    (hp : plain c .rust true = true) (hd : 16 * c.aarch64Depth ≤ stack)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, (K (stack + 16 * d)).pre s) :
    Verified target (VG.Impl.Frame.AArch64.recordCalls d c skip (lf := true)) (K (stack + 16 * d)) := by
  have hd' := recordCalls_depth (j := 0) (skip := skip) (fr := .rust) (lf := true) d c
  rw [show recUnits .rust = 1 from rfl] at hd'
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat ⊢
  have hN := Nat.le_add_right stack (16 * d)
  exact Recs.verified (recordCalls_recs d c) hp h (by omega_using [hd', hd]) (hA.ghostOk hl hN hsat)
    (fun _ _ _ _ _ _ hs hα hβ hq => hA.ghostPost hl hN hs hα hβ hq) fun s₁ s₂ hp => hy s₁ s₂ (contract_pub hp)

/-- `Verified.recordCalls` of code that may keep data in frames of its own, but calls no function that
does. -/
theorem _root_.VG.Verified.recordCallsIn {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {stack d : Nat} {c : Prog isa}
    {skip : List String} (hA : RecAbi A) (hl : LocalContract A sig K) (h : Verified target c (K stack))
    (hn : recordsOk c = true) (hfp : FpSafe isa c (K stack)) (hd : 16 * c.aarch64Depth ≤ stack)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, (K (stack + 16 * d)).pre s) :
    Verified target (VG.Impl.Frame.AArch64.recordCalls d c skip) (K (stack + 16 * d)) := by
  have hd' := recordCalls_depth₁ (skip := skip) d c
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat hfp ⊢
  exact Recs.verifiedOf (fun e => (Exec.recs e (recordCalls_recs (skip := skip) d c) (fpIdle_of hfp.sets hn)).same.ret) h hfp
    (by omega_using [hd', hd]) (hA.ghostOk hl (Nat.le_add_right _ _) hsat) fun s₁ s₂ hp => hy s₁ s₂ (contract_pub hp)

/-! ## Code with its cleanup

What `recorded` needs of a function generic over the implementations of those it calls, from what
its cleanup's proof already evaluates of the code (`scrubSide`, `sideAll`). -/

section
open VG.Impl.Scrub.AArch64
variable {W rb : Nat} {cl : Clear} {ts : List (String × List FnTable)}

theorem savesFp_uses {i : Instr} (h : isa.savesFp i = true) : i.usesFp = true := by
  cases i with
  | pushPair a b n | popPair a b n => cases a <;> first | rfl | (cases h; done)
  | sturFp | ldurFp => rfl
  | _ => cases h

theorem goPush_uses {i : Instr} (h : goPush i = true) : i.usesFp = true := by
  cases i <;> first | rfl | (cases h; done)

/-- Code that uses the frame pointer only in frame records. -/
theorem recordsOk_of_recAll {c : Prog isa} (h : recAll (fun i => !i.writesDit) c = true) : recordsOk c = true := by
  fun_induction recAll (fun i => !i.writesDit) c with
  | case1 => rfl
  | case2 _ _ iha ihb | case3 _ _ _ iha ihb =>
    rw [Bool.and_eq_true] at h; simp only [recordsOk, iha h.1, ihb h.2, Bool.and_self]
  | case4 _ _ ih | case5 _ _ ih | case6 _ ih => exact ih h
  | case7 i _ _ _ ih =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    refine recordsOk_frame ?_ (ih h.1.2)
    cases e : isa.savesFp i || goPush i with
    | false => rfl
    | true =>
      have := Instr.usesFp_of_writesDit (i := i) (by simpa using h.1.1)
      rw [(Bool.or_eq_true_iff.mp e).elim savesFp_uses goPush_uses] at this; cases this
  | case8 _ _ _ _ iha ihb =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h; simp only [recordsOk, iha h.1.2, ihb h.2, Bool.and_self]

theorem recordable_of {c : Prog isa} (hd : 16 * c.aarch64Depth ≤ W) (hn : recAll (fun i => !i.writesDit) c = true)
    (ht : tablesCall c ts = true) : recordable W c ts = true := by
  simp only [recordable, decide_eq_true hd, recordsOk_of_recAll hn, ht, Bool.and_self]

theorem tablesCall_of_noIcall {c : Prog isa} (h : noIcall c = true) : tablesCall c ts = true := by
  rw [tablesCall, inames_of_noIcall h]; rfl

theorem recordable_scrubAll {c : Prog isa} (h : scrubSide c W rb cl ts = true)
    (ht : W = 0 → tablesCall c ts = true := by exact fun h => absurd h (by decide)) :
    recordable W (scrubAll W rb cl c) ts = true := by
  obtain ⟨hwf, -, hn, -⟩ := keeps_of_side h
  have h : 16 * c.aarch64Depth ≤ W ∧ tablesCall c ts = true := by
    simp only [scrubSide, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩ := h
    split at h
    · next h0 => rw [beq_iff_eq.mp h]; exact ⟨Nat.zero_le _, ht h0⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.2, h.2⟩
  exact recordable_of (depth_scrubAll h.1) (recAll_scrubAll hwf hn) (tablesCall_scrubAll h.2)

/-- `recordable_scrubAll`, the registers cleared by a call. -/
theorem recordable_scrubAllC {c : Prog isa} (h : scrubSide c W rb cl ts = true)
    (ht : W = 0 → tablesCall c ts = true := by exact fun h => absurd h (by decide)) :
    recordable W (scrubAllC W rb cl c) ts = true := by
  obtain ⟨-, -, hn, -⟩ := keeps_of_side h
  have h : 16 * c.aarch64Depth ≤ W ∧ tablesCall c ts = true := by
    simp only [scrubSide, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩ := h
    split at h
    · next h0 => rw [beq_iff_eq.mp h]; exact ⟨Nat.zero_le _, ht h0⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.2, h.2⟩
  exact recordable_of (depth_scrubAllC h.1) (recAll_scrubAllC hn) (tablesCall_scrubAllC h.2)

theorem recordable_scrubOf {c : Prog isa} (hd : 16 * c.aarch64Depth ≤ W) (hs : sideAll (fun i => !i.writesDit) c = true) :
    recordable W (scrubAll W rb (Clear.of c) c) = true :=
  recordable_of (depth_scrubAll hd) (recAll_scrubAll (Clear.of_wf _) (recAll_of_sideAll hs))
    (tablesCall_scrubAll (tablesCall_of_noIcall (noIcall_of_sideAll hs)))

theorem recordable_scrubOfC {c : Prog isa} (hd : 16 * c.aarch64Depth ≤ W) (hs : sideAll (fun i => !i.writesDit) c = true) :
    recordable W (scrubAllC W rb cl c) = true :=
  recordable_of (depth_scrubAllC hd) (recAll_scrubAllC (recAll_of_sideAll hs))
    (tablesCall_scrubAllC (tablesCall_of_noIcall (noIcall_of_sideAll hs)))

/-- Code with its cleanup, the registers cleared by a call, uses its stack pointer as the code does,
when it has no stack to clear. -/
theorem plain_scrubOfC {fr : Frames} {c : Prog isa} (hp : plain c fr = true)
    (hr : (retFix rb).all (fun i => plainI i || argI i) = true := by decide) : plain (scrubAllC 0 rb cl c) fr = true := by
  have hh : ∀ his : List VReg, (clearHis his).all (fun i => plainI i || argI i) = true := fun his =>
    List.all_eq_true.mpr fun i hi => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hi; rfl
  have hc : plain (clearsCall cl.his) fr = true := by
    unfold clearsCall
    split
    · clear hp; cases fr <;> decide +kernel
    · show (true && (plain clearRegs fr && (true && (clearHis cl.his).all _))) = true
      rw [hh]; clear hp hh; cases fr <;> decide +kernel
  show ((plain c fr && plain (clearsCall cl.his) fr) && (retFix rb).all _) = true
  rw [hp, hc, hr]; rfl

/-- `recordable_scrubOfC` for `4080 < W < 8176` bytes of stack. -/
theorem recordable_scrubOfLC {c : Prog isa} (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0) (hd : 16 * c.aarch64Depth ≤ W)
    (hs : sideAll (fun i => !i.writesDit) c = true) : recordable W (scrubAllLC W rb cl c) = true :=
  recordable_of (depth_scrubAllLC hW hd) (recAll_scrubAllLC hW.1 (recAll_of_sideAll hs))
    (tablesCall_of_noIcall (noIcall_scrubAllLC (noIcall_of_sideAll hs)))

/-- `recordable_scrubOf` for code that calls through the tables `ts`. -/
theorem recordable_scrubOfT {c : Prog isa} (hd : 16 * c.aarch64Depth ≤ W) (hn : recAll (fun i => !i.writesDit) c = true)
    (ht : tablesCall c ts = true) : recordable W (scrubAll W rb (Clear.of c) c) ts = true :=
  recordable_of (depth_scrubAll hd) (recAll_scrubAll (Clear.of_wf _) hn) (tablesCall_scrubAll ht)

/-- `recordable_scrubOfT`, the registers cleared by a call. -/
theorem recordable_scrubOfTC {c : Prog isa} (hd : 16 * c.aarch64Depth ≤ W) (hn : recAll (fun i => !i.writesDit) c = true)
    (ht : tablesCall c ts = true) : recordable W (scrubAllC W rb cl c) ts = true :=
  recordable_of (depth_scrubAllC hd) (recAll_scrubAllC hn) (tablesCall_scrubAllC ht)

/-- `framedAll`, with a frame record too in the functions it calls that call others. -/
theorem recordedAll {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {c : Prog isa} {d : Nat} {skip : List String} {cl : Clear}
    (hB : FrameAbi A) (hA : RecAbi A) (hl : LocalContract A sig K) (hv : Verified target c (K W))
    (hok : Scrub.ScrubAllOk (K W) W rb) (hs : scrubSide c W rb cl [] = true) (hsat : ∃ s, (K (W + 16 * d + 16)).pre s)
    (hW : 0 < W := by decide) (hk : (sig.words A.ptrBits).length ≤ 8 := by decide) :
    VerifiedScrubbed target (framed (recordCalls d (scrubAll W rb cl c) skip)) (K (W + 16 * d + 16)) rb := by
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  have hs' := hs
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs'
  have hn := noIcall_of_scrubSide hs (Nat.pos_iff_ne_zero.mp hW)
  exact framed_recorded hB hA hl ⟨Verified.scrubAllOfV hv hok hs,
      noResidue_scrubAll hwf hkp hv ⟨hW, hs'.1.1.1.1.1.1.1, hs'.1.1.1.1.1.1.2⟩ hok.room hs'.1.1.1.1.1.2 hdit
        (fun _ _ _ n h => by rw [inames_of_noIcall hn] at h; cases h) hrb,
      (fun ty _ h => by cases ty <;> cases h), fpSafe_scrubAll hwf hdit hok.room hs'.1.1.1.1.1.2⟩
    (recordable_scrubAll hs (fun h => absurd h (Nat.pos_iff_ne_zero.mp hW))) hk hsat

/-- `verifiedScrubbedOfC` of a function in its frame, with a frame record too in the functions
it calls that call others. -/
theorem recordedOfC {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {c : Prog isa} {d : Nat} {skip : List String} (hB : FrameAbi A) (hA : RecAbi A)
    (hl : LocalContract A sig K) (hv : Verified target c (K W)) (hok : Scrub.ScrubAllOk (K W) W rb)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : 16 * c.aarch64Depth ≤ W)
    (hs : sideAll (fun i => !i.writesDit) c = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (K (W + 16 * d + 16)).pre s) :
    VerifiedScrubbed target (framed (recordCalls d (scrubAllC W rb (Clear.of c) c) skip)) (K (W + 16 * d + 16)) rb :=
  framed_recorded hB hA hl (verifiedScrubbedOfC hv hok hW hd hs hrb) (recordable_scrubOfC hd hs) hk hsat

end

end VG.AArch64
