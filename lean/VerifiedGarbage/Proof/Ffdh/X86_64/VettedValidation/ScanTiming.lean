module

import VerifiedGarbage.Proof.Ffdh.VettedTableFacts
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.Scan
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Impl.Ffdh.X86_64.VettedValidation
meta import VerifiedGarbage.Impl.RsaPkcs1Sig.X86_64.Encode
public import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.State

/-! ### `Ffdh.X86_64.VettedValidation.RecordTiming`, which only this module used -/

section

/-! Each record's trace uses only public widths, pointers, and the fixed comparison loop. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation
open VG.Impl.Ffdh.VettedGroups

/-- Agreement on registers whose values one description of both states fixes. -/
private theorem agree {P : State → Prop} {rs : List Reg} (value : Reg → BitVec 64)
    (h : ∀ s, P s → ∀ r ∈ rs, s.gpr r = value r) (s t : State) (hp : P s ∧ P t) :
    taint.Agree (Taint.ofRegs rs) s t :=
  Taint.agree_ofRegs fun r hr => (h s hp.1 r hr).trans (h t hp.2 r hr).symm

theorem record_ct {base src ptr : Addr} {k : Nat} {dom : List Byte} (g : Group) :
    RelCT isa (fun s t =>
      (Context base src k dom s ∧ s.gpr .rsi = ptr ∧ RecordAt ptr g s) ∧
      (Context base src k dom t ∧ t.gpr .rsi = ptr ∧ RecordAt ptr g t))
      record (fun _ _ => True) := by
  let P := fun s : State => Context base src k dom s ∧ s.gpr .rsi = ptr ∧ RecordAt ptr g s
  let H := fun s : State => P s ∧ s.zf = some (decide (g.len = k))
  let A := fun s : State => Context base src k dom s ∧
    s.gpr .rsi = ptr + BitVec.ofNat 64 8 ∧
    s.gpr .rcx = BitVec.ofNat 64 dom.length
  have headerCT : RelCT isa (fun s t => P s ∧ P t) (.block header) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs [.r9, .rsi]) _ (by taint_decide)
    refine agree (fun r => if r = .r9 then base else ptr) fun s h r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.1.baseReg
    · exact h.2.1
  have headerWP (s : State) (h : P s) : WP isa (.block header) s H := by
    refine WP.mono (header_ok h.1 h.2.1 h.2.2) ?_
    rintro t ⟨zero, _, cursor, mem, rest⟩
    exact ⟨⟨h.1.after mem rest, cursor, h.2.2.after mem rest⟩, zero⟩
  have argsCT : RelCT isa (fun s t => P s ∧ P t) (.block compareArgs) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs [.r9]) _ (by taint_decide)
    refine agree (fun _ => base) fun s h r hr => ?_
    obtain rfl := List.mem_singleton.mp hr
    exact h.1.baseReg
  have argsWP (s : State) (h : P s) : WP isa (.block compareArgs) s A := by
    refine WP.mono (args_ok h.1 h.2.1) ?_
    rintro t ⟨ptr, length, mem, rest⟩
    exact ⟨h.1.after mem rest, ptr, length⟩
  have compareCT : RelCT isa (fun s t => A s ∧ A t)
      VG.Impl.RsaPkcs1Sig.X86_64.compare (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs [.rdi, .rsi, .rcx]) _ (by taint_decide)
    refine agree (fun r => if r = .rdi then src else if r = .rsi then ptr + BitVec.ofNat 64 8 else
      BitVec.ofNat 64 dom.length) fun s h r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h.1.source
    · exact h.2.1
    · exact h.2.2
  have backCT : RelCT isa (fun _ _ => True) (.block [.alu .sub .rsi (.imm 8)]) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs []) _ (by taint_decide)
    intro _ _ _
    exact Taint.agree_ofRegs (by simp)
  have compareStage := (((argsCT.wp (fun s t h => ⟨argsWP s h.1, argsWP t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => ⟨h.2.1, h.2.2⟩)).seq compareCT).seq backCT
  have choice : RelCT isa (fun s t => H s ∧ H t)
      (.ite .e (.seq (.seq (.block compareArgs) VG.Impl.RsaPkcs1Sig.X86_64.compare)
        (.block [.alu .sub .rsi (.imm 8)])) (.block []))
      (fun _ _ => True) := by
    apply RelCT.ite (fun s t h => by simp only [eval, h.1.2, h.2.2])
    · exact compareStage.mono (fun _ _ h => ⟨h.1.1.1, h.1.2.1⟩) (fun _ _ h => h)
    · exact RelCT.block_nil (fun _ _ _ => trivial)
  have testCT : RelCT isa (fun _ _ => True) (.block [.alu .test .rdx (.reg .rdx)]) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs []) _ (by taint_decide)
    intro _ _ _
    exact Taint.agree_ofRegs (by simp)
  unfold record
  exact ((headerCT.wp (fun s t h => ⟨headerWP s h.1, headerWP t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => ⟨h.2.1, h.2.2⟩)).seq (choice.seq testCT)

end VG.Proof.Ffdh.X86_64.VettedValidation

end

end

/-! The scan branches only on exact matches against the already-public input. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation
open VG.Impl.Ffdh.VettedGroups

/-- A state in the scan with `gs` ahead: both runs are at the same record. -/
structure At (base src table : Addr) (k : Nat) (dom : List Byte) (gs : List Group) (offset : Nat)
    (s : State) : Prop where
  context : Context base src k dom s
  sym : s.syms tableSym = table
  ptr : s.gpr .rsi = table + BitVec.ofNat 64 offset
  size : offset + (gs.flatMap Group.bytes).length = 17744
  data : TableAt (table + BitVec.ofNat 64 offset) gs s

theorem step_ct {base src table : Addr} {k offset : Nat} {dom : List Byte} {g : Group} {gs : List Group} :
    RelCT isa (fun s t => At base src table k dom (g :: gs) offset s ∧
      At base src table k dom (g :: gs) offset t) step (fun _ _ => True) := by
  let P := At base src table k dom (g :: gs) offset
  let H := fun s : State => s.gpr .rsi = table + BitVec.ofNat 64 offset ∧
    s.zf = some (decide (g.len = k ∧ dom = g.domain.take dom.length))
  have stepWP (s : State) (h : P s) : WP isa record s H := by
    refine WP.mono (record_ok h.context g h.ptr h.data.1) ?_
    rintro t ⟨zero, cursor, _, _⟩
    exact ⟨cursor, zero⟩
  have stepCT := (record_ct (base := base) (src := src) (k := k) (dom := dom) g).mono
    (P' := fun s t => P s ∧ P t)
    (fun _ _ h => ⟨⟨h.1.context, h.1.ptr, h.1.data.1⟩, ⟨h.2.context, h.2.ptr, h.2.data.1⟩⟩)
    (fun _ _ h => h)
  have same (s t : State) (h : H s ∧ H t) : taint.Agree (Taint.ofRegs [.rsi]) s t := by
    refine agree (P := H) (fun _ => table + BitVec.ofNat 64 offset) (fun s h r hr => ?_) s t h
    obtain rfl := List.mem_singleton.mp hr
    exact h.1
  have branches : RelCT isa (fun s t => H s ∧ H t) (.ite .e (.block found) (.block next))
      (fun _ _ => True) := by
    apply RelCT.ite (fun s t h => by simp only [eval, h.1.2, h.2.2])
    · exact RelCT.taint (A := taint) (Taint.ofRegs [.rsi]) (fun s t h => same s t h.1) (by taint_decide)
    · exact RelCT.taint (A := taint) (Taint.ofRegs [.rsi]) (fun s t h => same s t h.1) (by taint_decide)
  rw [step]
  exact ((stepCT.wp (fun s t h => ⟨stepWP s h.1, stepWP t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => ⟨h.2.1, h.2.2⟩)).seq branches

/-- What a record leaves: whether the loop goes on, which is public, and the
next record if it does. -/
theorem step_at {base src table : Addr} {k offset : Nat} {dom : List Byte} {g : Group} {gs : List Group}
    {s : State} (h : At base src table k dom (g :: gs) offset s) :
    WP isa step s fun t =>
      t.zf = some (decide (g.len = k ∧ dom = g.domain.take dom.length) || gs.isEmpty) ∧
      (t.zf = some false → At base src table k dom gs (offset + 8 + 3 * g.len) t) := by
  have total : ((g :: gs).flatMap Group.bytes).length =
      8 + 3 * g.len + (gs.flatMap Group.bytes).length := by
    rw [List.flatMap_cons, List.length_append, VG.Proof.Ffdh.VettedTableFacts.groupBytes_length]
  refine WP.mono_syms (step_ok h.context h.sym ⟨offset, h.ptr, h.size, h.data⟩) ?_
  rintro t ⟨zero, _, miss, mem, rest⟩ sym
  refine ⟨zero, fun no => ?_⟩
  obtain ⟨_, offset', ptr, size, data⟩ := miss no
  have eq : offset' = offset + 8 + 3 * g.len := by
    have := h.size
    rw [total] at this
    omega_using [this, size]
  subst eq
  exact ⟨h.context.after mem rest, (congrFun sym tableSym).trans h.sym, ptr, size, data⟩

theorem scan_ct {base src table : Addr} {k : Nat} {dom : List Byte} :
    RelCT isa (fun s t =>
      (Context base src k dom s ∧ s.syms tableSym = table ∧ TableAt table groups s) ∧
      (Context base src k dom t ∧ t.syms tableSym = table ∧ TableAt table groups t))
      scan (fun _ _ => True) := by
  let P := fun s : State => Context base src k dom s ∧ s.syms tableSym = table ∧ TableAt table groups s
  have startCT : RelCT isa (fun s t => P s ∧ P t) (.block [.leaSym .rsi tableSym]) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs []) _ (by taint_decide)
    intro _ _ _
    exact Taint.agree_ofRegs (by simp)
  have startWP (s : State) (h : P s) : WP isa (.block [.leaSym .rsi tableSym]) s
      (At base src table k dom groups 0) := by
    refine WP.mono_syms (start_ok s) ?_
    rintro t ⟨cursor, mem, rest⟩ sym
    have zero : table + BitVec.ofNat 64 0 = table := BitVec.add_zero _
    exact ⟨h.1.after mem rest, (congrFun sym tableSym).trans h.2.1,
      (cursor.trans h.2.1).trans zero.symm,
      by simpa only [Nat.zero_add, tableBytes] using VG.Proof.Ffdh.VettedTableFacts.tableBytes_length,
      by rw [zero]; exact h.2.2.after mem rest⟩
  have loop : RelCT isa (fun s t => At base src table k dom groups 0 s ∧ At base src table k dom groups 0 t)
      (.loop step .ne) (fun _ _ => True) := by
    refine (RelCT.loop (M := isa) (fun n (s t : State) => ∃ (g : Group) (gs : List Group) (offset : Nat), gs.length = n ∧
      At base src table k dom (g :: gs) offset s ∧ At base src table k dom (g :: gs) offset t) ?_ 9).mono
      (fun s t h => ⟨groups.headD ⟨0, 0, 0⟩, groups.tail, 0, rfl, h.1, h.2⟩) (fun _ _ h => h)
    rintro n s₁ s₂ t₁ t₂ s₁' s₂' ⟨g, gs, offset, size, h₁, h₂⟩ e₁ e₂
    obtain ⟨leak, _, z₁, z₂⟩ := (step_ct.wp (fun s t h => ⟨step_at h.1, step_at h.2⟩))
      s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂⟩ e₁ e₂
    refine ⟨leak, by simp only [eval, z₁.1, z₂.1], fun _ => trivial, fun go => ?_⟩
    cases done : (decide (g.len = k ∧ dom = g.domain.take dom.length) || gs.isEmpty) with
    | true => simp only [eval, z₁.1, done, Option.map_some, Bool.not_true, Option.some.injEq, Bool.false_eq_true] at go
    | false =>
      cases gs with
      | nil => simp only [List.isEmpty_nil, Bool.or_true, Bool.true_eq_false] at done
      | cons g' gs =>
        exact ⟨gs.length, by rw [← size]; exact Nat.lt_succ_self _, g', gs, _, rfl,
          z₁.2 (z₁.1.trans (congrArg some done)), z₂.2 (z₂.1.trans (congrArg some done))⟩
  rw [scan]
  exact ((startCT.wp (fun s t h => ⟨startWP s h.1, startWP t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => ⟨h.2.1, h.2.2⟩)).seq loop

end VG.Proof.Ffdh.X86_64.VettedValidation
