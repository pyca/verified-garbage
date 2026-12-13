module

public import VerifiedGarbage.TCB.X86_64.Unwind
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.Inline
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# x86-64's unwind rules hold

`unwind`, the rules of `TCB/X86_64/Unwind.lean` with the proof that they hold
(`Unwind.Sound`), which the emitter's driver gives the x86-64 target. At every
point of a run of code whose instructions write `rsp` only in its frames
(`SpSafe`), `rsp` is the entry one less the frames around the point, memory
has changed only in the writable regions and the stack the code uses
(`Exec.stackFrame`, of a whole run), so not at the return address, and a
register no instruction writes is unchanged (`Runs.inv`); a call is entered
below all of them (`Enters.runs`).
-/

@[expose] public section

namespace VG.X86_64

theorem emitter_frameBytes (i : Instr) : emitter.frameBytes i = i.frameBytes := by
  cases i <;> rfl

theorem unwindDepth_eq (c : Prog isa) : unwindDepth c = c.x86_64Depth := by
  induction c <;> simp_all only [unwindDepth, Code.x86_64Depth, emitter_frameBytes]

theorem unwindSpec_depth (ctx : List Instr) :
    unwindSpec.depth ctx = (ctx.map Instr.frameBytes).sum := by
  show (ctx.map emitter.frameBytes).sum = _
  rw [show emitter.frameBytes = Instr.frameBytes from funext emitter_frameBytes]

theorem dwarfReg_ne (n : Nat) : dwarfReg n ≠ .rsp := by
  unfold dwarfReg; split <;> decide

/-- What `Instr.clobbersGpr` says of a register other than `rsp` is what the
proofs' `Taint.clobbers` says. -/
theorem clobbers_of_clobbersGpr {i : Instr} {r : Reg} (hr : r ≠ .rsp)
    (h : i.clobbersGpr r = false) : Taint.clobbers i r = false := by
  cases i <;> simp_all [Instr.clobbersGpr, Taint.clobbers, Taint.dstOf, Instr.dst]

/-- The facts that hold at every point of a run (see the module docs). -/
theorem Runs.inv {c : Prog isa} {s : State} {ctx : List Instr} {s' : State}
    (h : Unwind.Runs isa c s ctx s') (hc : SpSafe c) (hd : c.x86_64Depth < 2 ^ 64) :
    s'.gpr .rsp + BitVec.ofNat 64 (ctx.map Instr.frameBytes).sum = s.gpr .rsp ∧
      (ctx.map Instr.frameBytes).sum ≤ c.x86_64Depth ∧
      Frame (s.wr ++ [below (s.gpr .rsp) c.x86_64Depth]) s.mem s'.mem ∧
      (∀ r ∈ s'.wr, r ∈ s.wr ∨ Region.Sub r (below (s.gpr .rsp) (ctx.map Instr.frameBytes).sum)) ∧
      (∀ r, r ≠ .rsp → (∀ i ∈ instrs c, Taint.clobbers i r = false) → s'.gpr r = s.gpr r) := by
  induction h with
  | start => exact ⟨by simp, by simp, Frame.refl _ _, fun r hr => .inl hr, fun _ _ _ => rfl⟩
  | done he =>
    refine ⟨by simpa using Exec.rsp hc he, by simp, Exec.stackFrame hc he hd, fun r hr => .inl ?_,
      fun r _ hr => Exec.gpr hr he⟩
    rwa [(Exec.rdwr he).2] at hr
  | @block is s₀ s₁ t k he =>
    have hk : ∀ i ∈ is.take k, i ∈ instrs (Code.block is : Prog isa) :=
      fun i hi => List.mem_of_mem_take hi
    obtain ⟨-, hw, hf⟩ := execBlock_regions he
    have hsp := execBlock_keep (fun s : State => s.gpr .rsp) (ok := fun i => isa.writesSp i = false)
      (fun hi he => exec_rsp hi he) (fun i hi => hc i (hk i hi)) he
    refine ⟨by simpa using hsp, by simp,
      Frame.mono hf fun r hr => List.mem_append_left _ hr, fun r hr => .inl (hw ▸ hr),
      fun r _ hr => execBlock_keep (fun s : State => s.gpr r) (ok := fun i => Taint.clobbers i r = false)
        (fun hi he => exec_gpr hi he) (fun i hi => hr i (hk i hi)) he⟩
  | @seqL c₁ c₂ _ _ _ _ ih =>
    have hc₁ : SpSafe c₁ := fun i hi => hc i (List.mem_append_left _ hi)
    simp only [Code.x86_64Depth] at hd ⊢
    obtain ⟨e, hle, hf, hw, hg⟩ := ih hc₁ (by omega_using [hd])
    exact ⟨e, by omega_using [hle], Frame.below_mono hf (by omega_using []) hd, hw,
      fun r hr hcl => hg r hr fun i hi => hcl i (List.mem_append_left _ hi)⟩
  | @seqR c₁ c₂ s₀ s₁ _ _ _ he _ ih =>
    have hc₁ : SpSafe c₁ := fun i hi => hc i (List.mem_append_left _ hi)
    have hc₂ : SpSafe c₂ := fun i hi => hc i (List.mem_append_right _ hi)
    simp only [Code.x86_64Depth] at hd ⊢
    obtain ⟨e, hle, hf, hw, hg⟩ := ih hc₂ (by omega_using [hd])
    have hsp := Exec.rsp hc₁ he
    have hwr := (Exec.rdwr he).2
    rw [hsp, hwr] at hf hw
    rw [hsp] at e
    refine ⟨e, by omega_using [hle], Frame.trans
      (Frame.below_mono (Exec.stackFrame hc₁ he (by omega_using [hd])) (by omega_using []) hd)
      (Frame.below_mono hf (by omega_using []) hd), hw, fun r hr hcl => ?_⟩
    rw [hg r hr fun i hi => hcl i (List.mem_append_right _ hi)]
    exact Exec.gpr (fun i hi => hcl i (List.mem_append_left _ hi)) he
  | iteT _ _ ih =>
    simp only [Code.x86_64Depth] at hd ⊢
    obtain ⟨e, hle, hf, hw, hg⟩ := ih (fun i hi => hc i (List.mem_append_left _ hi)) (by omega_using [hd])
    exact ⟨e, by omega_using [hle], Frame.below_mono hf (by omega_using []) hd, hw,
      fun r hr hcl => hg r hr fun i hi => hcl i (List.mem_append_left _ hi)⟩
  | iteF _ _ ih =>
    simp only [Code.x86_64Depth] at hd ⊢
    obtain ⟨e, hle, hf, hw, hg⟩ := ih (fun i hi => hc i (List.mem_append_right _ hi)) (by omega_using [hd])
    exact ⟨e, by omega_using [hle], Frame.below_mono hf (by omega_using []) hd, hw,
      fun r hr hcl => hg r hr fun i hi => hcl i (List.mem_append_right _ hi)⟩
  | loopBody _ ih => exact ih hc hd
  | @loopNext body _ s₀ s₁ _ _ _ he _ _ ih =>
    obtain ⟨e, hle, hf, hw, hg⟩ := ih hc hd
    have hsp := Exec.rsp (c := body) hc he
    have hwr := (Exec.rdwr he).2
    rw [hsp, hwr] at hf hw
    rw [hsp] at e
    refine ⟨e, hle, Frame.trans (Exec.stackFrame (c := body) hc he hd) hf, hw, fun r hr hcl => ?_⟩
    rw [hg r hr hcl]
    exact Exec.gpr (c := body) hcl he
  | @frame i b j s₀ s₁ ctx s' hp _ ih =>
    simp only [Code.x86_64Depth] at hd ⊢
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    have hb : SpSafe b := fun x hx => hc x (by simp [instrs, hx])
    obtain ⟨e, hle, hf, hw, hg⟩ := ih hb (by omega_using [hd])
    obtain ⟨e₁, w₁, -, f₀⟩ := push_frame hp
    rw [w₁, e₁] at hf
    rw [e₁] at e hw
    refine ⟨?_, by omega_using [hle], ?_, ?_, ?_⟩
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, e, BitVec.sub_add_cancel]
    · refine Frame.trans (Frame.sub f₀ fun r hr => ?_) (Frame.sub hf fun r hr => ?_)
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          below_sub (by omega_using []) (by omega_using [hd])⟩
      · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hr
        rcases hr with rfl | hr | rfl
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            below_sub (by omega_using []) (by omega_using [hd])⟩
        · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_below _ _ _⟩
    · intro r hr
      rcases hw r hr with hr | hr
      · rw [w₁, e₁] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact .inr (below_sub (by omega_using []) (by omega_using [hle, hd]))
        · exact .inl hr
      · exact .inr fun a ha => below_below _ _ _ a (hr a ha)
    · intro r hr hcl
      obtain ⟨-, -, -, g₁, -⟩ := push_eq hp
      rw [hg r hr fun x hx => hcl x (by simp [instrs, hx]), g₁ r hr]

/-- A call is entered at a point of the run, below the frames around it and
the return address it stores. -/
theorem Enters.runs {c : Prog isa} {s : State} {b : Prog isa} {s₁ : State}
    (h : Unwind.Enters isa c s b s₁) :
    ∃ ctx s', Unwind.Runs isa c s ctx s' ∧ s₁ = s'.callEntry ∧
      (ctx.map Instr.frameBytes).sum + b.x86_64Depth + 8 ≤ c.x86_64Depth ∧
      ∀ i n b' nx, c = .icall i n b' nx → ctx = [] ∧ s' = s := by
  induction h with
  | call hc =>
    refine ⟨[], _, .start, (Option.some.inj ((call_callEntry _).symm.trans hc)).symm, ?_,
      fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    simp only [Code.x86_64Depth, List.map_nil, List.sum_nil]; omega_using []
  | icall _ hc =>
    refine ⟨[], _, .start, (Option.some.inj ((call_callEntry _).symm.trans hc)).symm, ?_,
      fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    simp only [Code.x86_64Depth, List.map_nil, List.sum_nil]; omega_using []
  | icallNext _ _ _ ih =>
    obtain ⟨ctx, s', -, e, hle, hi⟩ := ih
    obtain ⟨rfl, rfl⟩ := hi _ _ _ _ rfl
    refine ⟨[], _, .start, e, ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    simp only [Code.x86_64Depth, List.map_nil, List.sum_nil] at hle ⊢; omega_using [hle]
  | seqL _ ih =>
    obtain ⟨ctx, s', r, e, hle, -⟩ := ih
    exact ⟨ctx, s', .seqL r, e, by simp only [Code.x86_64Depth]; omega_using [hle],
      fun _ _ _ _ h => by cases h⟩
  | seqR he _ ih =>
    obtain ⟨ctx, s', r, e, hle, -⟩ := ih
    exact ⟨ctx, s', .seqR he r, e, by simp only [Code.x86_64Depth]; omega_using [hle],
      fun _ _ _ _ h => by cases h⟩
  | iteT hv _ ih =>
    obtain ⟨ctx, s', r, e, hle, -⟩ := ih
    exact ⟨ctx, s', .iteT hv r, e, by simp only [Code.x86_64Depth]; omega_using [hle],
      fun _ _ _ _ h => by cases h⟩
  | iteF hv _ ih =>
    obtain ⟨ctx, s', r, e, hle, -⟩ := ih
    exact ⟨ctx, s', .iteF hv r, e, by simp only [Code.x86_64Depth]; omega_using [hle],
      fun _ _ _ _ h => by cases h⟩
  | loopBody _ ih =>
    obtain ⟨ctx, s', r, e, hle, -⟩ := ih
    exact ⟨ctx, s', .loopBody r, e, by simp only [Code.x86_64Depth] at hle ⊢; omega_using [hle],
      fun _ _ _ _ h => by cases h⟩
  | loopNext he hv _ ih =>
    obtain ⟨ctx, s', r, e, hle, -⟩ := ih
    exact ⟨ctx, s', .loopNext he hv r, e, hle, fun _ _ _ _ h => by cases h⟩
  | frame hp _ ih =>
    obtain ⟨ctx, s', r, e, hle, -⟩ := ih
    refine ⟨_, s', .frame hp r, e, ?_, fun _ _ _ _ h => by cases h⟩
    simp only [Code.x86_64Depth, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega_using [hle]

/-- The stack the frames around a point take is apart from the return address
of a call there and the stack below it that the callee uses. -/
theorem below_disjoint_call (p : Addr) {d e : Nat} (h : d + 8 + e ≤ 2 ^ 64) :
    (below p d).Disjoint ⟨p - BitVec.ofNat 64 (d + 8), 8⟩ ∧
      (below p d).Disjoint ⟨p - BitVec.ofNat 64 (d + 8 + e), e⟩ := by
  show Region.Disjoint ⟨p - BitVec.ofNat 64 d, d⟩ _ ∧ Region.Disjoint ⟨p - BitVec.ofNat 64 d, d⟩ _
  rw [Offset.sub_ofNat_eq p (a := d) (b := d + 8 + e) (by omega_using []),
    Offset.sub_ofNat_eq p (a := d + 8) (b := d + 8 + e) (by omega_using [])]
  exact ⟨Offset.disjoint _ (by omega_using []) (by omega_using [h]) (by omega_using [h]),
    Offset.disjoint_base _ (by omega_using []) (by omega_using [h])⟩

theorem unwindSound : Unwind.Sound isa unwindSpec := by
  intro c s hok hentry
  have hc : SpSafe c := SpSafe.of_all hok
  obtain ⟨hD, hD8, hwr⟩ := hentry
  rw [unwindDepth_eq] at hD hD8 hwr
  have hd : c.x86_64Depth < 2 ^ 64 := by omega_using [hD8]
  refine ⟨fun ctx s' hr => ?_, fun b s₁ he => ?_⟩
  · obtain ⟨e, -, hf, -, hg⟩ := Runs.inv hr hc hd
    refine ⟨?_, ?_, fun n _ hk => ?_⟩
    · show s'.gpr .rsp + _ = s.gpr .rsp
      rw [unwindSpec_depth]; exact e
    · show s'.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64
      refine hf.readW (r := ⟨s.gpr .rsp, 8⟩) (by simp [Region.Contains]) (fun r hr => ?_)
        (by omega_using [])
      rcases List.mem_append.mp hr with hr | hr
      · exact Region.Disjoint.symm (hwr r hr).1
      · simp only [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint_below _ (by omega_using [hD8])
    · have hk' := Code.all_instrs hk
      exact hg _ (dwarfReg_ne n) fun i hi =>
        clobbers_of_clobbersGpr (dwarfReg_ne n) (by simpa [unwindSpec] using hk' i hi)
  · obtain ⟨ctx, s', hr, rfl, hle, -⟩ := Enters.runs he
    obtain ⟨e, -, -, hw, -⟩ := Runs.inv hr hc hd
    show unwindEntryOk b s'.callEntry
    have hsp : s'.callEntry.gpr .rsp =
        s.gpr .rsp - BitVec.ofNat 64 ((ctx.map Instr.frameBytes).sum + 8) := by
      rw [State.callEntry_rsp, ← e, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.add_sub_cancel]
      rfl
    simp only [unwindEntryOk, unwindDepth_eq, State.callEntry_wr, hsp]
    generalize (ctx.map Instr.frameBytes).sum = d at hle hw
    refine ⟨?_, by omega_using [hle, hd], fun r hr => ?_⟩
    · rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hle, hd])]
        omega_using [hle, hD]), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hle, hd])]
      omega_using [hle, hD]
    · rw [BitVec.sub_sub, ← BitVec.ofNat_add]
      have s₁ : Region.Sub ⟨s.gpr .rsp - BitVec.ofNat 64 (d + 8), 8⟩ (below (s.gpr .rsp) c.x86_64Depth) :=
        Offset.sub_below _ (by omega_using [hle]) (by omega_using [hle])
      have s₂ : Region.Sub ⟨s.gpr .rsp - BitVec.ofNat 64 (d + 8 + b.x86_64Depth), b.x86_64Depth⟩
          (below (s.gpr .rsp) c.x86_64Depth) :=
        Offset.sub_below _ (by omega_using [hle]) (by omega_using [hle])
      rcases hw r hr with hr | hr
      · have := (hwr r hr).2
        exact ⟨this.sub_right s₁, this.sub_right s₂⟩
      · obtain ⟨h₁, h₂⟩ := below_disjoint_call (s.gpr .rsp) (d := d) (e := b.x86_64Depth)
          (by omega_using [hle, hd])
        exact ⟨h₁.sub_left hr, h₂.sub_left hr⟩

/-- x86-64's unwind rules, with the proof that they hold. -/
def unwind : Unwind.Target isa := ⟨unwindSpec, unwindSound⟩

end VG.X86_64
