module

public import VerifiedGarbage.TCB.X86_64.Unwind
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Frame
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

/-- The body of a frame of paired code is paired. -/
theorem framesPaired_frame {i j : Instr} {b : Prog isa} (h : framesPaired (.frame i b j) = true) :
    framesPaired b = true := by
  simp only [framesPaired, Bool.and_eq_true] at h
  exact h.2

theorem allocDyn_of_dynFrame {i : Instr} (hi : i.dynFrame = true) : ∃ x t m, i = .allocDyn x t m := by
  unfold Instr.dynFrame at hi
  split at hi
  · exact ⟨_, _, _, rfl⟩
  · cases hi

/-- The body of a frame of paired code whose size is in a register has no
frame that saves registers. -/
theorem framesPaired_dyn {i j : Instr} {b : Prog isa} (h : framesPaired (.frame i b j) = true)
    (hi : i.dynFrame = true) : noSaves b = true := by
  simp only [framesPaired, Bool.and_eq_true] at h
  obtain ⟨h, -⟩ := h
  obtain ⟨x, t, m, rfl⟩ := allocDyn_of_dynFrame hi
  split at h <;> simp_all

theorem unwindChain_eq (i : Instr) : Instr.unwindChain i = i.dynFrame := by
  unfold Instr.unwindChain Instr.dynFrame
  split <;> split <;> first | rfl | simp_all

/-- The push of `allocDyn` stores the stack pointer before it at the one it
leaves (its back chain), below the region it puts at the head of the
writable regions. -/
theorem push_allocDyn {r t : Reg} {mx : Nat} {s s₁ : State} (h : isa.push (.allocDyn r t mx) s = some s₁) :
    ∃ n, 8 ≤ n ∧ n ≤ (Instr.allocDyn r t mx).frameBytes ∧ n ≤ (s.gpr .rsp).toNat ∧
      s₁.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 n ∧
      s₁.wr = ⟨s₁.gpr .rsp + BitVec.ofNat 64 8, n - 8⟩ :: s.wr ∧
      s₁.mem.readW (s₁.gpr .rsp) 64 = s.gpr .rsp := by
  simp only [isa, push] at h
  split at h <;> cases h
  rename_i hc
  refine ⟨_, by omega_using [], by simp only [Instr.frameBytes]; omega_using [hc.2.1], hc.2.2.2.1, ?_, ?_, ?_⟩
  · simp only [State.setReg, ite_true]
  · simp only [State.setReg, ite_true, Nat.add_sub_cancel]; rfl
  · simp only [State.setReg, ite_true]; exact Mem.readW_writeW_self64 _ _ _

theorem cfa_append (u : Unwind.Spec isa) (s : State) (ctx : List Instr) (i : Instr) (a : Addr) :
    u.cfa s (ctx ++ [i]) a =
      if u.chain i then u.load8 s (u.cfa s ctx a) else u.cfa s ctx a + BitVec.ofNat 64 (u.frameBytes i) := by
  induction ctx generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, Unwind.Spec.cfa]; exact ih _

/-- Inside a frame, the writable regions are still apart from the stack the
frame's body uses. -/
theorem frame_inv {i : Instr} {s s₁ : State} {D : Nat} (hp : isa.push i s = some s₁)
    (hd : D + i.frameBytes ≤ (s.gpr .rsp).toNat)
    (hw : ∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) (D + i.frameBytes))) :
    D ≤ (s₁.gpr .rsp).toNat ∧ ∀ r ∈ s₁.wr, r.Disjoint (below (s₁.gpr .rsp) D) := by
  have hlt := (s.gpr .rsp).isLt
  obtain ⟨n, k, hn, hk, hns, e₁, w₁, -⟩ := push_frameD hp
  refine ⟨by rw [e₁, toNat_sub_ofNat hns]; omega_using [hd, hn], fun r hr => ?_⟩
  rw [w₁] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [e₁]
    refine Region.Disjoint.sub_left ?_ (fun x hx => Offset.sub_base (k := n) _ (by omega_using [hk]) x hx)
    show Region.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 n, n⟩ ⟨s.gpr .rsp - BitVec.ofNat 64 n - BitVec.ofNat 64 D, _⟩
    rw [BitVec.sub_sub, ← BitVec.ofNat_add]
    exact fun x h₁ h₂ => Offset.sep_below (s.gpr .rsp) (D + n)
      (a := n) (n := n) (b := n + D) (k := D)
      (by omega_using []) (by omega_using []) (.inr (by omega_using []))
      (by omega_using [hd, hn, hlt]) (by omega_using [hd, hn, hlt]) x h₁ h₂
  · rw [e₁]
    refine (hw r hr).sub_right ?_
    show Region.Sub ⟨s.gpr .rsp - BitVec.ofNat 64 n - BitVec.ofNat 64 D, _⟩ _
    rw [BitVec.sub_sub, ← BitVec.ofNat_add]
    exact Offset.sub_below _ (by omega_using [hn]) (by omega_using [])

/-- Below a frame's push, the back chain a frame of `allocDyn` stores is apart
from the regions its body may write. -/
theorem backChain_disjoint {x t : Reg} {mx : Nat} {s s₁ : State} {D : Nat}
    (hp : isa.push (.allocDyn x t mx) s = some s₁)
    (hd : D + (Instr.allocDyn x t mx).frameBytes ≤ (s.gpr .rsp).toNat)
    (hw : ∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) (D + (Instr.allocDyn x t mx).frameBytes))) :
    ∀ r' ∈ s₁.wr ++ [below (s₁.gpr .rsp) D], Region.Disjoint ⟨s₁.gpr .rsp, 8⟩ r' := by
  have hlt := (s.gpr .rsp).isLt
  obtain ⟨n, h8, hn, hns, e₁, w₁, -⟩ := push_allocDyn hp
  simp only [Instr.frameBytes] at hd hw hn
  intro r' hr'
  rw [w₁] at hr'
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | hr' | rfl
  · exact Offset.base_disjoint _ (Nat.le_refl _) (by omega_using [hns, hlt])
  · refine ((hw r' hr').symm.sub_left ?_)
    rw [e₁]
    exact Offset.sub_below _ (by omega_using [hn]) (by omega_using [h8])
  · exact Offset.base_disjoint_below _ (by omega_using [hd, hn, hlt, h8])

/-- The facts that hold at every point of a run (see the module docs): the
stack pointer is `n` bytes below the entry one, at most the bytes the frames
around the point take (`frameBytes`, the most a frame of `allocDyn` takes),
and those frames give the entry one back (`Unwind.Spec.cfa`). -/
theorem Runs.inv {c : Prog isa} {s : State} {ctx : List Instr} {s' : State}
    (h : Unwind.Runs isa c s ctx s') (hc : SpSafe c) (hpr : framesPaired c = true) (hd : c.x86_64Depth < 2 ^ 64)
    (hD : c.x86_64Depth ≤ (s.gpr .rsp).toNat)
    (hw₀ : ∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) c.x86_64Depth)) :
    ∃ n, n ≤ (ctx.map Instr.frameBytes).sum ∧ s'.gpr .rsp + BitVec.ofNat 64 n = s.gpr .rsp ∧
      unwindSpec.cfa s' ctx (s'.gpr .rsp) = s.gpr .rsp ∧
      (ctx.map Instr.frameBytes).sum ≤ c.x86_64Depth ∧
      Frame (s.wr ++ [below (s.gpr .rsp) c.x86_64Depth]) s.mem s'.mem ∧
      (∀ r ∈ s'.wr, r ∈ s.wr ∨ Region.Sub r (below (s.gpr .rsp) n)) ∧
      (∀ r, r ≠ .rsp → (∀ i ∈ instrs c, Taint.clobbers i r = false) → s'.gpr r = s.gpr r) := by
  have hlt (s : State) := (s.gpr .rsp).isLt
  induction h with
  | start => exact ⟨0, by simp, by simp, rfl, by simp, Frame.refl _ _, fun r hr => .inl hr, fun _ _ _ => rfl⟩
  | done he =>
    have e := Exec.rsp hc he
    refine ⟨0, by simp, by simpa using e, e, by simp, Exec.stackFrame hc he hd, fun r hr => .inl ?_,
      fun r _ hr => Exec.gpr hr he⟩
    rwa [(Exec.rdwr he).2] at hr
  | @block is s₀ s₁ t k he =>
    have hk : ∀ i ∈ is.take k, i ∈ instrs (Code.block is : Prog isa) :=
      fun i hi => List.mem_of_mem_take hi
    obtain ⟨-, hw, hf⟩ := execBlock_regions he
    have hsp := execBlock_keep (fun s : State => s.gpr .rsp) (ok := fun i => isa.writesSp i = false)
      (fun hi he => exec_rsp hi he) (fun i hi => hc i (hk i hi)) he
    refine ⟨0, by simp, by simpa using hsp, hsp, by simp,
      Frame.mono hf fun r hr => List.mem_append_left _ hr, fun r hr => .inl (hw ▸ hr),
      fun r _ hr => execBlock_keep (fun s : State => s.gpr r) (ok := fun i => Taint.clobbers i r = false)
        (fun hi he => exec_gpr hi he) (fun i hi => hr i (hk i hi)) he⟩
  | @seqL c₁ c₂ s₀ _ _ _ ih =>
    have hc₁ : SpSafe c₁ := fun i hi => hc i (List.mem_append_left _ hi)
    simp only [Code.x86_64Depth] at hd hD hw₀ ⊢
    simp only [framesPaired, Bool.and_eq_true] at hpr
    obtain ⟨n, hn, e, ec, hle, hf, hw, hg⟩ := ih hc₁ hpr.1 (by omega_using [hd]) (by omega_using [hD])
      (fun r hr => (hw₀ r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd])))
    exact ⟨n, hn, e, ec, by omega_using [hle], Frame.below_mono hf (by omega_using []) hd, hw,
      fun r hr hcl => hg r hr fun i hi => hcl i (List.mem_append_left _ hi)⟩
  | @seqR c₁ c₂ s₀ s₁ _ _ _ he _ ih =>
    have hc₁ : SpSafe c₁ := fun i hi => hc i (List.mem_append_left _ hi)
    have hc₂ : SpSafe c₂ := fun i hi => hc i (List.mem_append_right _ hi)
    simp only [Code.x86_64Depth] at hd hD hw₀ ⊢
    simp only [framesPaired, Bool.and_eq_true] at hpr
    have hsp := Exec.rsp hc₁ he
    have hwr := (Exec.rdwr he).2
    obtain ⟨n, hn, e, ec, hle, hf, hw, hg⟩ := ih hc₂ hpr.2 (by omega_using [hd]) (by rw [hsp]; omega_using [hD])
      (fun r hr => by
        rw [hsp]; rw [hwr] at hr
        exact (hw₀ r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd])))
    rw [hsp, hwr] at hf hw
    rw [hsp] at e ec
    refine ⟨n, hn, e, ec, by omega_using [hle], Frame.trans
      (Frame.below_mono (Exec.stackFrame hc₁ he (by omega_using [hd])) (by omega_using []) hd)
      (Frame.below_mono hf (by omega_using []) hd), hw, fun r hr hcl => ?_⟩
    rw [hg r hr fun i hi => hcl i (List.mem_append_right _ hi)]
    exact Exec.gpr (fun i hi => hcl i (List.mem_append_left _ hi)) he
  | iteT _ _ ih =>
    simp only [Code.x86_64Depth] at hd hD hw₀ ⊢
    simp only [framesPaired, Bool.and_eq_true] at hpr
    obtain ⟨n, hn, e, ec, hle, hf, hw, hg⟩ := ih (fun i hi => hc i (List.mem_append_left _ hi)) hpr.1
      (by omega_using [hd]) (by omega_using [hD])
      (fun r hr => (hw₀ r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd])))
    exact ⟨n, hn, e, ec, by omega_using [hle], Frame.below_mono hf (by omega_using []) hd, hw,
      fun r hr hcl => hg r hr fun i hi => hcl i (List.mem_append_left _ hi)⟩
  | iteF _ _ ih =>
    simp only [Code.x86_64Depth] at hd hD hw₀ ⊢
    simp only [framesPaired, Bool.and_eq_true] at hpr
    obtain ⟨n, hn, e, ec, hle, hf, hw, hg⟩ := ih (fun i hi => hc i (List.mem_append_right _ hi)) hpr.2
      (by omega_using [hd]) (by omega_using [hD])
      (fun r hr => (hw₀ r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd])))
    exact ⟨n, hn, e, ec, by omega_using [hle], Frame.below_mono hf (by omega_using []) hd, hw,
      fun r hr hcl => hg r hr fun i hi => hcl i (List.mem_append_right _ hi)⟩
  | loopBody _ ih => exact ih hc hpr hd hD hw₀
  | @loopNext body _ s₀ s₁ _ _ _ he _ _ ih =>
    have hsp := Exec.rsp (c := body) hc he
    have hwr := (Exec.rdwr he).2
    obtain ⟨n, hn, e, ec, hle, hf, hw, hg⟩ := ih hc hpr hd (by rw [hsp]; exact hD) (by rw [hsp, hwr]; exact hw₀)
    rw [hsp, hwr] at hf hw
    rw [hsp] at e ec
    refine ⟨n, hn, e, ec, hle, Frame.trans (Exec.stackFrame (c := body) hc he hd) hf, hw, fun r hr hcl => ?_⟩
    rw [hg r hr hcl]
    exact Exec.gpr (c := body) hcl he
  | @frame i b j s₀ s₁ ctx s' hp _ ih =>
    simp only [Code.x86_64Depth] at hd hD hw₀ ⊢
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    have hb : SpSafe b := fun x hx => hc x (by simp [instrs, hx])
    have hpb := framesPaired_frame hpr
    obtain ⟨hs₁, hw₁⟩ := frame_inv (D := b.x86_64Depth) hp hD hw₀
    obtain ⟨m, hm, e, ec, hle, hf, hw, hg⟩ := ih hb hpb (by omega_using [hd]) hs₁ hw₁
    obtain ⟨n, k, hn, hk, hns, e₁, w₁, f₀⟩ := push_frameD hp
    have hfb : emitter.frameBytes i = i.frameBytes := emitter_frameBytes i
    refine ⟨m + n, by omega_using [hm, hn], ?_, ?_, by omega_using [hle], ?_, ?_, ?_⟩
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, e, e₁, BitVec.sub_add_cancel]
    · rw [cfa_append, ec]
      show (if Instr.unwindChain i = true then s'.mem.readW (s₁.gpr .rsp) 64
        else s₁.gpr .rsp + BitVec.ofNat 64 (emitter.frameBytes i)) = _
      rw [unwindChain_eq]
      cases hi : i.dynFrame
      · obtain ⟨e₂, -, -, -⟩ := push_frame hi hp
        simp only [Bool.false_eq_true, ↓reduceIte, hfb, e₂, BitVec.sub_add_cancel]
      · simp only [↓reduceIte]
        obtain ⟨x, t, mx, rfl⟩ := allocDyn_of_dynFrame hi
        obtain ⟨-, -, -, -, -, -, hbc⟩ := push_allocDyn hp
        rw [hf.readW (r := ⟨s₁.gpr .rsp, 8⟩) (by simp [Region.Contains])
          (backChain_disjoint hp hD hw₀) (by decide), hbc]
    · rw [w₁, e₁] at hf
      have hs : Region.Sub (below (s₀.gpr .rsp) n) (below (s₀.gpr .rsp) (b.x86_64Depth + i.frameBytes)) :=
        below_sub (by omega_using [hn]) (by omega_using [hd])
      refine Frame.trans (Frame.sub f₀ fun r hr => ?_) (Frame.sub hf fun r hr => ?_)
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hs⟩
      · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hr
        rcases hr with rfl | hr | rfl
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            fun x hx => hs x (Offset.sub_base _ (by omega_using [hk]) x hx)⟩
        · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            fun x hx => below_sub (by omega_using [hn]) (by omega_using [hd]) x (below_below _ _ _ x hx)⟩
    · intro r hr
      rcases hw r hr with hr | hr
      · rw [w₁] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine .inr ?_
          rw [e₁]
          exact fun a ha => below_sub (by omega_using []) (by omega_using [hm, hn, hle, hd]) a
            (Offset.sub_base _ (by omega_using [hk]) a ha)
        · exact .inl hr
      · refine .inr ?_
        rw [e₁] at hr
        exact fun a ha => below_below _ _ _ a (hr a ha)
    · intro r hr hcl
      obtain ⟨-, -, -, g₁, -⟩ := push_eq hp
      rw [hg r hr fun x hx => hcl x (by simp [instrs, hx]), g₁ r (hcl i (by simp [instrs]))]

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

/-! ## Save frames -/

theorem popRegs_mem (s : State) (rs : List Reg) : (popRegs s rs).mem = s.mem := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

/-- `pop r` for each of `rs`, all different, loads `rs[j]` from `rsp + 8 j`. -/
theorem popRegs_gpr (s : State) (rs : List Reg) (hrs : .rsp ∉ rs) (hnd : rs.Nodup) :
    ∀ j (hj : j < rs.length), (popRegs s rs).gpr rs[j] = s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 (8 * j)) 64 := by
  induction rs generalizing s with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hrs
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    intro j hj
    cases j with
    | zero =>
      have hx' : x ≠ .rsp := fun h => hrs.1 h.symm
      simp only [List.getElem_cons_zero, popRegs]
      rw [(popRegs_eq _ xs).2.2.2 x hx' hx]
      simp [State.setReg, hx']
    | succ j =>
      simp only [List.getElem_cons_succ, popRegs]
      rw [ih _ hrs.2 hnd j (by simp only [List.length_cons] at hj; omega)]
      have hm : ((s.setReg x (s.mem.readW (s.gpr .rsp) 64)).setReg .rsp (s.gpr .rsp + 8)).mem = s.mem := rfl
      have hsp : ((s.setReg x (s.mem.readW (s.gpr .rsp) 64)).setReg .rsp (s.gpr .rsp + 8)).gpr .rsp =
          s.gpr .rsp + 8 := by simp [State.setReg]
      rw [hm, hsp, BitVec.add_assoc]
      congr 2
      rw [show 8 * (j + 1) = 8 + 8 * j by omega, BitVec.ofNat_add]; rfl

theorem dwarfReg_dwarfNum {n : Nat} (hn : n ∈ unwindSaved) {r : Reg} (h : dwarfNum r = n) : r = dwarfReg n := by
  subst h
  cases r <;> simp_all [unwindSaved, dwarfNum, dwarfReg]

theorem unwindSaves_save {i : Instr} {n : Nat} (h : (Instr.unwindSaves i).contains n = true) :
    ∃ rs, i = .save rs := by
  unfold Instr.unwindSaves at h
  split at h
  · exact ⟨_, rfl⟩
  · simp at h

theorem framesPaired_save {rs : List Reg} {b : Prog isa} {j : Instr}
    (h : framesPaired (.frame (.save rs) b j) = true) : j = .restore rs ∧ framesPaired b = true := by
  simp only [framesPaired, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, h₂⟩
  split at h₁ <;> simp_all

/-- The registers a save frame pushed are the bytes below its push's `rsp`. -/
theorem save_slot {rs : List Reg} {s s₁ : State} {m' : Mem} {D : Nat}
    (hp : isa.push (.save rs) s = some s₁) (hD : D + 8 * rs.length ≤ (s.gpr .rsp).toNat)
    (hwr : ∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)))
    (hf : Frame (s₁.wr ++ [below (s₁.gpr .rsp) D]) s₁.mem m') {k : Nat} (hk : k < rs.length) :
    m'.readW (s.gpr .rsp - BitVec.ofNat 64 (8 * (k + 1))) 64 = s.gpr rs[k] := by
  have hlt := (s.gpr .rsp).isLt
  obtain ⟨e₁, w₁, -, -⟩ := push_frame rfl hp
  simp only [Instr.frameBytes] at e₁
  rw [hf.readW (r := ⟨s.gpr .rsp - BitVec.ofNat 64 (8 * (k + 1)), 8⟩) (by simp [Region.Contains])
    (fun r hr => ?_) (by decide)]
  · simp only [isa, push] at hp
    split at hp <;> cases hp
    rename_i hc
    exact (pushRegs_mem s rs hc.2.2.1 hc.2.2.2).2 k hk
  · rw [w₁] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · intro x _ h₂; simp [Instr.frameWr, Region.Contains] at h₂
      · exact ((hwr r hr).symm.sub_left
          (Offset.sub_below _ (by omega_using [hk]) (by omega_using [hk])))
    · simp only [List.mem_singleton] at hr; subst hr
      rw [e₁]
      show Region.Disjoint _ ⟨s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) - BitVec.ofNat 64 D, D⟩
      rw [BitVec.sub_sub, ← BitVec.ofNat_add]
      exact fun x h₁ h₂ => Offset.sep_below (s.gpr .rsp) (D + 8 * rs.length) (a := 8 * (k + 1)) (n := 8)
        (b := 8 * rs.length + D) (k := D) (by omega_using [hk]) (by omega_using [])
        (.inr (by omega_using [hk])) (by omega_using [hD, hlt]) (by omega_using [hD, hlt]) x h₁ h₂

/-- A save frame's pop loads back what its push stored, if the stored bytes
are unchanged. -/
theorem save_restore {rs : List Reg} {s s₁ s₂ s' : State}
    (hp : isa.push (.save rs) s = some s₁) (hq : isa.pop (.restore rs) s₁ s₂ = some s')
    (hm : ∀ k (hk : k < rs.length), s₂.mem.readW (s.gpr .rsp - BitVec.ofNat 64 (8 * (k + 1))) 64 = s.gpr rs[k])
    {k : Nat} (hk : k < rs.length) : s'.gpr rs[k] = s.gpr rs[k] := by
  obtain ⟨-, -, -, e₁, -, -⟩ := push_eqS rfl hp
  simp only [Instr.frameBytes] at e₁
  simp only [isa, push] at hp
  split at hp <;> cases hp
  rename_i hc
  simp only [isa, pop] at hq
  split at hq <;> cases hq
  rename_i hc'
  have hj : rs.length - 1 - k < rs.reverse.length := by rw [List.length_reverse]; omega
  have hr : rs.reverse[rs.length - 1 - k] = rs[k] := by
    rw [List.getElem_reverse]; congr 1; omega
  show (popRegs s₂ rs.reverse).gpr rs[k] = _
  rw [← hr, popRegs_gpr s₂ rs.reverse (fun h => hc.2.2.1 (List.mem_reverse.mp h))
    (List.pairwise_reverse.mpr (hc.2.1.imp fun h e => h e.symm)) _ hj, hr, ← hm k hk, hc'.2.2.2.1]
  congr 1
  rw [(pushRegs_eq s rs).2.2.1, Offset.sub_ofNat_eq (s.gpr .rsp) (a := 8 * (k + 1)) (b := 8 * rs.length) (by omega)]
  congr 2; omega

theorem savedIn_go_shift (u : Unwind.Spec isa) (n : Nat) (l : List Instr) (a e : Nat) :
    Unwind.Spec.savedIn.go u n l (a + e) = (Unwind.Spec.savedIn.go u n l a).map fun p => (p.1 + e, p.2) := by
  induction l generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [Unwind.Spec.savedIn.go]
    split
    · rfl
    · rw [Nat.add_right_comm, ih]

theorem savedIn_append (u : Unwind.Spec isa) (n : Nat) (ctx : List Instr) (i : Instr) :
    u.savedIn n (ctx ++ [i]) = match (u.saves i).idxOf? n with
      | some k => some (0, k)
      | none => (u.savedIn n ctx).map fun p => (p.1 + u.frameBytes i, p.2) := by
  simp only [Unwind.Spec.savedIn, List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [Unwind.Spec.savedIn.go]
  cases h : (u.saves i).idxOf? n
  · simp only
    rw [← savedIn_go_shift, Nat.zero_add]
  · rfl

theorem idxOf?_map_dwarfNum {rs : List Reg} {n k : Nat} (hn : n ∈ unwindSaved)
    (h : (rs.map dwarfNum).idxOf? n = some k) : ∃ hk : k < rs.length, rs[k] = dwarfReg n := by
  obtain ⟨hk, he, -⟩ := List.idxOf?_eq_some_iff.mp h
  simp only [List.length_map] at hk
  exact ⟨hk, dwarfReg_dwarfNum hn (by simpa using he)⟩

/-- Code that preserves a callee-saved register (`Unwind.Spec.preserves`)
leaves it as it was, from a state whose writable regions are apart from the
stack the code uses. -/
theorem Exec.preserves {n : Nat} (hn : n ∈ unwindSaved) {c : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') : SpSafe c → framesPaired c = true → c.x86_64Depth ≤ (s.gpr .rsp).toNat →
      (∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) c.x86_64Depth)) → unwindSpec.preserves n c = true →
      s'.gpr (dwarfReg n) = s.gpr (dwarfReg n) := by
  have hne := dwarfReg_ne n
  have hlt (s : State) := (s.gpr .rsp).isLt
  induction h with
  | block h =>
    intro _ _ _ _ hp
    have hp' := List.all_eq_true.mp hp
    exact execBlock_keep (fun s : State => s.gpr (dwarfReg n)) (ok := fun i => Taint.clobbers i (dwarfReg n) = false)
      (fun hi he => exec_gpr hi he)
      (fun i hi => clobbers_of_clobbersGpr hne (by simpa [unwindSpec] using hp' i hi)) h
  | @seq c₁ c₂ s₀ s₁ s₂ _ _ h₁ _ ih₁ ih₂ =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth, Bool.and_eq_true] at hp hpr hd hw
    have hc₁ : SpSafe c₁ := fun i hi => hc i (List.mem_append_left _ hi)
    have hc₂ : SpSafe c₂ := fun i hi => hc i (List.mem_append_right _ hi)
    have hsp := Exec.rsp hc₁ h₁
    have hwr := (Exec.rdwr h₁).2
    rw [ih₂ hc₂ hpr.2 (by rw [hsp]; omega_using [hd]) (fun r hr => by
        rw [hsp]; rw [hwr] at hr
        exact (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt s₀]))) hp.2,
      ih₁ hc₁ hpr.1 (by omega_using [hd])
        (fun r hr => (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt s₀]))) hp.1]
  | iteT _ _ ih =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth, Bool.and_eq_true] at hp hpr hd hw
    exact ih (fun i hi => hc i (List.mem_append_left _ hi)) hpr.1 (by omega_using [hd])
      (fun r hr => (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt]))) hp.1
  | iteF _ _ ih =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth, Bool.and_eq_true] at hp hpr hd hw
    exact ih (fun i hi => hc i (List.mem_append_right _ hi)) hpr.2 (by omega_using [hd])
      (fun r hr => (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt]))) hp.2
  | loopExit _ _ ih =>
    intro hc hpr hd hw hp
    exact ih hc hpr hd hw hp
  | @loopNext body _ s₀ s₁ _ _ _ h₁ _ _ ih₁ ih₂ =>
    intro hc hpr hd hw hp
    have hsp := Exec.rsp (c := body) hc h₁
    have hwr := (Exec.rdwr h₁).2
    rw [ih₂ hc hpr (by rw [hsp]; exact hd) (by rw [hsp, hwr]; exact hw) hp,
      ih₁ hc hpr hd hw hp]
  | @call _ b s₀ s₁ s₂ s₃ _ hc₁ _ hr ih =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth] at hp hpr hd hw
    have e₁ : s₁ = s₀.callEntry := (Option.some.inj ((call_callEntry s₀).symm.trans hc₁)).symm
    subst e₁
    have hsp : s₀.callEntry.gpr .rsp = s₀.gpr .rsp - 8 := State.callEntry_rsp _
    refine call_ret_gpr hc₁ hr (ih (fun i hi => hc i hi) hpr ?_ (fun r hr => ?_) hp)
    · rw [hsp, show (8 : Addr) = BitVec.ofNat 64 8 from rfl, toNat_sub_ofNat (k := 8) (by omega_using [hd])]
      omega_using [hd]
    · rw [State.callEntry_wr] at hr
      rw [hsp]
      exact (hw r hr).sub_right (below_callee _ _)
  | @frame i j b s₀ s₁ s₂ s₃ _ hp hx hq ih =>
    intro hc hpr hd hw hpres
    simp only [Code.x86_64Depth] at hd hw
    have hb : SpSafe b := fun x hx => hc x (by simp [instrs, hx])
    simp only [Unwind.Spec.preserves, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hpres
    obtain ⟨hs₁, hw₁⟩ := frame_inv hp hd hw
    rcases hpres with hs | ⟨⟨hci, hcj⟩, hpb⟩
    · obtain ⟨rs, rfl⟩ := unwindSaves_save hs
      obtain ⟨rfl, -⟩ := framesPaired_save hpr
      have hs' : (rs.map dwarfNum).contains n = true := hs
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr (List.contains_iff_mem.mp hs'))
      obtain ⟨hk, hr⟩ := idxOf?_map_dwarfNum hn hk
      rw [← hr]
      refine save_restore hp hq (fun k hk => ?_) hk
      have f := Exec.stackFrame hb hx (by omega_using [hd, hlt s₀])
      simp only [Instr.frameBytes] at hd hw
      exact save_slot hp (D := b.x86_64Depth) hd hw f hk
    · simp only [framesPaired, Bool.and_eq_true] at hpr
      exact frame_gpr (clobbers_of_clobbersGpr hne hci) (clobbers_of_clobbersGpr hne hcj) hp hq (ih hb hpr.2 hs₁ hw₁ hpb)
  | @icall i _ b _ s₀ s₁ s₂ s₃ _ _ hc₁ _ hr ih =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth, Bool.and_eq_true] at hp hpr hd hw
    have e₁ : s₁ = s₀.callEntry := (Option.some.inj ((call_callEntry s₀).symm.trans hc₁)).symm
    subst e₁
    have hsp : s₀.callEntry.gpr .rsp = s₀.gpr .rsp - 8 := State.callEntry_rsp _
    refine call_ret_gpr hc₁ hr (ih (fun x hx => hc x (by simp [instrs, hx])) hpr.1 ?_ (fun r hr => ?_) hp.1.2)
    · rw [hsp, show (8 : Addr) = BitVec.ofNat 64 8 from rfl, toNat_sub_ofNat (k := 8) (by omega_using [hd])]
      omega_using [hd]
    · rw [State.callEntry_wr] at hr
      rw [hsp]
      exact (hw r hr).sub_right (fun a ha => below_sub (by omega_using []) (by omega_using [hd, hlt s₀]) a
        (below_callee _ _ a ha))
  | @icallNext i nm b nm' b' nx s₀ _ _ _ _ _ _ ih =>
    intro hc hpr hd hw hp
    have hpr' : framesPaired (.icall i nm' b' nx) = true := by
      simp only [framesPaired, Bool.and_eq_true] at hpr ⊢; exact hpr.2
    have hp' : unwindSpec.preserves n (.icall i nm' b' nx) = true := by
      simp only [Unwind.Spec.preserves, Bool.and_eq_true] at hp ⊢; exact hp.2
    have hle : (Code.icall i nm' b' nx : Prog isa).x86_64Depth ≤
        (Code.icall i nm b (.icall i nm' b' nx) : Prog isa).x86_64Depth := by
      simp only [Code.x86_64Depth]; omega
    exact ih (fun x hx => hc x (by
        simp only [instrs, List.mem_cons, List.mem_append] at hx ⊢
        exact .inr hx)) hpr' (by omega_using [hle, hd])
      (fun r hr => (hw r hr).sub_right (below_sub hle (by omega_using [hd, hlt]))) hp'

theorem savedIn_go_none (u : Unwind.Spec isa) (n : Nat) :
    ∀ (l : List Instr) (d : Nat), (∀ x ∈ l, u.saves x = []) → Unwind.Spec.savedIn.go u n l d = none
  | [], _, _ => rfl
  | i :: is, d, h => by
    simp only [Unwind.Spec.savedIn.go, h i (List.mem_cons_self ..)]
    exact savedIn_go_none u n is _ fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The frames around a point of code with no frame that saves registers
save none. -/
theorem Runs.unwindSaves {c : Prog isa} {s : State} {ctx : List Instr} {s' : State}
    (h : Unwind.Runs isa c s ctx s') : noSaves c = true → ∀ x ∈ ctx, Instr.unwindSaves x = [] := by
  induction h with
  | start | done _ | block _ _ => intro _ x hx; simp at hx
  | seqL _ ih | iteT _ _ ih =>
    intro hc; simp only [noSaves, Bool.and_eq_true] at hc; exact ih hc.1
  | seqR _ _ ih | iteF _ _ ih =>
    intro hc; simp only [noSaves, Bool.and_eq_true] at hc; exact ih hc.2
  | loopBody _ ih => exact ih
  | loopNext _ _ _ ih => exact ih
  | frame _ _ ih =>
    intro hc x hx
    simp only [noSaves, Bool.and_eq_true, List.isEmpty_iff] at hc
    rcases List.mem_append.mp hx with hx | hx
    · exact ih hc.2 x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hc.1

/-- What the rules say of a callee-saved register at a point of a run: where
the frames around it saved it (`Unwind.Spec.savedIn`), or else that it holds
its value on entry. -/
def SavedAt (n : Nat) (s s' : State) : Option (Nat × Nat) → Prop
  | none => s'.gpr (dwarfReg n) = s.gpr (dwarfReg n)
  | some (d, k) => s'.mem.readW (s.gpr .rsp - BitVec.ofNat 64 (d + 8 * (k + 1))) 64 = s.gpr (dwarfReg n)

theorem SavedAt.congr {n : Nat} {s t s' : State} {o : Option (Nat × Nat)} (h₁ : t.gpr .rsp = s.gpr .rsp)
    (h₂ : t.gpr (dwarfReg n) = s.gpr (dwarfReg n)) (h : SavedAt n t s' o) : SavedAt n s s' o := by
  rcases o with _ | ⟨d, k⟩
  · exact h.trans h₂
  · show s'.mem.readW (s.gpr .rsp - _) 64 = s.gpr (dwarfReg n)
    rw [← h₁, ← h₂]; exact h

/-- At every point of a run of code that preserves a callee-saved register,
the register is where the rules say (`SavedAt`). -/
theorem Runs.saved {n : Nat} (hn : n ∈ unwindSaved) {c : Prog isa} {s : State} {ctx : List Instr} {s' : State}
    (h : Unwind.Runs isa c s ctx s') : SpSafe c → framesPaired c = true → c.x86_64Depth ≤ (s.gpr .rsp).toNat →
      (∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) c.x86_64Depth)) → unwindSpec.preserves n c = true →
      SavedAt n s s' (unwindSpec.savedIn n ctx) := by
  have hne := dwarfReg_ne n
  have hlt (s : State) := (s.gpr .rsp).isLt
  induction h with
  | start => intro _ _ _ _ _; exact rfl
  | done he => intro hc hpr hd hw hp; exact Exec.preserves hn he hc hpr hd hw hp
  | @block is s₀ s₁ t k he =>
    intro _ _ _ _ hp
    have hp' := List.all_eq_true.mp hp
    exact execBlock_keep (fun s : State => s.gpr (dwarfReg n)) (ok := fun i => Taint.clobbers i (dwarfReg n) = false)
      (fun hi he => exec_gpr hi he)
      (fun i hi => clobbers_of_clobbersGpr hne (by simpa [unwindSpec] using hp' i (List.mem_of_mem_take hi))) he
  | seqL _ ih =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth, Bool.and_eq_true] at hp hpr hd hw
    exact ih (fun i hi => hc i (List.mem_append_left _ hi)) hpr.1 (by omega_using [hd])
      (fun r hr => (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt]))) hp.1
  | @seqR c₁ c₂ s₀ s₁ _ _ _ he _ ih =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth, Bool.and_eq_true] at hp hpr hd hw
    have hc₁ : SpSafe c₁ := fun i hi => hc i (List.mem_append_left _ hi)
    have hsp := Exec.rsp hc₁ he
    have hwr := (Exec.rdwr he).2
    have hw' : ∀ r ∈ s₀.wr, r.Disjoint (below (s₀.gpr .rsp) c₁.x86_64Depth) :=
      fun r hr => (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt s₀]))
    refine SavedAt.congr hsp (Exec.preserves hn he hc₁ hpr.1 (by omega_using [hd]) hw' hp.1)
      (ih (fun i hi => hc i (List.mem_append_right _ hi)) hpr.2 (by rw [hsp]; omega_using [hd])
        (fun r hr => ?_) hp.2)
    rw [hsp]; rw [hwr] at hr
    exact (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt s₀]))
  | iteT _ _ ih =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth, Bool.and_eq_true] at hp hpr hd hw
    exact ih (fun i hi => hc i (List.mem_append_left _ hi)) hpr.1 (by omega_using [hd])
      (fun r hr => (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt]))) hp.1
  | iteF _ _ ih =>
    intro hc hpr hd hw hp
    simp only [Unwind.Spec.preserves, framesPaired, Code.x86_64Depth, Bool.and_eq_true] at hp hpr hd hw
    exact ih (fun i hi => hc i (List.mem_append_right _ hi)) hpr.2 (by omega_using [hd])
      (fun r hr => (hw r hr).sub_right (below_sub (by omega_using []) (by omega_using [hd, hlt]))) hp.2
  | loopBody _ ih =>
    intro hc hpr hd hw hp
    exact ih hc hpr hd hw hp
  | @loopNext body _ s₀ s₁ _ _ _ he _ _ ih =>
    intro hc hpr hd hw hp
    have hsp := Exec.rsp (c := body) hc he
    have hwr := (Exec.rdwr he).2
    exact SavedAt.congr hsp (Exec.preserves hn he hc hpr hd hw hp)
      (ih hc hpr (by rw [hsp]; exact hd) (by rw [hsp, hwr]; exact hw) hp)
  | @frame i b j s₀ s₁ ctx s' hp r ih =>
    intro hc hpr hd hw hpres
    simp only [Code.x86_64Depth] at hd hw
    have hb : SpSafe b := fun x hx => hc x (by simp [instrs, hx])
    rw [savedIn_append]
    cases hk : (unwindSpec.saves i).idxOf? n with
    | some k =>
      have hs : (Instr.unwindSaves i).contains n = true :=
        List.contains_iff_mem.mpr (by
          obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.mp hk
          exact he ▸ List.getElem_mem hl)
      obtain ⟨rs, rfl⟩ := unwindSaves_save hs
      obtain ⟨hk', hr⟩ := idxOf?_map_dwarfNum hn hk
      obtain ⟨hs₁, hw₁⟩ := frame_inv (D := b.x86_64Depth) hp hd hw
      obtain ⟨-, -, -, -, -, hf, -, -⟩ := Runs.inv r hb (framesPaired_frame hpr) (by omega_using [hd, hlt s₀])
        hs₁ hw₁
      simp only [Instr.frameBytes] at hd hw
      show s'.mem.readW (s₀.gpr .rsp - BitVec.ofNat 64 (0 + 8 * (k + 1))) 64 = s₀.gpr (dwarfReg n)
      rw [Nat.zero_add, ← hr]
      exact save_slot hp hd hw hf hk'
    | none =>
      simp only [Unwind.Spec.preserves, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hpres
      have hs : (unwindSpec.saves i).contains n = false := by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr (List.contains_iff_mem.mp h))
        rw [hk] at hk'; cases hk'
      rcases hpres with hs' | ⟨⟨hci, -⟩, hpb⟩
      · rw [hs] at hs'; cases hs'
      have hpb' := framesPaired_frame hpr
      obtain ⟨hs₁, hw₁⟩ := frame_inv hp hd hw
      have ih' := ih hb hpb' hs₁ hw₁ hpb
      obtain ⟨-, -, -, g₀, -⟩ := push_eq hp
      have g₁ : s₁.gpr (dwarfReg n) = s₀.gpr (dwarfReg n) := g₀ _ (clobbers_of_clobbersGpr hne hci)
      cases hi : i.dynFrame
      case true =>
        have hsn : unwindSpec.savedIn n ctx = none :=
          savedIn_go_none unwindSpec n _ 0 fun x hx =>
            Runs.unwindSaves r (framesPaired_dyn hpr hi) x (List.mem_reverse.mp hx)
        revert ih'
        rw [hsn]
        intro ih'; exact ih'.trans g₁
      obtain ⟨-, -, -, e₁, -, -⟩ := push_eqS hi hp
      revert ih'
      rcases unwindSpec.savedIn n ctx with _ | ⟨d, k⟩
      · intro ih'; exact ih'.trans g₁
      · intro ih'
        show s'.mem.readW (s₀.gpr .rsp - BitVec.ofNat 64 (d + unwindSpec.frameBytes i + 8 * (k + 1))) 64 = _
        rw [← g₁, ← ih', e₁, BitVec.sub_sub, ← BitVec.ofNat_add]
        show _ = s'.mem.readW (s₀.gpr .rsp - BitVec.ofNat 64 (i.frameBytes + (d + 8 * (k + 1)))) 64
        rw [show unwindSpec.frameBytes i = i.frameBytes from emitter_frameBytes i]
        congr 3; omega

theorem unwindSound : Unwind.Sound isa unwindSpec := by
  intro c s hok hentry
  have hok' : (c.all fun i => !isa.writesSp i) = true ∧ framesPaired c = true := by
    simpa [unwindSpec] using hok
  have hc : SpSafe c := SpSafe.of_all hok'.1
  obtain ⟨hD, hD8, hwr⟩ := hentry
  rw [unwindDepth_eq] at hD hD8 hwr
  have hd : c.x86_64Depth < 2 ^ 64 := by omega_using [hD8]
  refine ⟨fun ctx s' hr => ?_, fun b s₁ he => ?_⟩
  · obtain ⟨-, -, -, ec, -, hf, -, -⟩ := Runs.inv hr hc hok'.2 hd hD (fun r hr => (hwr r hr).2)
    refine ⟨ec, ?_, fun n hn hp => ?_⟩
    · show s'.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64
      refine hf.readW (r := ⟨s.gpr .rsp, 8⟩) (by simp [Region.Contains]) (fun r hr => ?_)
        (by omega_using [])
      rcases List.mem_append.mp hr with hr | hr
      · exact Region.Disjoint.symm (hwr r hr).1
      · simp only [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint_below _ (by omega_using [hD8])
    · have h := Runs.saved hn hr hc hok'.2 hD (fun r hr => (hwr r hr).2) hp
      revert h
      rcases unwindSpec.savedIn n ctx with _ | ⟨d, k⟩ <;> exact id
  · obtain ⟨ctx, s', hr, rfl, hle, -⟩ := Enters.runs he
    obtain ⟨d, hm, e, -, -, -, hw, -⟩ := Runs.inv hr hc hok'.2 hd hD (fun r hr => (hwr r hr).2)
    show unwindEntryOk b s'.callEntry
    have hsp : s'.callEntry.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (d + 8) := by
      rw [State.callEntry_rsp, ← e, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.add_sub_cancel]
      rfl
    simp only [unwindEntryOk, unwindDepth_eq, State.callEntry_wr, hsp]
    replace hle : d + b.x86_64Depth + 8 ≤ c.x86_64Depth := by omega_using [hle, hm]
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
