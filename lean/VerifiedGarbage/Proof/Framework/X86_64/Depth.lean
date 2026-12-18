module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
public import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# Stack depth (x86-64)

How much stack below `rsp` code uses at once (`Code.x86_64Depth`), in bytes:
its frames, of registers (`push`) or of buffers (`subRsp`), and the return
addresses of its calls. Code whose instructions never write `rsp` but as the
pushes and pops of its frames (`SpSafe`, what `Artifact.spSafe` checks)
keeps `rsp` (`Exec.rsp`), and changes memory only within the regions it may
write and that many bytes below `rsp` (`Exec.stackFrame`), as
`Exec.frameSp` says of code without frames.
-/

@[expose] public section

namespace VG

/-- `Code.all p` holds of every instruction. -/
theorem Code.all_instrs {I C : Type} {p : I → Bool} {c : Code I C} (h : c.all p = true) :
    ∀ i ∈ instrs c, p i = true := by
  induction c with
  | block is => simpa [Code.all, instrs, List.all_eq_true] using h
  | seq a b iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    exacts [iha h.1 i hi, ihb h.2 i hi]
  | ite _ t e iht ihe =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    exacts [iht h.1 i hi, ihe h.2 i hi]
  | loop b _ ih => exact ih h
  | call _ b ih => exact ih h
  | frame x b y ih =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    simp only [instrs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hi
    rcases hi with rfl | hi | rfl
    exacts [h.1.1, ih h.1.2 i hi, h.2]
  | icall x _ b n ihb ihn =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    simp only [instrs, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hi) | hi
    exacts [h.1.1, ihb h.1.2 i hi, ihn h.2 i hi]

end VG

namespace VG.X86_64

/-- Code whose instructions never write `rsp`, but as the pushes and pops of
its frames. -/
abbrev SpSafe (c : Prog isa) : Prop := ∀ i ∈ instrs c, isa.writesSp i = false

theorem SpSafe.of_all {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) : SpSafe c :=
  fun i hi => by simpa using Code.all_instrs h i hi

/-- An instruction that does not write `rsp` keeps it. -/
theorem exec_rsp {i : Instr} {s s' : State} (hw : isa.writesSp i = false) (h : exec i s = some s') :
    s'.gpr .rsp = s.gpr .rsp := by
  refine exec_gpr ?_ h
  cases i
  case mulx hi lo _ =>
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hw
    simp only [Taint.clobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h => hw.1 h.symm, fun h => hw.2 h.symm⟩
  case push | pop | subRsp | addRsp | allocDyn | freeDyn | save | restore | callr | callm =>
    simp only [reduceExec, reduceCtorEq] at h
  all_goals first | exact hw | decide

/-- Code that writes `rsp` only in its frames keeps it. -/
theorem Exec.rsp {c : Prog isa} (hc : SpSafe c) {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') : s'.gpr .rsp = s.gpr .rsp :=
  Exec.keep (fun s : State => s.gpr .rsp) (ok := fun i => isa.writesSp i = false)
    (fun hi he => exec_rsp hi he) (fun _ hp hq _ => frame_rsp hp hq) hc
    (.inr fun _ _ _ _ hc hr hb => call_ret_gpr hc hr hb) h

/-- A frame's push takes `n ≤ i.frameBytes` bytes below `rsp`, of which
those `k` above the new `rsp` (`allocDyn`'s back chain) become the head of
the writable regions, and stores only within them. -/
theorem push_frameD {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ n k, n ≤ i.frameBytes ∧ k ≤ n ∧ n ≤ (s.gpr .rsp).toNat ∧
      s₁.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 n ∧
      s₁.wr = ⟨s₁.gpr .rsp + BitVec.ofNat 64 k, n - k⟩ :: s.wr ∧
      Frame [below (s.gpr .rsp) n] s.mem s₁.mem := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case push rs =>
    split at h <;> cases h
    rename_i hc
    obtain ⟨-, -, h₃, -⟩ := pushRegs_eq s rs
    refine ⟨_, 0, Nat.le_refl _, Nat.zero_le _, hc.2.2, h₃, ?_, (pushRegs_mem s rs hc.2.1 hc.2.2).1⟩
    rw [h₃, BitVec.add_zero, Nat.sub_zero]; rfl
  case save rs =>
    split at h <;> cases h
    rename_i hc
    obtain ⟨-, -, h₃, -⟩ := pushRegs_eq s rs
    refine ⟨_, _, Nat.le_refl _, Nat.le_refl _, hc.2.2.2, h₃, ?_, (pushRegs_mem s rs hc.2.2.1 hc.2.2.2).1⟩
    simp only [h₃, Instr.frameBytes, BitVec.sub_add_cancel, Nat.sub_self]
  case subRsp bytes =>
    split at h <;> cases h
    rename_i hc
    refine ⟨bytes, 0, Nat.le_refl _, Nat.zero_le _, hc.2.2.2, ?_, ?_, Frame.refl _ _⟩ <;>
      simp [State.setReg, State.setFlags]
  case allocDyn r tmp max =>
    split at h <;> cases h
    rename_i hc
    refine ⟨_, 8, by simp only [Instr.frameBytes]; omega_using [hc.2.1], by omega_using [], hc.2.2.2.1, ?_, ?_, ?_⟩
    · simp only [State.setReg, ite_true]
    · simp only [State.setReg, ite_true, Nat.add_sub_cancel]; rfl
    · exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _
        (Offset.contains_below _ (Nat.le_refl _) (by omega_using []) (by omega_using [hc.2.2.2.1, (s.gpr Reg.rsp).isLt]))

/-- A frame's push of a fixed size takes `i.frameBytes` bytes below `rsp`, puts its
region (`frameWr`, within them) at the head of the writable regions, and stores only
within them. -/
theorem push_frame {i : Instr} (hi : i.dynFrame = false) {s s₁ : State} (h : isa.push i s = some s₁) :
    s₁.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 i.frameBytes ∧
      s₁.wr = i.frameWr (s.gpr .rsp) :: s.wr ∧ i.frameBytes ≤ (s.gpr .rsp).toNat ∧
      Frame [below (s.gpr .rsp) i.frameBytes] s.mem s₁.mem := by
  obtain ⟨-, w, -, e, -, l⟩ := push_eqS hi h
  refine ⟨e, w, l, ?_⟩
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case allocDyn => cases hi
  case push rs =>
    split at h <;> cases h
    rename_i hc
    exact (pushRegs_mem s rs hc.2.1 hc.2.2).1
  case save rs =>
    split at h <;> cases h
    rename_i hc
    exact (pushRegs_mem s rs hc.2.2.1 hc.2.2.2).1
  case subRsp bytes =>
    split at h <;> cases h
    exact Frame.refl _ _

/-- A frame's pop changes memory only in the frame it releases, from `rsp`
to the end of the region at the head of the push's writable regions
(`lose`). -/
theorem pop_frame {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') :
    ∃ f, s₁.wr.head? = some f ∧
      Frame [⟨s₁.gpr .rsp, (f.base - s₁.gpr .rsp).toNat + f.len⟩] s₂.mem s'.mem := by
  cases j <;> simp only [isa, pop, reduceCtorEq] at h
  case pop r k =>
    split at h <;> cases h
    rename_i hc
    refine ⟨_, hc.2.2.2.2, ?_⟩
    rw [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, ← hc.2.2.1]
    exact lose_frame _ _ _ _
  case addRsp bytes =>
    split at h <;> cases h
    rename_i hc
    refine ⟨_, hc.2.2.2.2.2, ?_⟩
    rw [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, ← hc.2.2.2.1]
    exact lose_frame _ _ _ _
  case freeDyn =>
    cases hd : s₁.wr.head? with
    | none => simp only [hd, reduceCtorEq] at h
    | some f =>
      obtain ⟨b, v⟩ := f
      simp only [hd] at h
      split at h <;> cases h
      rename_i hc
      refine ⟨_, rfl, ?_⟩
      rw [hc.1, BitVec.add_comm _ (8 : Addr), BitVec.add_sub_cancel, show ((8 : Addr)).toNat = 8 from rfl,
        Nat.add_comm, ← hc.2.1]
      exact lose_frame _ _ _ _
  case restore rs =>
    split at h <;> cases h
    rename_i hc
    refine ⟨_, hc.2.2.2.2.2, ?_⟩
    rw [BitVec.add_comm (s₁.gpr .rsp), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hc.2.2.1]), Nat.add_zero, ← hc.2.2.2.1]
    exact lose_frame _ _ _ _

/-- A frame's region is within its bytes. -/
theorem frameWr_sub (i : Instr) (sp : Addr) : Region.Sub (i.frameWr sp) (below sp i.frameBytes) := by
  cases i <;> first
    | exact fun _ h => h
    | (intro a h; simp only [Instr.frameWr, Region.Contains] at h; omega)

/-- The stack below `sp - a`, within the stack below `sp`. -/
theorem below_below (sp : Addr) (a n : Nat) : Region.Sub (below (sp - BitVec.ofNat 64 a) n) (below sp (n + a)) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  rw [show x - (sp - BitVec.ofNat 64 (n + a)) = x - (sp - BitVec.ofNat 64 a - BitVec.ofNat 64 n) by
    rw [BitVec.sub_sub sp, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 n)]]
  omega_using [hx]

/-- Code that writes `rsp` only in its frames changes memory only within the
regions it may write, and within `c.x86_64Depth` bytes below `rsp` (its
frames and its calls' return addresses). -/
theorem Exec.stackFrame {c : Prog isa} (hc : SpSafe c) {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') (hd : c.x86_64Depth < 2 ^ 64) :
    Frame (s.wr ++ [below (s.gpr .rsp) c.x86_64Depth]) s.mem s'.mem := by
  induction h with
  | block h => exact Frame.mono (execBlock_regions h).2.2 fun r hr => List.mem_append_left _ hr
  | @seq c₁ c₂ _ s₂ _ _ _ h₁ _ ih₁ ih₂ =>
    have hc₁ : SpSafe c₁ := fun i hi => hc i (List.mem_append_left _ hi)
    have hc₂ : SpSafe c₂ := fun i hi => hc i (List.mem_append_right _ hi)
    simp only [Code.x86_64Depth] at hd ⊢
    have f₁ := Frame.below_mono (ih₁ hc₁ (by omega_using [hd])) (b := max c₁.x86_64Depth c₂.x86_64Depth)
      (by omega_using []) (by omega_using [hd])
    have f₂ := Frame.below_mono (ih₂ hc₂ (by omega_using [hd])) (b := max c₁.x86_64Depth c₂.x86_64Depth)
      (by omega_using []) (by omega_using [hd])
    rw [(Exec.rdwr h₁).2, Exec.rsp hc₁ h₁] at f₂
    exact Frame.trans f₁ f₂
  | iteT _ _ ih =>
    simp only [Code.x86_64Depth] at hd ⊢
    exact Frame.below_mono (ih (fun i hi => hc i (List.mem_append_left _ hi)) (by omega_using [hd])) (by omega_using [])
      (by omega_using [hd])
  | iteF _ _ ih =>
    simp only [Code.x86_64Depth] at hd ⊢
    exact Frame.below_mono (ih (fun i hi => hc i (List.mem_append_right _ hi)) (by omega_using [hd])) (by omega_using [])
      (by omega_using [hd])
  | loopExit _ _ ih => exact ih hc hd
  | @loopNext body _ _ _ _ _ _ h₁ _ _ ih₁ ih₂ =>
    have f₂ := ih₂ hc hd
    rw [(Exec.rdwr h₁).2, Exec.rsp (c := body) hc h₁] at f₂
    exact Frame.trans (ih₁ hc hd) f₂
  | @frame i j b s₀ s₁ s₂ s₃ _ hp hx hq ih =>
    simp only [Code.x86_64Depth] at hd ⊢
    have hb : SpSafe b := fun x hx => hc x (by simp [instrs, hx])
    obtain ⟨n, k, hn, hk, hns, e₁, w₁, f₀⟩ := push_frameD hp
    have f₁ := ih hb (by omega_using [hd])
    rw [w₁, e₁] at f₁
    obtain ⟨f, hf, f₂⟩ := pop_frame hq
    rw [w₁, List.head?_cons, Option.some.injEq] at hf
    subst hf
    have hk' : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk, hns, (s₀.gpr Reg.rsp).isLt])]
    rw [BitVec.add_comm (s₁.gpr Reg.rsp), BitVec.add_sub_cancel, hk', Nat.add_sub_cancel' hk, e₁] at f₂
    have hs : Region.Sub (below (s₀.gpr .rsp) n) (below (s₀.gpr .rsp) (b.x86_64Depth + i.frameBytes)) :=
      below_sub (by omega_using [hn]) (by omega_using [hd])
    refine Frame.trans (Frame.trans (Frame.sub f₀ fun r hr => ?_) (Frame.sub f₁ fun r hr => ?_))
      (Frame.sub f₂ fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hs⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr | rfl
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          fun x hx => hs x (Offset.sub_base _ (by omega_using [hk]) x hx)⟩
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          fun x hx => below_sub (by omega_using [hn]) (by omega_using [hd]) x (below_below _ _ _ x hx)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hs⟩
  | @call _ b s₀ s₁ s₂ s₃ _ hc₁ hb hr ih =>
    simp only [Code.x86_64Depth] at hd ⊢
    have e₁ : s₁ = s₀.callEntry := (Option.some.inj ((call_callEntry s₀).symm.trans hc₁)).symm
    subst e₁
    have hm : s₃.mem = s₂.mem := by
      simp only [isa, ret] at hr; split at hr <;> cases hr; rfl
    have f₀ : Frame (s₀.wr ++ [below (s₀.gpr .rsp) (b.x86_64Depth + 8)]) s₀.mem s₀.callEntry.mem :=
      Frame.writeW (Frame.refl _ _) (List.mem_append_right _ (List.mem_singleton_self _)) _
        (below_call _ (by omega_using []) (by omega_using [hd]))
    have f₁ := ih hc (by omega_using [hd])
    simp only [State.callEntry_wr, State.callEntry_rsp] at f₁
    have f₁' : Frame (s₀.wr ++ [below (s₀.gpr .rsp) (b.x86_64Depth + 8)]) s₀.callEntry.mem s₂.mem :=
      Frame.sub f₁ fun r hr => by
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
        · simp only [List.mem_singleton] at hr; subst hr
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_callee _ _⟩
    rw [hm]; exact Frame.trans f₀ f₁'
  | @icall _ _ b nx s₀ s₁ s₂ s₃ _ _ hc₁ hb hr ih =>
    have hcb : SpSafe b := fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))
    have hd' : b.x86_64Depth + 8 < 2 ^ 64 := by simp only [Code.x86_64Depth] at hd; omega_using [hd]
    have e₁ : s₁ = s₀.callEntry := (Option.some.inj ((call_callEntry s₀).symm.trans hc₁)).symm
    subst e₁
    have hm : s₃.mem = s₂.mem := by
      simp only [isa, ret] at hr; split at hr <;> cases hr; rfl
    have f₀ : Frame (s₀.wr ++ [below (s₀.gpr .rsp) (b.x86_64Depth + 8)]) s₀.mem s₀.callEntry.mem :=
      Frame.writeW (Frame.refl _ _) (List.mem_append_right _ (List.mem_singleton_self _)) _
        (below_call _ (by omega_using []) (by omega_using [hd']))
    have f₁ := ih hcb (by omega_using [hd'])
    simp only [State.callEntry_wr, State.callEntry_rsp] at f₁
    have f₁' : Frame (s₀.wr ++ [below (s₀.gpr .rsp) (b.x86_64Depth + 8)]) s₀.callEntry.mem s₂.mem :=
      Frame.sub f₁ fun r hr => by
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
        · simp only [List.mem_singleton] at hr; subst hr
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_callee _ _⟩
    rw [hm]
    exact Frame.below_mono (Frame.trans f₀ f₁') (Nat.le_max_left _ _) hd
  | @icallNext i nm bd n' b' nn _ _ _ _ _ _ _ ih =>
    have hcn : SpSafe (.icall i n' b' nn) :=
      fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))
    have hle : (Code.icall i n' b' nn).x86_64Depth ≤ (Code.icall i nm bd (.icall i n' b' nn)).x86_64Depth :=
      Nat.le_max_right _ _
    exact Frame.below_mono (ih hcn (by omega_using [hd, hle])) hle hd

end VG.X86_64
