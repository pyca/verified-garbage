module

public import VerifiedGarbage.Impl.CallFwd.ArmReg
public import VerifiedGarbage.Proof.Framework.Arm.CallWipe
public import VerifiedGarbage.Proof.Framework.Scratch
import VerifiedGarbage.Proof.Framework.Arm.CallFwd
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Arm.Frame

-- separate module: a framework lemma, kept apart from `CallWipe.lean` and
-- `CallFwd.lean`, which many modules import, so that it rebuilds only its user

/-!
# A call with the caller's arguments, all in registers (ARMv7)

`Verified.callFwdReg`: a function verified against `sig.contract` with
`stack` bytes of stack, whose arguments are all in registers
(`nsaa sig = 0`), is verified against the same contract with `stack + 16`
bytes when called by `callFwdReg` (`Impl.CallFwd.ArmReg.callFwdReg`), whose
frame and first block are `callWipe`'s: the callee runs as `callWipe`'s
first function does (`cw_body_wp`), and `ldr lr, [sp, #12]` and the pop
restore the return address and `r4`, as `callFwd`'s do (`fwdRestore_run`).
The frame is memory the callee's contract reads on entry, which the
caller's says nothing of, and the pop loses it: the precondition, leak and
postcondition must read the memory on entry only within the buffers
(`hpre`, `hleak`, `hpost`), and the postcondition the memory on return only
within them (`hpostOut`). A function proved with a scratch buffer argument
(`Sig.scratchContract`) has these if the function without it does
(`pre_withScratch`, `post_withScratch`, `postOut_withScratch`).
-/

@[expose] public section

namespace VG.Arm

open VG.Impl.CallWipe.Arm VG.Arm.FrameStack
open VG.Impl.CallFwd.ArmReg (callFwdReg)

/-- The stack `callFwdReg` and its callee use: its frame, and the callee's. -/
theorem armStack_callFwdReg {r : Reg} {name : String} {body : Prog isa} :
    armStack (callFwdReg r name body) = armStack body + 16 := by
  simp only [callFwdReg, armStack, Nat.zero_max, Nat.max_zero, List.length_cons, List.length_nil]

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

theorem fwdReg_in {c s : State} (h16 : 16 ≤ s.sp.toNat)
    (hw : c.wr = ⟨State.addr (s.sp - BitVec.ofNat 32 16), 16⟩ :: s.wr) (he : c.sp = s.sp - BitVec.ofNat 32 16) :
    InRegions (c.rd ++ c.wr) (State.addr (c.sp + BitVec.ofNat 32 12)) 4 := by
  refine ⟨_, List.mem_append_right _ (by rw [hw]; exact List.mem_cons_self ..), ?_⟩
  rw [he, frame_addr h16 (by decide)]; exact frame_contains _ (by decide)

/-- A run of `callFwdReg` from the caller's state `s`. -/
theorem fwdReg_wp {r : Reg} {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hN : nsaa sig = 0) (hloc : (locs sig).all (Loc.ok 0) = true)
    (hl : Sig.noLists sig.params = true) (hd : armStack body ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    {s : State} (hs : (sig.contract abi pre post wa (stack + 16) leak).pre s) :
    WP isa (callFwdReg r name body) s fun G =>
      abiPreserved s G ∧ (sig.contract abi pre post wa (stack + 16) leak).post s G := by
  have hsb := cw_sp hl hs
  have hres := cw_res hN hl hs
  have hslots := cw_slots hN hl hs
  have h16 : 16 ≤ s.sp.toNat := by omega_using [hsb]
  refine WP.frame (by decide) (by show 16 ≤ s.sp.toNat; exact h16) (by decide) ?_
  refine WP.seq (WP.block ⟨_, saveArg_run r s, ?_⟩)
  refine WP.seq (WP.mono (cw_body_wp h hN hloc hl hd hpre hpost hs) fun c hc => ?_)
  obtain ⟨-, hwrc, hspc, -, hcsc, hfs, hq₀⟩ := hc
  obtain ⟨r4s, -, -, lrs⟩ := cwPush_read s h16
  have hrd : ∀ {j : Nat}, j + 4 ≤ 16 →
      c.mem.readW (State.addr (s.sp - BitVec.ofNat 32 16) + BitVec.ofNat 64 j) 32 =
        (cwPush s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 16) + BitVec.ofNat 64 j) 32 :=
    fun hj => hfs.readW (frame_contains _ hj) hslots (by decide)
  have hrd0 : c.mem.readW (State.addr (s.sp - BitVec.ofNat 32 16)) 32 =
      (cwPush s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 16)) 32 := by
    have := @hrd 0 (by decide); rwa [BitVec.add_zero] at this
  refine WP.block ⟨_, fwdRestore_run (fwdReg_in h16 hwrc hspc), ?_⟩
  -- The pop loses the frame's bytes, which lie apart from the buffers.
  intro ml ul hfl
  show abiPreserved s { popped .r4 16 (fwdRestore c) with mem := ml, unknowns := ul } ∧
    (sig.contract abi pre post wa (stack + 16) leak).post s
      { popped .r4 16 (fwdRestore c) with mem := ml, unknowns := ul }
  have f' : Frame [belowA s.sp 16] (fwdRestore c).mem ml := hfl
  have hfr : ∀ b ∈ Sig.bufs sig.params (armArgs sig s), ∀ x, b.1.Contains x 1 → ml x = c.mem x :=
    fun b hb x hx => f' x fun R hR hc => by
      simp only [List.mem_singleton] at hR; subst hR
      exact (hres b hb).sub_left (belowA_sub (by omega_using []) hsb) x hc hx
  have hgpr : ∀ q, q ≠ .r4 → q ≠ .lr → ({ popped .r4 16 (fwdRestore c) with mem := ml, unknowns := ul } : State).gpr q =
      c.gpr q := fun q h4 hlr => by
    show (popped .r4 16 (fwdRestore c)).gpr q = _
    rw [popped_gpr h4, fwdRestore, RegUpd.gpr_setReg_of_ne _ _ hlr]
  refine ⟨⟨fun q hq => ?_, ?_⟩, ?_⟩
  · -- The callee-saved registers.
    by_cases hq4 : q = .r4
    · subst hq4
      show (popped .r4 16 (fwdRestore c)).gpr .r4 = s.gpr .r4
      simp only [popped, State.setReg, ite_true]
      show (fwdRestore c).mem.readW (State.addr (fwdRestore c).sp) 32 = _
      rw [fwdRestore, RegUpd.mem_setReg, RegUpd.sp_setReg, hspc, hrd0, r4s]
    by_cases hqlr : q = .lr
    · subst hqlr
      show (popped .r4 16 (fwdRestore c)).gpr .lr = s.gpr .lr
      rw [popped_gpr (by decide), fwdRestore, RegUpd.gpr_setReg_self, hspc, frame_addr h16 (by decide),
        hrd (by decide), lrs]
    · rw [hgpr q hq4 hqlr, hcsc q hq hqlr hq4]
  · show (fwdRestore c).sp + BitVec.ofNat 32 16 = s.sp
    rw [fwdRestore, RegUpd.sp_setReg, hspc, BitVec.sub_add_cancel]
  · -- The postcondition, which reads the memory on return only within the buffers.
    rw [post_arm]
    rw [hgpr .r0 (by decide) (by decide), hgpr .r1 (by decide) (by decide)]
    exact hpostOut _ _ _ _ _ (armArgs_length sig s) (fun b hb x hx => (hfr b hb x hx).symm) hq₀

/-- Two runs of `callFwdReg` leak the same. -/
theorem fwdReg_ct {r : Reg} {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hN : nsaa sig = 0) (hloc : (locs sig).all (Loc.ok 0) = true)
    (hl : Sig.noLists sig.params = true) (hd : armStack body ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    ConstantTime isa (sig.contract abi pre post wa (stack + 16) leak).pre
      (sig.contract abi pre post wa (stack + 16) leak).pub (callFwdReg r name body) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂, ((sig.contract abi pre post wa (stack + 16) leak).pre σ₁ ∧
      (sig.contract abi pre post wa (stack + 16) leak).pre σ₂ ∧
      (sig.contract abi pre post wa (stack + 16) leak).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : (sig.contract abi pre post wa (stack + 16) leak).pre σ₁ ∧
      (sig.contract abi pre post wa (stack + 16) leak).pre σ₂ ∧
      (sig.contract abi pre post wa (stack + 16) leak).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  have hsp12 : σ₁.sp = σ₂.sp := ((pubL_arm hl).mp hp).1.1
  have hs₁ : 16 ≤ σ₁.sp.toNat := by have := cw_sp hl h₁; omega_using [this]
  have hs₂ : 16 ≤ σ₂.sp.toNat := by have := cw_sp hl h₂; omega_using [this]
  have hcov : ∀ σ : State, Covers (σ.rd ++ σ.wr) ((cwSave r σ).rd ++ (cwSave r σ).wr) ∧
      Covers σ.wr (cwSave r σ).wr := fun σ =>
    ⟨Covers.append (Covers.refl _) (Covers.of_mem fun x hx => List.mem_cons_of_mem _ hx),
      Covers.of_mem fun x hx => List.mem_cons_of_mem _ hx⟩
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  refine RelCT.frame (fun a b hab => by obtain ⟨rfl, rfl⟩ := hab; exact hsp12) ?_
  refine RelCT.mono (P := fun a b => a = cwPush σ₁ ∧ b = cwPush σ₂) ?_ (fun a b hab => ?_)
    (fun _ _ h => h)
  swap
  · obtain ⟨_, _, ⟨rfl, rfl⟩, e₁, e₂⟩ := hab
    rw [cwPush_push hs₁] at e₁
    rw [cwPush_push hs₂] at e₂
    exact ⟨(Option.some.inj e₁).symm, (Option.some.inj e₂).symm⟩
  refine RelCT.seq (R := fun a b => a = cwSave r σ₁ ∧ b = cwSave r σ₂)
    (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨_, _, _, saveArg_run r σ₁, saveArg_run r σ₂, rfl, rfl⟩
  -- The function.
  refine RelCT.seq (R := fun c₁ c₂ => AfterBody sig post r stack σ₁ c₁ ∧ AfterBody sig post r stack σ₂ c₂)
    ?_ ?_
  · refine RelCT.mono (RelCT.wp (F₁ := AfterBody sig post r stack σ₁) (F₂ := AfterBody sig post r stack σ₂)
      (RelCT.callEx h.1 h.2.1 fun a b hab => ?_) fun a b hab => ?_) (fun _ _ h => h) (fun _ _ h => h.2)
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨σ₁.rd, σ₁.wr, σ₂.rd, σ₂.wr, cw_bodyPre hN hloc hl hpre h₁, cw_bodyPre hN hloc hl hpre h₂,
        cw_bodyPub hN hloc hl r h₁ h₂ hp hleak, (hcov σ₁).1, (hcov σ₁).2, (hcov σ₂).1, (hcov σ₂).2⟩
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨cw_body_wp h hN hloc hl hd hpre hpost h₁, cw_body_wp h hN hloc hl hd hpre hpost h₂⟩
  -- `lr` is restored.
  · refine RelCT.block_of fun g₁ g₂ hg => ?_
    obtain ⟨⟨_, hw₁, e₁, _⟩, ⟨_, hw₂, e₂, _⟩⟩ := hg
    refine ⟨_, fwdRestore g₂, _, fwdRestore_run (fwdReg_in hs₁ hw₁ e₁), ?_, trivial⟩
    rw [fwdRestore_run (fwdReg_in hs₂ hw₂ e₂), e₁, e₂, hsp12]

/-- Code verified against a contract whose arguments are all in registers
is verified against it with 16 more bytes of stack when called by
`callFwdReg`, if the contract reads the memory on entry only within the
buffers (`hpre`, `hpost`, `hleak`) and the postcondition the memory on
return only within them (`hpostOut`). -/
theorem Verified.callFwdReg {r : Reg} {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hN : nsaa sig = 0) (hloc : (locs sig).all (Loc.ok 0) = true)
    (hl : Sig.noLists sig.params = true) (hd : armStack body ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 16) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    Verified target (callFwdReg r name body) (sig.contract abi pre post wa (stack + 16) leak) :=
  ⟨fun _ hs => fwdReg_wp h hN hloc hl hd hpre hpost hpostOut hs,
    fwdReg_ct h hN hloc hl hd hpre hpost hleak, hsat⟩

end

/-! ## A scratch buffer argument

The contract of a function with one more array argument (`Sig.withScratch`)
reads the memory only within its buffers if the function's contract does. -/

theorem local_withScratch {α : Type} {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat)
    {f : Curry (sig.words pb) (Mem → α)} {R : α → α → Prop}
    (h : ∀ vs m₁ m₂, vs.length = (sig.words pb).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      R (Curry.apply (sig.words pb) f vs m₁) (Curry.apply (sig.words pb) f vs m₂)) :
    ∀ vs m₁ m₂, vs.length = ((sig.withScratch nm e n).words pb).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      R (Curry.apply _ (Curry.withScratch pb nm e n sig.params f) vs m₁)
        (Curry.apply _ (Curry.withScratch pb nm e n sig.params f) vs m₂) := by
  intro vs m₁ m₂ hl hb
  rw [Sig.words_withScratch, List.length_append, List.length_singleton] at hl
  obtain ⟨vs', x, rfl⟩ : ∃ vs' x, vs = vs' ++ [x] := by
    rcases List.eq_nil_or_concat vs with h0 | ⟨L, b, rfl⟩
    · subst h0; simp at hl
    · exact ⟨L, b, List.concat_eq_append ..⟩
  have hl' : vs'.length = (sig.words pb).length := by
    rw [List.length_append, List.length_singleton] at hl; omega_using [hl]
  show R (Curry.apply _ (Curry.withScratch pb nm e n sig.params f) (vs' ++ [x]) m₁)
    (Curry.apply _ (Curry.withScratch pb nm e n sig.params f) (vs' ++ [x]) m₂)
  rw [Curry.apply_withScratch pb nm e n sig.params f vs' x hl']
  refine h vs' m₁ m₂ hl' fun b hb' => hb b ?_
  show b ∈ Sig.bufs (sig.params ++ [((nm, .array true e n) : String × Param)]) (vs' ++ [x])
  rw [Sig.bufs_append_array pb nm e n x sig.params vs' hl']
  exact List.mem_append_left _ hb'

/-- `local_withScratch`, for a precondition. -/
theorem pre_withScratch {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat)
    {pre : Curry (sig.words pb) (Mem → Prop)}
    (h : ∀ vs m₁ m₂, vs.length = (sig.words pb).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words pb) pre vs m₁ → Curry.apply (sig.words pb) pre vs m₂) :
    ∀ vs m₁ m₂, vs.length = ((sig.withScratch nm e n).words pb).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ (Curry.withScratch pb nm e n sig.params pre) vs m₁ →
        Curry.apply _ (Curry.withScratch pb nm e n sig.params pre) vs m₂ :=
  local_withScratch nm e n (R := fun P Q => P → Q) h

/-- `local_withScratch`, for a postcondition on the memory on entry. -/
theorem post_withScratch {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat) {post : sig.Post pb}
    (h : ∀ vs m₁ m₂ m' r, vs.length = (sig.words pb).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words pb) post vs m₁ m' r → Curry.apply (sig.words pb) post vs m₂ m' r) :
    ∀ vs m₁ m₂ m' r, vs.length = ((sig.withScratch nm e n).words pb).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ (Curry.withScratch pb nm e n sig.params post) vs m₁ m' r →
        Curry.apply _ (Curry.withScratch pb nm e n sig.params post) vs m₂ m' r :=
  fun vs m₁ m₂ m' r hl hb => local_withScratch nm e n
    (R := fun (P Q : Mem → BitVec (sig.retBits pb) → Prop) => ∀ m' r, P m' r → Q m' r)
    (fun vs m₁ m₂ hl hb m' r => h vs m₁ m₂ m' r hl hb) vs m₁ m₂ hl hb m' r

/-- A postcondition that reads the memory on return only within the buffers
still does, taking one more array argument. -/
theorem postOut_withScratch {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat) {post : sig.Post pb}
    (h : ∀ vs m m₁ m₂ r, vs.length = (sig.words pb).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words pb) post vs m m₁ r → Curry.apply (sig.words pb) post vs m m₂ r) :
    ∀ vs m m₁ m₂ r, vs.length = ((sig.withScratch nm e n).words pb).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ (Curry.withScratch pb nm e n sig.params post) vs m m₁ r →
        Curry.apply _ (Curry.withScratch pb nm e n sig.params post) vs m m₂ r := by
  intro vs m m₁ m₂ r hl hb
  rw [Sig.words_withScratch, List.length_append, List.length_singleton] at hl
  obtain ⟨vs', x, rfl⟩ : ∃ vs' x, vs = vs' ++ [x] := by
    rcases List.eq_nil_or_concat vs with h0 | ⟨L, b, rfl⟩
    · subst h0; simp at hl
    · exact ⟨L, b, List.concat_eq_append ..⟩
  have hl' : vs'.length = (sig.words pb).length := by
    rw [List.length_append, List.length_singleton] at hl; omega_using [hl]
  show Curry.apply _ (Curry.withScratch pb nm e n sig.params post) (vs' ++ [x]) m m₁ r →
    Curry.apply _ (Curry.withScratch pb nm e n sig.params post) (vs' ++ [x]) m m₂ r
  rw [Curry.apply_withScratch pb nm e n sig.params post vs' x hl']
  refine h vs' m m₁ m₂ r hl' fun b hb' => hb b ?_
  show b ∈ Sig.bufs (sig.params ++ [((nm, .array true e n) : String × Param)]) (vs' ++ [x])
  rw [Sig.bufs_append_array pb nm e n x sig.params vs' hl']
  exact List.mem_append_left _ hb'

end VG.Arm
