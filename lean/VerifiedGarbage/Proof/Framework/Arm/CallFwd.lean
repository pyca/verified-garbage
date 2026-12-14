module

public import VerifiedGarbage.Impl.CallFwd.Arm
public import VerifiedGarbage.Proof.Framework.Arm.CallWipeStack
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Frame

/-!
# A call with the caller's arguments (ARMv7)

`Verified.callFwd`: a function verified against `sig.contract` with `stack`
bytes of stack, whose arguments take `r0`–`r3` and `k` words of stack, is
verified against the same contract with `stack + 16 + allocSize k` bytes when
called by `callFwd` (`Impl.CallFwd.Arm.callFwd`), whose frames are
`callWipeStack`'s: the callee runs as `callWipeStack`'s first function does
(`cws_body_wp`), and `ldr lr, [sp, #12]` and the pop restore the return
address and `r4`. The copy and the frames are memory the callee's contract
reads on entry, which the caller's says nothing of, and the frames' release
loses them: the precondition, leak and postcondition must read the memory on
entry only within the buffers (`hpre`, `hleak`, `hpost`), and the
postcondition the memory on return only within them (`hpostOut`).
-/

@[expose] public section

namespace VG.Arm

open VG.Impl.CallWipe.Arm VG.Impl.CallWipe.ArmStack VG.Impl.StackScratch.Arm VG.Arm.FrameStack
open VG.Impl.CallFwd.Arm (callFwd)

/-- The state after `ldr lr, [sp, #12]`. -/
def fwdRestore (c : State) : State := c.setReg .lr (c.mem.readW (State.addr (c.sp + BitVec.ofNat 32 12)) 32)

theorem fwdRestore_run {c : State} (hin : InRegions (c.rd ++ c.wr) (State.addr (c.sp + BitVec.ofNat 32 12)) 4) :
    execBlock isa [.ldrSp .lr 12] c = some (fwdRestore c, [.addr (State.addr (c.sp + BitVec.ofNat 32 12))]) := by
  simp only [execBlock, isa, exec, Option.map_some, addrs, List.map_nil, show (12 : Nat) < 4096 by decide,
    ite_true, State.load32, hin, List.map_cons, List.nil_append, List.cons_append]
  rfl

/-- The stack `callFwd` and its callee use: its frames, and the callee's. -/
theorem armStack_callFwd {k : Nat} {name : String} {body : Prog isa} :
    armStack (callFwd k name body) = armStack body + allocSize k + 16 := by
  simp only [callFwd, armStack, Nat.zero_max, Nat.max_zero, List.length_cons, List.length_nil]

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- A run of `callFwd` from the caller's state `s`. -/
theorem fwd_wp {name : String} {body : Prog isa} {k : Nat}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hN : nsaa sig = 4 * k) (hloc : (locs sig).all (Loc.ok (4 * k)) = true)
    (hl : Sig.noLists sig.params = true) (hk : CwsFits k) (hd : armStack body ≤ stack)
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
    {s : State} (hs : (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pre s) :
    WP isa (callFwd k name body) s fun G =>
      abiPreserved s G ∧ (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).post s G := by
  obtain ⟨hsb, -⟩ := cws_sp (by omega_using []) hl hs
  have hres := cws_res (by omega_using []) hl hs
  have hresW := cws_resW (by omega_using []) hl hs
  have hslots := cws_slots (st := stack + allocSize k) hsb (by omega_using []) hresW
  have h16 : 16 ≤ s.sp.toNat := by omega_using [hsb]
  refine WP.frame (by decide) (by show 16 ≤ s.sp.toNat; exact h16) (by decide) ?_
  refine WP.seq (WP.mono (cws_body_wp (off := 0) h hN hloc hl hk (by omega_using [hk.1]) hd hpre hpost hs rfl)
    fun c hc => ?_)
  obtain ⟨-, hwrc, hspc, -, hcsc, hfs, m₀, hm₀, hq₀⟩ := hc
  obtain ⟨r4s, -, -, lrs⟩ := cwPush_read s h16
  have hrd : ∀ {j : Nat}, j + 4 ≤ 16 →
      c.mem.readW (State.addr (s.sp - BitVec.ofNat 32 16) + BitVec.ofNat 64 j) 32 =
        (cwPush s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 16) + BitVec.ofNat 64 j) 32 :=
    fun hj => hfs.readW (frame_contains _ hj) hslots (by decide)
  have hrd0 : c.mem.readW (State.addr (s.sp - BitVec.ofNat 32 16)) 32 =
      (cwPush s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 16)) 32 := by
    have := @hrd 0 (by decide); rwa [BitVec.add_zero] at this
  have hin : InRegions (c.rd ++ c.wr) (State.addr (c.sp + BitVec.ofNat 32 12)) 4 := by
    refine ⟨_, List.mem_append_right _ (by rw [hwrc]; exact List.mem_cons_self ..), ?_⟩
    rw [hspc, frame_addr h16 (by decide)]; exact frame_contains _ (by decide)
  refine WP.block ⟨_, fwdRestore_run hin, ?_⟩
  -- The pop loses the frame's bytes, which lie apart from the buffers.
  intro ml ul hfl
  show abiPreserved s { popped .r4 16 (fwdRestore c) with mem := ml, unknowns := ul } ∧
    (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).post s
      { popped .r4 16 (fwdRestore c) with mem := ml, unknowns := ul }
  have f' : Frame [belowA s.sp 16] (fwdRestore c).mem ml := hfl
  have hfr : ∀ b ∈ Sig.bufs sig.params (armArgs sig s), ∀ x, b.1.Contains x 1 → ml x = c.mem x :=
    fun b hb x hx => f' x fun R hR hc => by
      simp only [List.mem_singleton] at hR; subst hR
      exact (hres b (List.mem_append_left _ hb)).sub_left (belowA_sub (by omega_using []) hsb) x hc hx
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
    have hbelow : ∀ b ∈ Sig.bufs sig.params (armArgs sig s), ∀ x, b.1.Contains x 1 →
        (belowA (s.sp - BitVec.ofNat 32 16) (stack + allocSize k)).Contains x 1 → False :=
      fun b hb x hx hc => hres b (List.mem_append_left _ hb) x (belowA_inner (by omega_using []) hsb x hc) hx
    refine hpostOut _ _ _ _ _ (armArgs_length sig s) (fun b hb x hx => ?_) hq₀
    refine ((hfr b hb x hx).trans (hm₀ x fun R hR hc => ?_)).symm
    simp only [List.mem_singleton] at hR; subst hR
    exact hbelow b hb x hx hc

/-- Two runs of `callFwd` leak the same. -/
theorem fwd_ct {name : String} {body : Prog isa} {k : Nat}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hN : nsaa sig = 4 * k) (hloc : (locs sig).all (Loc.ok (4 * k)) = true)
    (hl : Sig.noLists sig.params = true) (hk : CwsFits k) (hd : armStack body ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    ConstantTime isa (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pre
      (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pub (callFwd k name body) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂,
      ((sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pre σ₁ ∧
      (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pre σ₂ ∧
      (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pre σ₁ ∧
      (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pre σ₂ ∧
      (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  have hsp12 : σ₁.sp = σ₂.sp := ((pubL_arm hl).mp hp).1.1
  obtain ⟨hs₁, -⟩ := cws_sp (by omega_using []) hl h₁
  obtain ⟨hs₂, -⟩ := cws_sp (by omega_using []) hl h₂
  have hs₁' : 16 ≤ σ₁.sp.toNat := by omega_using [hs₁]
  have hs₂' : 16 ≤ σ₂.sp.toNat := by omega_using [hs₂]
  have hoff : 0 + 4 ≤ 4 * k := by omega_using [hk.1]
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  refine RelCT.frame (fun a b hab => by obtain ⟨rfl, rfl⟩ := hab; exact hsp12) ?_
  refine RelCT.mono (P := fun a b => a = cwPush σ₁ ∧ b = cwPush σ₂) ?_ (fun a b hab => ?_)
    (fun _ _ h => h)
  swap
  · obtain ⟨_, _, ⟨rfl, rfl⟩, e₁, e₂⟩ := hab
    rw [cwPush_push hs₁'] at e₁
    rw [cwPush_push hs₂'] at e₂
    exact ⟨(Option.some.inj e₁).symm, (Option.some.inj e₂).symm⟩
  -- The inner frame: the copy and the function.
  refine RelCT.seq (R := fun c₁ c₂ =>
      AfterBodyS sig post ((cwsV k 0 σ₁).gpr .r4) (stack + allocSize k) σ₁ c₁ ∧
      AfterBodyS sig post ((cwsV k 0 σ₂).gpr .r4) (stack + allocSize k) σ₂ c₂) ?_ ?_
  · refine RelCT.mono (RelCT.wp
      (F₁ := AfterBodyS sig post ((cwsV k 0 σ₁).gpr .r4) (stack + allocSize k) σ₁)
      (F₂ := AfterBodyS sig post ((cwsV k 0 σ₂).gpr .r4) (stack + allocSize k) σ₂)
      (RelCT.allocFrame ?_) fun a b hab => ?_) (fun _ _ h => h) (fun _ _ h => h.2)
    · refine RelCT.mono (P := fun a b => a = cwsU (allocSize k) σ₁ ∧ b = cwsU (allocSize k) σ₂) ?_
        (fun a b hab => by obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hab; exact ⟨rfl, rfl⟩) (fun _ _ h => h)
      refine RelCT.seq (R := fun a b => a = cwsV k 0 σ₁ ∧ b = cwsV k 0 σ₂)
        (RelCT.block_of fun a b hab => ?_) ?_
      · obtain ⟨rfl, rfl⟩ := hab
        refine ⟨_, _, _, copyArgs_run hk hoff (by omega_using [hs₁]) (cws_src hN hk.1 hl h₁), ?_, rfl, rfl⟩
        rw [copyArgs_run hk hoff (by omega_using [hs₂]) (cws_src hN hk.1 hl h₂), cwsU_sp, cwsU_sp, hsp12]
      · refine RelCT.callEx h.1 h.2.1 fun a b hab => ?_
        obtain ⟨rfl, rfl⟩ := hab
        obtain ⟨c₁, w₁⟩ := cws_bodyCovers (off := 0) hN hk hl h₁
        obtain ⟨c₂, w₂⟩ := cws_bodyCovers (off := 0) hN hk hl h₂
        exact ⟨_, _, _, _, cws_bodyPre hN hk hloc hl hpre h₁, cws_bodyPre hN hk hloc hl hpre h₂,
          cws_bodyPub hN hk hloc hl h₁ h₂ hp hleak, c₁, w₁, c₂, w₂⟩
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨cws_body_wp h hN hloc hl hk hoff hd hpre hpost h₁ rfl,
        cws_body_wp h hN hloc hl hk hoff hd hpre hpost h₂ rfl⟩
  -- `lr` is restored.
  · refine RelCT.block_of fun g₁ g₂ hg => ?_
    obtain ⟨⟨_, hw₁, e₁, _⟩, ⟨_, hw₂, e₂, _⟩⟩ := hg
    have hin : ∀ g σ : State, 16 ≤ σ.sp.toNat →
        g.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 16), 16⟩ :: σ.wr → g.sp = σ.sp - BitVec.ofNat 32 16 →
        InRegions (g.rd ++ g.wr) (State.addr (g.sp + BitVec.ofNat 32 12)) 4 := by
      intro g σ h16 hw he
      refine ⟨_, List.mem_append_right _ (by rw [hw]; exact List.mem_cons_self ..), ?_⟩
      rw [he, frame_addr h16 (by decide)]; exact frame_contains _ (by decide)
    refine ⟨_, fwdRestore g₂, _, fwdRestore_run (hin g₁ σ₁ hs₁' hw₁ e₁), ?_, trivial⟩
    rw [fwdRestore_run (hin g₂ σ₂ hs₂' hw₂ e₂), e₁, e₂, hsp12]

/-- Code verified against a contract whose arguments take `r0`–`r3` and `k`
words of stack is verified against it with `16 + allocSize k` more bytes of
stack when called by `callFwd`, if the contract reads the memory on entry
only within the buffers (`hpre`, `hpost`, `hleak`) and the postcondition the
memory on return only within them (`hpostOut`). -/
theorem Verified.callFwd {name : String} {body : Prog isa} {k : Nat}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hN : nsaa sig = 4 * k) (hloc : (locs sig).all (Loc.ok (4 * k)) = true)
    (hl : Sig.noLists sig.params = true) (hk : CwsFits k) (hd : armStack body ≤ stack)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 16 + allocSize k) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    Verified target (callFwd k name body) (sig.contract abi pre post wa (stack + 16 + allocSize k) leak) :=
  ⟨fun _ hs => fwd_wp h hN hloc hl hk hd hpre hpost hpostOut hs,
    fwd_ct h hN hloc hl hk hd hpre hpost hleak, hsat⟩

end

end VG.Arm
