module

public import VerifiedGarbage.Impl.CallLr.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.CallWipe
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.Offset

/-!
# A call in a frame that keeps the link register (PPC64LE)

`Verified.callLr`: a function verified against `sig.contract` with `stack`
bytes of stack, whose arguments are all in registers, is verified against the
same contract with `stack + 48` bytes when called by `callLr`, which keeps
the link register in `r0` and a frame of 48 bytes
(`Impl.CallLr.PPC64LE.callLr`). The callee runs from the state after `mflr`,
the push and the call, with the permissions of its own contract, its
caller's (`lrEntry`). The frame is memory the callee's contract reads on
entry, which the caller's says nothing of, and the pop loses it: the
precondition, leak and postcondition must read the memory on entry only
within the buffers (`hpre`, `hleak`, `hpost`), and the postcondition the
memory on return only within them (`hpostOut`).
-/

@[expose] public section

namespace VG.PPC64LE

open VG.Impl.CallLr.PPC64LE (callLr)

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- The state the callee runs from, with the permissions of its contract. -/
def lrEntry (s : State) : State := (cwPush s).callEntry.withRegions s.rd s.wr

theorem lrEntry_gpr (s : State) {q : Reg} (h0 : q ≠ .r0) (h11 : q ≠ .r11) (h12 : q ≠ .r12) :
    (lrEntry s).gpr q = s.gpr q := by
  have hl : q ∉ linkRegs := by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h11, h12⟩
  rw [lrEntry, State.withRegions_gpr, State.callEntry_gpr _ hl, cwPush_gpr s h0]

theorem lrEntry_sp (s : State) : (lrEntry s).sp = s.sp - 48 := rfl
theorem lrEntry_mem (s : State) : (lrEntry s).mem = (cwPush s).mem := rfl

theorem lrEntry_regArgs (sig : Sig) (s : State) : regArgs sig (lrEntry s) = regArgs sig s :=
  regArgs_congr sig fun _ h0 h11 h12 _ => lrEntry_gpr s h0 h11 h12

/-- What `mflr` and the push write: the frame's back chain and the link
register. -/
theorem cwPush_frame (s : State) {n : Nat} (hn : n + 48 < 2 ^ 64) :
    Frame [below s.sp (n + 48)] s.mem (cwPush s).mem := by
  have c₀ := below_contains s.sp n 0 hn (by decide)
  rw [BitVec.add_zero] at c₀
  rw [cwPush_mem]
  exact Frame.write (Frame.write (Frame.refl _ _) (List.mem_singleton_self _) _ c₀)
    (List.mem_singleton_self _) _ (below_contains s.sp n 32 hn (by decide))

/-- The entry's memory is the caller's in the buffers. -/
theorem lr_agree (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hst : stack + 48 < 2 ^ 64) {s : State}
    (hs : (sig.contract abi pre post wa (stack + 48) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), ∀ x, b.1.Contains x 1 → (lrEntry s).mem x = s.mem x :=
  fun b hb x hx => cwPush_frame s hst x fun R hR hc => by
    simp only [List.mem_singleton] at hR; subst hR
    exact cw_res hk hl hs b hb x hc hx

/-- The caller's precondition gives the callee's at its entry. -/
theorem lr_bodyPre (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hst : stack + 48 < 2 ^ 64)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract abi pre post wa (stack + 48) leak).pre s) :
    (sig.contract abi pre post wa stack leak).pre (lrEntry s) := by
  have hsb := cw_sp hk hl hs
  have hag := lr_agree hk hl hst hs
  have hres := cw_res hk hl hs
  rw [pre_regs hk hl] at hs
  obtain ⟨-, hrd, hwr, hpw, -, hnw, hpr⟩ := hs
  refine (pre_regs hk hl).mpr ?_
  rw [lrEntry_regArgs, lrEntry_sp]
  refine ⟨.inr ?_, hrd, hwr, hpw, fun x hx a ha => ?_, hnw, ?_⟩
  · show stack ≤ (s.sp - BitVec.ofNat 64 48).toNat
    rw [toNat_sub_ofNat' (by omega_using [hsb])]; omega_using [hsb]
  · rcases Nat.eq_zero_or_pos stack with h0 | h0
    · subst h0; simp [stackBelow] at hx
    · rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
      exact (hres a ha).sub_left (below_body s.sp stack)
  · exact hpre _ _ _ (regArgs_length sig s hk) (fun b hb x hx => (hag b hb x hx).symm) hpr

/-- The caller's public data is the callee's at its entry. -/
theorem lr_bodyPub (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hst : stack + 48 < 2 ^ 64) {s₁ s₂ : State}
    (h₁ : (sig.contract abi pre post wa (stack + 48) leak).pre s₁)
    (h₂ : (sig.contract abi pre post wa (stack + 48) leak).pre s₂)
    (hp : (sig.contract abi pre post wa (stack + 48) leak).pub s₁ s₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    (sig.contract abi pre post wa stack leak).pub (lrEntry s₁) (lrEntry s₂) := by
  rw [pub_regsL hk hl] at hp ⊢
  obtain ⟨⟨hsp, hlk⟩, hpa⟩ := hp
  rw [lrEntry_regArgs, lrEntry_regArgs, lrEntry_sp, lrEntry_sp, hsp]
  refine ⟨⟨rfl, ?_⟩, hpa⟩
  cases leak with
  | none => trivial
  | some f =>
    show Curry.apply _ f (regArgs sig s₁) (lrEntry s₁).mem = Curry.apply _ f (regArgs sig s₂) (lrEntry s₂).mem
    rw [hleak _ _ _ (regArgs_length sig s₁ hk) (lr_agree hk hl hst h₁),
      hleak _ _ _ (regArgs_length sig s₂ hk) (lr_agree hk hl hst h₂)]
    exact hlk

theorem lr_covers (s : State) :
    Covers (s.rd ++ s.wr) ((cwPush s).rd ++ (cwPush s).wr) ∧ Covers s.wr (cwPush s).wr :=
  ⟨Covers.append (Covers.refl _) (Covers.of_mem fun _ hx => List.mem_cons_of_mem _ hx),
    Covers.of_mem fun _ hx => List.mem_cons_of_mem _ hx⟩

/-- A run of `callLr`: `mflr`, the callee's run in the frame, the pop and
`mtlr`. -/
theorem lr_wp {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hd : sdepth body ≤ stack) (hst : stack + 48 < 2 ^ 64)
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
    {s : State} (hs : (sig.contract abi pre post wa (stack + 48) leak).pre s) :
    WP isa (callLr name body) s fun G =>
      abiPreserved s G ∧ (sig.contract abi pre post wa (stack + 48) leak).post s G := by
  have hsb := cw_sp hk hl hs
  have hres := cw_res hk hl hs
  have hslots := cw_slots hk hl hst hs
  have hag := lr_agree hk hl hst hs
  refine WP.seq (WP.block ⟨_, mflr_run s, ?_⟩)
  refine WP.seq (WP.frame (show 48 ≤ s.sp.toNat by omega_using [hsb]) ?_)
  refine WP.callAny (k := sig.contract abi pre post wa stack leak) h.1 (rd := s.rd) (wr := s.wr)
    (lr_bodyPre hk hl hst hpre hs) (lr_covers s).1 (lr_covers s).2 (fun c hrd hwr hsp hfr hcs hq => ?_)
    (by omega_using [hd, hst])
  have hfs : Frame (s.wr ++ [below (s.sp - 48) stack]) (cwPush s).mem c.mem :=
    Frame.below_mono hfr hd (by omega_using [hst])
  have hlr : c.mem.read (s.sp - 48 + 32) 8 = s.lr := by
    rw [hfs.read (r := ⟨s.sp - 48 + 32, 16⟩) (Region.contains_self' (by decide)) hslots (by decide), cwPush_mem]
    exact read_write_self _ _ _
  intro m u f
  refine WP.block ⟨_, mtlr_run _, ?_⟩
  have hsp' : c.sp = s.sp - 48 := hsp
  have e3 : ∀ q, q ≠ .r0 → ({ popped .r0 c with mem := m, unknowns := u } : State).gpr q = c.gpr q :=
    fun q hq => RegUpd.gpr_write_of_ne _ _ hq
  refine ⟨⟨fun q hq => ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨h0, -, -, -, -⟩ := preserved_ne q hq
    show ({ popped .r0 c with mem := m, unknowns := u } : State).gpr q = s.gpr q
    rw [e3 q h0, hcs q hq, cwPush_gpr s h0]
  · show c.sp + 48 = s.sp
    rw [hsp']; exact BitVec.sub_add_cancel _ _
  · show (c.write .r0 (c.mem.read (c.sp + 32) 8)).gpr .r0 = s.lr
    rw [RegUpd.gpr_write_self, hsp', hlr]
  · rw [post_regs hk] at hq ⊢
    rw [show (cwPush s).callEntry.withRegions s.rd s.wr = lrEntry s from rfl, lrEntry_regArgs, lrEntry_mem,
      State.withRegions_mem, State.withRegions_gpr] at hq
    have h₁ := hpost _ _ _ _ _ (regArgs_length sig s hk) (fun b hb x hx => hag b hb x hx) hq
    show Curry.apply _ post (regArgs sig s) s.mem m
      (((({ popped .r0 c with mem := m, unknowns := u } : State)).gpr .r3).setWidth _)
    rw [e3 .r3 (by decide)]
    refine hpostOut _ _ _ _ _ (regArgs_length sig s hk) (fun b hb x hx => ?_) h₁
    refine (f x fun R hR hc => ?_).symm
    simp only [List.mem_singleton] at hR; subst hR
    have hsub : Region.Sub ⟨s.sp - 48, 48⟩ (below s.sp (stack + 48)) :=
      Offset.sub_below s.sp (a := 48) (by omega_using []) (by omega_using [])
    exact hres b hb x (hsub x hc) hx

/-- Two runs of `callLr` leak the same. -/
theorem lr_ct {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hst : stack + 48 < 2 ^ 64)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    ConstantTime isa (sig.contract abi pre post wa (stack + 48) leak).pre
      (sig.contract abi pre post wa (stack + 48) leak).pub (callLr name body) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂, ((sig.contract abi pre post wa (stack + 48) leak).pre σ₁ ∧
      (sig.contract abi pre post wa (stack + 48) leak).pre σ₂ ∧
      (sig.contract abi pre post wa (stack + 48) leak).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : (sig.contract abi pre post wa (stack + 48) leak).pre σ₁ ∧
      (sig.contract abi pre post wa (stack + 48) leak).pre σ₂ ∧
      (sig.contract abi pre post wa (stack + 48) leak).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  have hsp12 : σ₁.sp = σ₂.sp := ((pub_regsL hk hl).mp hp).1.1
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  -- `mflr r0`.
  refine RelCT.seq (R := fun a b => a = σ₁.write .r0 σ₁.lr ∧ b = σ₂.write .r0 σ₂.lr)
    (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨_, _, _, mflr_run a, mflr_run b, rfl, rfl⟩
  -- The frame, then `mtlr r0`.
  refine RelCT.seq (R := fun _ _ => True) ?_
    (RelCT.block_of fun a b _ => ⟨_, _, _, mtlr_run a, mtlr_run b, trivial⟩)
  refine RelCT.mono (RelCT.frame (R := fun _ _ => True) (fun a b hab => by
    obtain ⟨rfl, rfl⟩ := hab; exact hsp12) ?_) (fun _ _ h => h) (fun _ _ _ => trivial)
  refine RelCT.mono (P := fun a b => a = cwPush σ₁ ∧ b = cwPush σ₂) ?_
    (fun a b hab => by obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hab; exact ⟨rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.callEx h.1 h.2.1 fun a b hab => ?_
  obtain ⟨rfl, rfl⟩ := hab
  exact ⟨σ₁.rd, σ₁.wr, σ₂.rd, σ₂.wr, lr_bodyPre hk hl hst hpre h₁, lr_bodyPre hk hl hst hpre h₂,
    lr_bodyPub hk hl hst h₁ h₂ hp hleak, (lr_covers σ₁).1, (lr_covers σ₁).2, (lr_covers σ₂).1,
    (lr_covers σ₂).2⟩

/-- Code verified against a contract whose arguments are all in registers is
verified against it with 48 more bytes of stack when called by `callLr`, if
the contract reads the memory on entry only within the buffers (`hpre`,
`hpost`, `hleak`) and the postcondition the memory on return only within
them (`hpostOut`). -/
theorem Verified.callLr {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hd : sdepth body ≤ stack) (hst : stack + 48 < 2 ^ 64)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 48) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    Verified target (callLr name body) (sig.contract abi pre post wa (stack + 48) leak) :=
  ⟨fun _ hs => lr_wp h hk hl hd hst hpre hpost hpostOut hs, lr_ct h hk hl hst hpre hleak, hsat⟩

/-- The stack `callLr` and its callee use: its frame, and the callee's. -/
theorem sdepth_callLr {name : String} {body : Prog isa} : sdepth (callLr name body) = 48 + sdepth body := by
  simp only [callLr, sdepth, Instr.frameBytes, Nat.zero_max, Nat.max_zero]

end

end VG.PPC64LE
