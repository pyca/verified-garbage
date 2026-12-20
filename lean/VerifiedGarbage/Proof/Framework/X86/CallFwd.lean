module

public import VerifiedGarbage.Impl.CallFwd.X86
public import VerifiedGarbage.Proof.Framework.X86.CallWipe
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Sig

/-!
# A call with the caller's arguments (x86, 32-bit)

`Verified.callFwd`: a function verified against `sig.contract` with `stack`
bytes of stack (`stackUse body ≤ stack`), whose arguments take `m` slots on
the stack, is verified against the same contract with
`stack + frameSize m + 4` bytes when called by `callFwd`, which copies its
arguments into a frame (`Impl.CallFwd.X86.callFwd`). The callee runs from
the state after the copies and the call with the permissions of its own
contract (`cwEntry`, as `callWipe`'s first function). The copies and the
return address are memory the callee's contract reads on entry, which the
caller's says nothing of, and the frame's release loses them: the
precondition, leak and postcondition must read the memory on entry only
within the buffers (`hpre`, `hleak`, `hpost`), and the postcondition the
memory on return only within them (`hpostOut`).
-/

@[expose] public section

namespace VG.X86

open VG.Impl.CallWipe.X86 (frameSize copyArgs copyArg)
open VG.Impl.CallFwd.X86 (callFwd)

/-- `callFwd`'s frame body writes `esp` only if its callee does. -/
theorem fwd_main_noSp {m : Nat} {name : String} {body : Prog isa} (hsp : NoSp body) :
    NoSp (.seq (.block (copyArgs (frameSize m) m)) (.call name body) : Prog isa) := by
  intro i hi
  simp only [instrs, List.mem_append] at hi
  rcases hi with hi | hi
  · simp only [copyArgs, copyArg, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨_, -, rfl | rfl⟩ := hi <;> rfl
  · exact hsp i hi

/-- `callFwd` writes `esp` only in its frame and its call, if its callee
does only in its frames. -/
theorem callFwd_noSp {m : Nat} {name : String} {body : Prog isa} (hsp : NoSp body) :
    NoSp (callFwd m name body) := by
  intro i hi
  simp only [callFwd, instrs, List.mem_cons, List.mem_append] at hi
  rcases hi with (rfl | hi) | hi
  · rfl
  · exact fwd_main_noSp (name := name) hsp i (by simp only [instrs, List.mem_append]; exact hi)
  · simp only [List.not_mem_nil, or_false] at hi; subst hi; rfl

/-- The stack `callFwd` and its callee use: its frame, and the callee's with
its return address. -/
theorem stackUse_callFwd {m : Nat} {name : String} {body : Prog isa} :
    stackUse (callFwd m name body) = stackUse body + 4 + frameSize m := by
  simp only [callFwd, stackUse, frameBytes, Nat.zero_max]

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- A run of `callFwd` from the caller's state `s`: it keeps what the
calling convention requires, and its postcondition is the callee's. -/
theorem fwd_wp {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hl : Sig.noLists sig.params = true) (hsp : NoSp body) (hd : stackUse body ≤ stack)
    (hB : frameSize (slots sig) < 4096)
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
    {s : State} (hs : (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pre s) :
    WP isa (callFwd (slots sig) name body) s fun G =>
      abiPreserved s G ∧ (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).post s G := by
  obtain ⟨hsb, hfit⟩ := cw_sp hl hs
  have hB' := frameSize_ge (slots sig)
  have hE := (s.gpr .esp).isLt
  have hlow := cw_low hl hs
  have hres := cw_res hl hs
  refine WP.frameAlloc (by omega_using [hB']) hB (by simp only [frameSize]; omega_using []) (by omega_using [hsb])
    (fwd_main_noSp hsp) ?_
  refine WP.seq (WP.block ⟨_, (cwW_mem hl (frameSize_bound _) hs).1, ?_⟩)
  refine WP.mono (cw_body_wp h hl hsp hd hpre hpost hs) fun c hc mm u fl => ?_
  obtain ⟨-, -, hspc, hcsc, hfs, hq⟩ := hc
  -- The `free` loses the frame's bytes, which lie apart from the buffers and
  -- the return address.
  have hF : below (s.gpr .esp) (frameSize (slots sig)) =
      ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize (slots sig)), frameSize (slots sig)⟩ := by
    simp only [below]; rw [Taint.sub_setWidth (by omega_using [hsb])]
  rw [hF] at fl
  have hfl : ∀ b ∈ Sig.bufs sig.params (stackArgs sig s), ∀ x, b.1.Contains x 1 → mm x = c.mem x :=
    fun b hb x hx => fl x fun R hR hc => by
      simp only [List.mem_singleton] at hR; subst hR
      exact hlow b (bufs_mem hb) _ _ (Nat.le_refl _) (by omega_using []) x hc hx
  show abiPreserved s { freed (frameSize (slots sig)) c with mem := mm, unknowns := u } ∧
    (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).post s
      { freed (frameSize (slots sig)) c with mem := mm, unknowns := u }
  refine ⟨⟨fun q hq => ?_, ?_⟩, ?_⟩
  · -- The callee-saved registers.
    by_cases hq' : q = .esp
    · subst hq'
      show (freed (frameSize (slots sig)) c).gpr .esp = s.gpr .esp
      rw [freed_esp, hspc, BitVec.sub_add_cancel]
    · show (freed (frameSize (slots sig)) c).gpr q = s.gpr q
      rw [freed_gpr _ _ hq']
      exact (hcsc q hq).resolve_right hq'
  · -- The return address: memory changes only within the writable buffers and below `esp`.
    show mm.readW _ 32 = _
    rw [fl.readW (r := ⟨(s.gpr .esp).setWidth 64, 4⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint_below _ (by omega_using [hsb, hE])) (by decide)]
    refine hfs.readW (r := ⟨(s.gpr .esp).setWidth 64, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨y, hy, -, rfl⟩ := mem_filter_map hr
      exact (hres y (bufs_mem hy)).1
    · simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint_below _ (by omega_using [hsb, hE])
  · -- The postcondition, which reads the memory on return only within the buffers.
    rw [post_stack]
    show Curry.apply _ post (stackArgs sig s) s.mem mm
      (((freed (frameSize (slots sig)) c).gpr .edx ++ (freed (frameSize (slots sig)) c).gpr .eax).setWidth _)
    rw [freed_gpr _ _ (by decide), freed_gpr _ _ (by decide)]
    exact hpostOut _ _ _ _ _ (stackArgs_length sig s) (fun b hb x hx => (hfl b hb x hx).symm) hq

/-- Two runs of `callFwd` leak the same. -/
theorem fwd_ct {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    ConstantTime isa (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pre
      (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pub (callFwd (slots sig) name body) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂,
      ((sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pre σ₁ ∧
      (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pre σ₂ ∧
      (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pre σ₁ ∧
      (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pre σ₂ ∧
      (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  have hsp12 : σ₁.gpr .esp = σ₂.gpr .esp := ((pubL_stack hl).mp hp).1.1
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  refine RelCT.frameAlloc (R := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => a = allocFrame (frameSize (slots sig)) σ₁ ∧
    b = allocFrame (frameSize (slots sig)) σ₂) ?_
    (fun a b hab => by obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hab; exact ⟨rfl, rfl⟩) (fun _ _ h => h)
  -- The arguments are copied.
  refine RelCT.seq (R := fun a b => a = cwW sig σ₁ ∧ b = cwW sig σ₂)
    (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨_, _, _, (cwW_mem hl (frameSize_bound _) h₁).1, by rw [(cwW_mem hl (frameSize_bound _) h₂).1, hsp12], rfl,
      rfl⟩
  -- The call.
  refine RelCT.callEx h.1 h.2.1 fun a b hab => ?_
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨c₁, w₁⟩ := cw_bodyCovers (wa := wa) hl (frameSize_bound _) h₁
  obtain ⟨c₂, w₂⟩ := cw_bodyCovers (wa := wa) hl (frameSize_bound _) h₂
  exact ⟨_, _, _, _, cw_bodyPre hl (frameSize_bound _) hpre h₁, cw_bodyPre hl (frameSize_bound _) hpre h₂,
    cw_bodyPub hl (frameSize_bound _) h₁ h₂ hp hleak,
    c₁, w₁, c₂, w₂, by rw [cwW_esp, cwW_esp, hsp12]⟩

/-- Code verified against a contract whose arguments take `slots sig` slots
on the stack is verified against it with `frameSize (slots sig) + 4` more
bytes of stack when called by `callFwd`, if the contract reads the memory on
entry only within the buffers (`hpre`, `hpost`, `hleak`) and the
postcondition the memory on return only within them (`hpostOut`). -/
theorem Verified.callFwd {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hl : Sig.noLists sig.params = true) (hsp : NoSp body) (hd : stackUse body ≤ stack)
    (hB : frameSize (slots sig) < 4096)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    Verified target (callFwd (slots sig) name body)
      (sig.contract abi pre post wa (stack + frameSize (slots sig) + 4) leak) :=
  ⟨fun _ hs => fwd_wp h hl hsp hd hB hpre hpost hpostOut hs, fwd_ct h hl hpre hleak, hsat⟩

end

end VG.X86
