module

public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
import VerifiedGarbage.Proof.Framework.X86_64.CallSp
import VerifiedGarbage.Proof.Framework.X86_64.CallWipe
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow

/-!
# A function that calls its form with a scratch buffer argument (x86-64)

`Verified.callSig`: code verified against `sig.contract` with `stack` bytes
of stack, for a function whose arguments are all in registers, is verified
against the same contract with `stack + 8` bytes when called (`Code.call`):
the call stores its return address in the 8 bytes below `rsp`, which the
contract keeps apart from the buffers, and the callee runs from there. The
precondition, postcondition and leak must read the memory on entry only
within the buffers (`hpre`, `hpost`, `hleak`), since the callee's memory on
entry holds the return address there.

`Verified.stackScratchCall`: the function without the scratch buffer argument
that allocates the buffer in a frame on the stack (`withStackScratch`) and
calls the function with it, which is emitted once, rather than running a copy
of its code in the frame (`Verified.stackScratch`): verified with 8 bytes of
stack more than that, for the return address.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.StackScratch.X86_64

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

theorem callEntry_rsp8 (s : State) : s.callEntry.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 8 :=
  State.callEntry_rsp s

/-- What the caller's contract gives of the stack. -/
theorem cs_sp (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true) {s : State}
    (hs : (sig.contract abi pre post wa (stack + 8) leak).pre s) : stack + 8 ≤ (s.gpr .rsp).toNat := by
  rw [pre_regs hk hl] at hs
  rcases hs.1 with h | h <;> omega_using [h]

/-- The buffers lie apart from the stack below `rsp` that the caller's
contract reserves. -/
theorem cs_out (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true) {s : State}
    (hs : (sig.contract abi pre post wa (stack + 8) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), ∀ (a n : Nat), n ≤ a → a ≤ stack + 8 →
      b.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 a, n⟩ := by
  rw [pre_regs hk hl] at hs
  obtain ⟨-, -, -, -, hres, -, -⟩ := hs
  have hbelow : below (s.gpr .rsp) (stack + 8) ∈
      (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + 8) : List Region) := by
    rw [stackBelow_pos _ (by omega_using [])]; simp
  intro b hb a n hn ha
  exact (Region.Disjoint.symm (hres _ hbelow b hb)).sub_right
    (Offset.sub_below _ ha (by omega_using [hn, ha]))

/-- The call writes only the 8 bytes below `rsp`. -/
theorem callEntry_frame (s : State) : Frame [below (s.gpr .rsp) 8] s.mem s.callEntry.mem := by
  rw [State.callEntry_mem]
  exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _
    (Offset.contains_below _ (a := 8) (n := 8) (by decide) (by decide) (by decide))

/-- The callee's memory on entry is the caller's in the buffers. -/
theorem cs_agree (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    {s : State} (hs : (sig.contract abi pre post wa (stack + 8) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), ∀ x, b.1.Contains x 1 → s.callEntry.mem x = s.mem x :=
  fun b hb x hx => callEntry_frame s x fun R hR hc => by
    simp only [List.mem_singleton] at hR; subst hR
    exact cs_out hk hl hs b hb (a := 8) (n := 8) (by decide) (by omega_using []) x hx hc

theorem cs_args (s : State) : regArgs sig s.callEntry = regArgs sig s :=
  regArgs_congr sig fun _ hq => State.callEntry_gpr s hq

/-- The caller's precondition gives the callee's at its entry. -/
theorem cs_pre (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract abi pre post wa (stack + 8) leak).pre s) :
    (sig.contract abi pre post wa stack leak).pre s.callEntry := by
  have hsb := cs_sp hk hl hs
  have hag := cs_agree hk hl hs
  rw [pre_regs hk hl] at hs
  obtain ⟨-, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
  have hbelow : below (s.gpr .rsp) (stack + 8) ∈
      (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + 8) : List Region) := by
    rw [stackBelow_pos _ (by omega_using [])]; simp
  refine (pre_regs hk hl).mpr ?_
  rw [cs_args, callEntry_rsp8]
  refine ⟨.inr ?_, hrd, hwr, hpw, ?_, hnw, ?_⟩
  · rw [toNat_sub_ofNat (by omega_using [hsb])]; omega_using [hsb]
  · intro x hx a ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hres _ hbelow a ha).sub_left (Offset.sub_below _ (by omega_using []) (by omega_using []))
    · rcases Nat.eq_zero_or_pos stack with h0 | h0
      · subst h0; simp [stackBelow] at hx
      · rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
        exact (hres _ hbelow a ha).sub_left (below_below _ 8 stack)
  · exact hpre _ _ _ (regArgs_length sig s hk) (fun b hb x hx => (hag b hb x hx).symm) hpr

/-- The caller's public data is the callee's at its entry. -/
theorem cs_pub (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    {s₁ s₂ : State} (h₁ : (sig.contract abi pre post wa (stack + 8) leak).pre s₁)
    (h₂ : (sig.contract abi pre post wa (stack + 8) leak).pre s₂)
    (hp : (sig.contract abi pre post wa (stack + 8) leak).pub s₁ s₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    (sig.contract abi pre post wa stack leak).pub s₁.callEntry s₂.callEntry := by
  rw [pubL_regs hk hl] at hp ⊢
  obtain ⟨⟨⟨hsp, hmx⟩, hlk⟩, hpa⟩ := hp
  rw [cs_args, cs_args, callEntry_rsp8, callEntry_rsp8, hsp]
  refine ⟨⟨⟨rfl, hmx⟩, ?_⟩, hpa⟩
  cases leak with
  | none => trivial
  | some f =>
    show Curry.apply _ f (regArgs sig s₁) s₁.callEntry.mem = Curry.apply _ f (regArgs sig s₂) s₂.callEntry.mem
    rw [hleak _ _ _ (regArgs_length sig s₁ hk) (cs_agree hk hl h₁),
      hleak _ _ _ (regArgs_length sig s₂ hk) (cs_agree hk hl h₂)]
    exact hlk

/-- Code verified against `sig.contract` with `stack` bytes of stack, for a
function whose arguments are all in registers, is verified against the same
contract with `stack + 8` bytes when called: the precondition, postcondition
and leak must read the memory on entry only within the buffers (`hpre`,
`hpost`, `hleak`), as the callee's memory on entry holds the return address
below `rsp`. -/
theorem Verified.callSig {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hst : stack + 16 < 2 ^ 64)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 8) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (.call name body) (sig.contract abi pre post wa (stack + 8) leak) := by
  refine ⟨fun s hs => ?_, ?_, hsat⟩
  · have hsb := cs_sp hk hl hs
    have hag := cs_agree hk hl hs
    have hs' := hs
    rw [pre_regs hk hl] at hs'
    obtain ⟨-, -, hwr, -, hres, -, -⟩ := hs'
    obtain ⟨t, s', he, hq⟩ := WP.call_sp_mx (n := name) (k := sig.contract abi pre post wa stack leak)
      (Q := fun s' => abiPreserved s s' ∧ (sig.contract abi pre post wa (stack + 8) leak).post s s')
      h.1 (SpSafe.of_all hsp) (by omega_using [hd, hst]) (rd := s.rd) (wr := s.wr)
      (cs_pre hk hl hpre hs) (Covers.refl _) (Covers.refl _) (by
        intro c _ _ hcs hfr _ ⟨s₂, hm, hg, hq⟩ hmx
        refine ⟨⟨hcs, ?_, hmx⟩, ?_⟩
        · -- The return address: apart from the writable buffers and the stack below `rsp`.
          refine hfr.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun x hx => ?_) (by decide)
          rcases List.mem_append.mp hx with hx | hx
          · rw [hwr] at hx
            obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hx
            exact hres _ (List.mem_cons_self ..) a (List.mem_filter.mp ha').1
          · simp only [List.mem_singleton] at hx; subst hx
            exact Offset.base_disjoint_below _ (by omega_using [hd, hst])
        · -- The postcondition, which reads the memory on entry only within the buffers.
          rw [post_regs hk] at hq ⊢
          rw [show s.callEntry.withRegions s.rd s.wr = s.callEntry from rfl, cs_args, hm,
            hg .rax (by decide)] at hq
          exact hpost _ _ _ _ _ (regArgs_length sig s hk) hag hq)
    exact ⟨t, s', he, hq⟩
  · refine RelCT.constantTime (Q := fun _ _ => True) (RelCT.callEx h.1 h.2.1 fun s₁ s₂ hp => ?_)
    obtain ⟨h₁, h₂, hp⟩ := hp
    have hsp12 : s₁.gpr .rsp = s₂.gpr .rsp := ((pubL_regs hk hl).mp hp).1.1.1
    exact ⟨s₁.rd, s₁.wr, s₂.rd, s₂.wr, cs_pre hk hl hpre h₁, cs_pre hk hl hpre h₂,
      cs_pub hk hl h₁ h₂ hp hleak, Covers.refl _, Covers.refl _, Covers.refl _, Covers.refl _, hsp12⟩

end

/-! ## In a frame of its own -/

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool} {stack bytes : Nat}

/-- Values for the parameters followed by one more: those for the others, and
one for it. -/
theorem split_last {L : Nat} (vs : List (BitVec 64)) (h : vs.length = L + 1) :
    ∃ vs' x, vs = vs' ++ [x] ∧ vs'.length = L := by
  have hne : vs ≠ [] := fun h' => by subst h'; simp at h
  refine ⟨vs.dropLast, vs.getLast hne, (List.dropLast_concat_getLast hne).symm, ?_⟩
  rw [List.length_dropLast, h]; rfl

theorem words_withScratch_length :
    ((sig.withScratch nm e n).words abi.ptrBits).length = (sig.words abi.ptrBits).length + 1 := by
  rw [Sig.words_withScratch, List.length_append]; rfl

/-- A precondition that reads the memory only within the buffers does so with
the scratch buffer too. -/
theorem pre_withScratch_local
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂) :
    ∀ vs m₁ m₂, vs.length = ((sig.withScratch nm e n).words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((sig.withScratch nm e n).words abi.ptrBits)
        (Curry.withScratch abi.ptrBits nm e n sig.params pre) vs m₁ →
      Curry.apply ((sig.withScratch nm e n).words abi.ptrBits)
        (Curry.withScratch abi.ptrBits nm e n sig.params pre) vs m₂ := by
  intro vs m₁ m₂ hlen hag hp
  obtain ⟨vs', x, rfl, hl'⟩ := split_last vs (hlen.trans words_withScratch_length)
  have hb := Sig.bufs_append_array abi.ptrBits nm e n x sig.params vs' hl'
  have e₁ := congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params pre vs' x hl') m₁
  have e₂ := congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params pre vs' x hl') m₂
  refine e₂ ▸ hpre vs' m₁ m₂ hl' (fun b hb' a ha => hag b ?_ a ha) (e₁ ▸ hp)
  show b ∈ Sig.bufs (sig.params ++ [(nm, .array true e n)]) (vs' ++ [x])
  rw [hb]; exact List.mem_append_left _ hb'

/-- A postcondition that reads the memory on entry only within the buffers
does so with the scratch buffer too. -/
theorem post_withScratch_local
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x) :
    ∀ vs m₁ m₂ m' r, vs.length = ((sig.withScratch nm e n).words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((sig.withScratch nm e n).words abi.ptrBits)
        (Curry.withScratch abi.ptrBits nm e n sig.params post) vs m₁ m' r →
      Curry.apply ((sig.withScratch nm e n).words abi.ptrBits)
        (Curry.withScratch abi.ptrBits nm e n sig.params post) vs m₂ m' r := by
  intro vs m₁ m₂ m' r hlen hag hp
  obtain ⟨vs', x, rfl, hl'⟩ := split_last vs (hlen.trans words_withScratch_length)
  have hb := Sig.bufs_append_array abi.ptrBits nm e n x sig.params vs' hl'
  have e₁ := congrFun (congrFun (congrFun
    (Curry.apply_withScratch abi.ptrBits nm e n sig.params post vs' x hl') m₁) m') r
  have e₂ := congrFun (congrFun (congrFun
    (Curry.apply_withScratch abi.ptrBits nm e n sig.params post vs' x hl') m₂) m') r
  refine e₂ ▸ hpost vs' m₁ m₂ m' r hl' (fun b hb' a ha => hag b ?_ a ha) (e₁ ▸ hp)
  show b ∈ Sig.bufs (sig.params ++ [(nm, .array true e n)]) (vs' ++ [x])
  rw [hb]; exact List.mem_append_left _ hb'

/-- Code verified for a function whose last argument, in a register, is a
scratch buffer of `n` elements `e`, with `stack` bytes of stack, is verified
for the function without it that allocates the buffer in a frame of `bytes`
bytes on the stack and calls the code there (`withStackScratch` of a call),
with `stack + 8 + bytes` bytes: as `Verified.stackScratchPre`, and the
precondition and postcondition must read the memory on entry only within the
buffers (`hpre`, `hpost`), as the code's memory on entry holds the return
address of the call. -/
theorem Verified.stackScratchCall {name : String} {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack))
    (hk : (sig.words abi.ptrBits).length < 6)
    (hb : 0 < bytes ∧ bytes < 4096 ∧ bytes % 8 = 0 ∧ 8 + n * e.size ≤ bytes)
    (hst : stack + 8 + bytes + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 8 + bytes)).pre s)
    (hl : Sig.noLists sig.params = true := by decide) :
    Verified target (withStackScratch bytes (argRegs.getD (sig.words abi.ptrBits).length .rax) (.call name c))
      (sig.contract abi pre post wa (stack + 8 + bytes)) := by
  have hk' : ((sig.withScratch nm e n).words abi.ptrBits).length ≤ 6 := by
    rw [words_withScratch_length]; omega_using [hk]
  have hc : Verified target (.call name c) (Sig.scratchContract abi sig nm e n pre post wa (stack + 8)) :=
    Verified.callSig h hk' (Sig.noLists_withScratch nm e n hl) hsp hd (by omega_using [hst, hb.1])
      (pre_withScratch_local hpre) (post_withScratch_local hpost)
      (let ⟨s, hs⟩ := hsat; ⟨_, narrow_pre (stack := stack + 8) hk hb hst hs hl⟩)
  exact Verified.stackScratch hc hk hb hst (by simpa only [Code.all] using hsp)
    (by simp only [Code.x86_64Depth]; omega_using [hd]) hpostOut hsat hl


/-- `Verified.stackScratchCall`, zeroing the first `words` quadwords of the
buffer after the call (`withStackScratchWiped` of a call), as
`Verified.stackScratchWiped`. -/
theorem Verified.stackScratchWipedCall {name : String} {c : Prog isa} {words : Nat}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack))
    (hk : (sig.words abi.ptrBits).length < 6)
    (hb : 0 < bytes ∧ bytes < 4096 ∧ bytes % 8 = 0 ∧ 8 + n * e.size ≤ bytes)
    (hst : stack + 8 + bytes + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hw : 8 * words ≤ n * e.size)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 8 + bytes)).pre s)
    (hl : Sig.noLists sig.params = true := by decide) :
    Verified target
      (withStackScratchWiped bytes (argRegs.getD (sig.words abi.ptrBits).length .rax) words (.call name c))
      (sig.contract abi pre post wa (stack + 8 + bytes)) := by
  have hk' : ((sig.withScratch nm e n).words abi.ptrBits).length ≤ 6 := by
    rw [words_withScratch_length]; omega_using [hk]
  have hc : Verified target (.call name c) (Sig.scratchContract abi sig nm e n pre post wa (stack + 8)) :=
    Verified.callSig h hk' (Sig.noLists_withScratch nm e n hl) hsp hd (by omega_using [hst, hb.1])
      (pre_withScratch_local hpre) (post_withScratch_local hpost)
      (let ⟨s, hs⟩ := hsat; ⟨_, narrow_pre (stack := stack + 8) hk hb hst hs hl⟩)
  exact Verified.stackScratchWiped hc hk hb hst (by simpa only [Code.all] using hsp)
    (by simp only [Code.x86_64Depth]; omega_using [hd]) hw hpostOut hsat hl

end

/-- `withStackScratch` of a call writes `rsp` only in its frame if the code
called does. -/
theorem withStackScratchCall_spSafe {bytes : Nat} {r : Reg} {name : String} {c : Prog isa} (hr : r ≠ .rsp)
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (withStackScratch bytes r (.call name c)).all (fun i => !isa.writesSp i) = true :=
  withStackScratch_spSafe hr (by simpa only [Code.all] using h)

end VG.X86_64
