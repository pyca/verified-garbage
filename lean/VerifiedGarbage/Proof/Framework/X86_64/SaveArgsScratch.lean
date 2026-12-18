module

public import VerifiedGarbage.Proof.Framework.X86_64.SaveArgs
public import VerifiedGarbage.Impl.Save.X86_64ArgScratch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Frame

/-!
# Saving `rbp` around a scratch frame with stack arguments (x86-64)

`Verified.saveArgScratchL`: code verified for a function whose last argument
is a scratch buffer passed on the stack (`Sig.scratchContract`, as for
`Verified.stackArgScratchL`) runs as a function without that argument in
`withSaveArgScratch bytes`: a frame that saves `rbp`, and below it one frame
of `bytes` bytes that holds a copy of the stack arguments and the buffer
(`Impl/Save/X86_64ArgScratch.lean`). It takes `bytes + 8` bytes more of
stack, as `withStackArgScratch (bytes + 8)` does, and the code runs from the
same state as there (`narrowS sig e n (bytes + 8)`): the frame's top 8 bytes,
which the buffer does not reach (`16 + 8 * nStack sig + n * e.size ≤ bytes`),
are the saved `rbp`.

The frames run from the state after the push of `rbp` with the memory before
it (`saveIn0`), where the code's run is the one from `narrowS` with the
regions of the frame of `bytes` bytes (`Exec.widen`); the frame that saves
`rbp` puts back the slot and the register (`Verified.withSave`, with
`argsKin`). As for `Verified.stackArgScratchL`, the precondition,
postcondition and leak must read memory on entry only within the function's
buffers and its lists of slices, and the postcondition the memory on return
only within them.

The function's cleanup runs after the pop of `rbp`
(`scrubAll v rb n (withSaveArgScratch bytes m c)`), over its whole stack:
the copies need no wipe of their own.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.StackScratch.X86_64 VG.Impl.Save.X86_64

/-- The state the frame of `bytes` bytes starts from, as `allocState` of the
save frame's and its bytes, with one region for both. -/
theorem allocState_argsIn (b : Nat) (s : State) :
    allocState (b + 8) s =
      (argsIn b s).withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 (b + 8), b + 8⟩ :: s.wr) := by
  have hg : (allocState (b + 8) s).gpr = (argsIn b s).gpr := by
    funext q
    by_cases hq : q = .rsp
    · subst hq; rw [allocState_rsp', argsIn_rsp]
    · rw [allocState_gpr' _ _ hq, argsIn_gpr _ _ hq]
  revert hg
  simp only [allocState, argsIn, saveIn0, saveIn, pushRegs, State.setReg, State.setFlags,
    State.withRegions]
  intro hg
  rw [hg]

theorem argScratchFrame_depth {b m : Nat} {c : Prog isa} {stack : Nat} (hd : c.x86_64Depth ≤ stack) :
    (argScratchFrame b m c).x86_64Depth ≤ stack + b := by
  simp only [argScratchFrame, Code.x86_64Depth, Instr.frameBytes]
  omega_using [hd]

theorem argScratchFrame_spSafe {b m : Nat} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (argScratchFrame b m c).all (fun i => !isa.writesSp i) = true := by
  have hc : ((List.range m).flatMap (copyArg (b + 8))).all (fun i => !isa.writesSp i) = true :=
    List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [copyArg, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl
  simp only [argScratchFrame, setArgs, Code.all, List.all_append, h, hc, Bool.and_true,
    Bool.true_and]
  rfl

/-- `withSaveArgScratch` writes `rsp` only in its frames if its code does. -/
theorem withSaveArgScratch_spSafe {b m : Nat} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (withSaveArgScratch b m c).all (fun i => !isa.writesSp i) = true :=
  withSave_spSafe _ (argScratchFrame_spSafe h)

theorem withSaveArgScratch_depth {b m : Nat} {c : Prog isa} {stack : Nat} (hd : c.x86_64Depth ≤ stack) :
    (withSaveArgScratch b m c).x86_64Depth ≤ stack + (b + 8) := by
  have := argScratchFrame_depth (m := m) hd (b := b)
  simp only [withSaveArgScratch, withSave, Code.x86_64Depth, Instr.frameBytes, List.length_cons,
    List.length_nil]
  omega_using [this]

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- A run of the code from `narrowS` (of `bytes + 8` bytes) is a run of the
frame of `bytes` bytes from the state after the push of `rbp`, after
`setArgs`'s accesses, which keeps what the calling convention requires of
it (the saved `rbp` standing for its return address), whose memory is the
code's but in the frame, and whose `rax` is the code's. -/
theorem argScratchFrame_run {c : Prog isa} (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes + 8 < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64) (hsafe : SpSafe c) (hd : c.x86_64Depth ≤ stack) {s : State}
    (hs : (sig.contract abi pre post wa (stack + (bytes + 8)) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa c (narrowS sig e n (bytes + 8) s) t s₃)
    (ha : abiPreserved (narrowS sig e n (bytes + 8) s) s₃) :
    Exec isa (argScratchFrame bytes (nStack sig) c) (saveIn0 [.rbp] s)
        (setArgsTrace (bytes + 8) (s.gpr .rsp - BitVec.ofNat 64 (bytes + 8)) (nStack sig) ++ t)
        (popState bytes (saveIn0 [.rbp] s) s₃) ∧
      abiPreserved (saveIn0 [.rbp] s) (popState bytes (saveIn0 [.rbp] s) s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩] s₃.mem
        (popState bytes (saveIn0 [.rbp] s) s₃).mem ∧
      (popState bytes (saveIn0 [.rbp] s) s₃).gpr .rax = s₃.gpr .rax := by
  obtain ⟨hb, hb1, hb2⟩ := hb
  have hb' : 16 + 8 * nStack sig + n * e.size ≤ bytes + 8 := by omega_using [hb]
  obtain ⟨hrunA, -, -, -, -, -, -, -⟩ := argsState_run hs hk hb' hb1
  obtain ⟨hrsp, hg, hmx, -, hf⟩ := narrowS_facts (nm := "") hk hb' hb1 hs
  obtain ⟨-, hdis⟩ := Scrub.contract_pre_scrub Scrub.ScrubAbi.plain hs
  rw [pre_args hk] at hs
  obtain ⟨⟨hwf, -⟩, hrd, hwr, -, -, -, -⟩ := hs
  have hsb : stack + (bytes + 8) ≤ (s.gpr .rsp).toNat := by rcases hwf with h | h <;> omega_using [h]
  have hlt := (s.gpr .rsp).isLt
  -- The state after the frame's push, and its stack pointer.
  let u := argsIn bytes s
  have husp : u.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := argsIn_rsp _ _
  have hurd : u.rd = s.rd := argsIn_rd _ _
  have huwr : u.wr = ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩ :: s.wr := argsIn_wr _ _
  have hbM : bytes ≤ frameMax := by unfold frameMax; omega_using [hb1]
  have hpush : isa.push (.subRsp bytes) (saveIn0 [.rbp] s) = some u := by
    simp only [isa, push]
    refine ite_eq_left ⟨by omega_using [hb], hbM, hb2, ?_⟩
    rw [saveIn0_gpr, saveIn_rsp, toNat_sub_ofNat (by simp only [List.length_cons, List.length_nil]; omega_using [hsb])]
    simp only [List.length_cons, List.length_nil]
    omega_using [hsb]
  -- `setArgs` from `u`: the sources are the caller's argument area, the
  -- copies in the frame.
  have hsrc : ∀ j, u.gpr .rsp + BitVec.ofNat 64 (bytes + 8 + 8 + 8 * j) = stackArgAddr s j := fun j => by
    rw [husp, stackArgAddr, show bytes + 8 + 8 + 8 * j = (bytes + 8) + 8 * (j + 1) by omega_using [],
      BitVec.ofNat_add (bytes + 8) (8 * (j + 1)), ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hargs : ∀ j < nStack sig, InRegions (u.rd ++ u.wr) (stackArgAddr s j) 8 := fun j hj => by
    have h0 : ¬ (sig.words abi.ptrBits).length - 6 = 0 := by simp only [nStack] at hj; omega_using [hj]
    have hmem : (⟨stackArgAddr s 0, 8 * nStack sig⟩, false) ∈ allRegions sig s := by
      simp [allRegions, argArea, h0]
    have hc : (⟨stackArgAddr s 0, 8 * nStack sig⟩ : Region).Contains (stackArgAddr s j) 8 := by
      simp only [stackArgAddr]
      exact Offset.contains _ (d := 8 * (j + 1)) (n := 8) (e := 8 * (0 + 1)) (k := 8 * nStack sig)
        (by omega_using []) (by omega_using [hj]) (by omega_using [hb, hsb, hst, hlt, hwf])
    refine ⟨_, List.mem_append_left _ ?_, hc⟩
    rw [hurd, hrd]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
  have hframe : ∀ j ≤ nStack sig, InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 (8 + 8 * j)) 8 :=
    fun j hj => ⟨_, by rw [huwr]; exact List.mem_cons_self .., by
      rw [husp]; exact Offset.contains_base _ (by omega_using [hb, hj]) (by omega_using [hb, hsb, hj])⟩
  obtain ⟨hrun, hrd', hwr', -, -, -, -, -⟩ := setArgs_run (bytes := bytes + 8)
    (m := nStack sig) (u := u) (by omega_using [hb, hb1]) (by omega_using [hb]) (by omega_using [hb, hb1])
    (fun j hj => by rw [hsrc]; exact hargs j hj) hframe
  -- `setArgs` from `u` is the one from `allocState (bytes + 8) s` but for the
  -- regions: `narrowS` is the state after it with the code's regions.
  have hA : allocState (bytes + 8) s =
      u.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes + 8⟩ :: s.wr) :=
    allocState_argsIn bytes s
  have hcovA : Covers (u.rd ++ u.wr) (s.rd ++ ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes + 8⟩ :: s.wr) := by
    rw [hurd, huwr]
    refine Covers.append (Covers.refl _) (Covers.of_forall fun r hr => ?_)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Covers.one ⟨_, List.mem_cons_self .., Offset.contains_below _ (Nat.le_refl _) (by omega_using [])
        (by omega_using [hsb])⟩
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_of_mem _ hr
  have hcovAw : Covers u.wr (⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes + 8⟩ :: s.wr) := by
    rw [huwr]
    refine Covers.of_forall fun r hr => ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Covers.one ⟨_, List.mem_cons_self .., Offset.contains_below _ (Nat.le_refl _) (by omega_using [])
        (by omega_using [hsb])⟩
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_of_mem _ hr
  have hwide := Exec.widen (Exec.block (M := isa) hrun) hcovA hcovAw
  rw [← hA] at hwide
  have hsetEq : setArgsState (bytes + 8) (nStack sig) (allocState (bytes + 8) s) =
      (setArgsState (bytes + 8) (nStack sig) u).withRegions s.rd
        (⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes + 8⟩ :: s.wr) :=
    (Exec.det (Exec.block hrunA) hwide).2
  have hnarrow : narrowS sig e n (bytes + 8) s =
      (setArgsState (bytes + 8) (nStack sig) u).withRegions
        (((oldRegions sig e n (bytes + 8) s).filter (!·.2)).map (·.1))
        (((oldRegions sig e n (bytes + 8) s).filter (·.2)).map (·.1)) := by
    rw [narrowS, hsetEq, State.withRegions_withRegions]
  -- The regions of `narrowS`: the buffers, and the frame's buffer and copies,
  -- all within those of `u`.
  have hF : ∀ {a k : Nat}, a ≤ bytes + 8 → bytes + 8 - a + k ≤ bytes →
      Covers [⟨s.gpr .rsp - BitVec.ofNat 64 a, k⟩] (⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩ :: s.wr) :=
    fun ha hk => Covers.one ⟨_, List.mem_cons_self .., Offset.contains_below _ ha hk (by omega_using [hsb])⟩
  have hscr : s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) + BitVec.ofNat 64 (16 + 8 * nStack sig) =
      s.gpr .rsp - BitVec.ofNat 64 (bytes + 8 - (16 + 8 * nStack sig)) := sub_add_ofNat _ (by omega_using [hb])
  have harea : s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) + 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8 - 8) :=
    sub_add_ofNat _ (d := 8) (by omega_using [hb])
  have hbufR : ∀ a ∈ Sig.bufs sig.params (allArgs sig s), a.2 = false → a.1 ∈ s.rd := fun a ha h => by
    rw [hrd]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ ha),
      by simp [h]⟩, rfl⟩
  have hlistR : ∀ a ∈ (Sig.lists 64 s.mem sig.params (allArgs sig s)).map (fun r => (r, false)),
      a.1 ∈ s.rd := fun a ha => by
    rw [hrd]
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ ha),
      rfl⟩, rfl⟩
  have hbufW : ∀ a ∈ Sig.bufs sig.params (allArgs sig s), a.2 = true → a.1 ∈ s.wr := fun a ha h => by
    rw [hwr]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ ha), h⟩,
      rfl⟩
  have hcovW : Covers (((oldRegions sig e n (bytes + 8) s).filter (·.2)).map (·.1))
      (⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩ :: s.wr) := by
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [oldRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((ha | rfl) | ha) | rfl
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_of_mem _ (hbufW a ha hf')
    · rw [hscr]; exact hF (by omega_using []) (by omega_using [hb])
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha; simp at hf'
    · simp at hf'
  have hcovR : Covers (((oldRegions sig e n (bytes + 8) s).filter (!·.2)).map (·.1))
      (s.rd ++ ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩ :: s.wr) := by
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [oldRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((ha | rfl) | ha) | rfl
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hbufR a ha (by simpa using hf'))
    · simp at hf'
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hlistR a ha)
    · exact Covers.right (by rw [harea]; exact hF (by omega_using []) (by omega_using [hb]))
  have hw := Exec.widen he (rd := s.rd) (wr := ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩ :: s.wr)
    (Covers.append_left hcovR (Covers.right hcovW)) hcovW
  rw [show (narrowS sig e n (bytes + 8) s).withRegions s.rd
      (⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩ :: s.wr) =
      setArgsState (bytes + 8) (nStack sig) u by
    rw [hnarrow, State.withRegions_withRegions, ← hurd, ← huwr, ← hrd', ← hwr', State.withRegions_self]] at hw
  -- The pop.
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) :=
    (ha.1 .rsp (by simp [calleeSaved])).trans hrsp
  have e₁ : (saveIn0 [.rbp] s).gpr .rsp - BitVec.ofNat 64 bytes = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [saveIn0_gpr, saveIn_rsp, rbp_sub]
  have hpop : isa.pop (.addRsp bytes) u
      (s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩ :: s.wr)) =
      some (popState bytes (saveIn0 [.rbp] s) s₃) := by
    simp only [isa, pop, State.withRegions_gpr, State.withRegions_wr]
    refine (ite_eq_left ⟨by omega_using [hb], hbM, hb2, by rw [hrsp₃, husp], by rw [huwr],
      by rw [huwr, husp]; rfl⟩).trans ?_
    simp only [popState, saveIn0_rd, saveIn0_wr, e₁]
    rfl
  have hex := Exec.frame hpush (Exec.seq (Exec.block hrun) hw) hpop
  simp only [isa, addrs, List.map_nil, List.nil_append, List.append_nil, husp] at hex
  -- The slot of `rbp`, which the frame's code does not reach.
  have hslot : (saveIn0 [.rbp] s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 8 := by
    rw [saveIn0_gpr, saveIn_rsp]; rfl
  have hsep : ∀ {a k b m : Nat}, a ≤ stack + (bytes + 8) → b ≤ stack + (bytes + 8) →
      (stack + (bytes + 8) - a + k ≤ stack + (bytes + 8) - b ∨
        stack + (bytes + 8) - b + m ≤ stack + (bytes + 8) - a) →
      stack + (bytes + 8) - a + k ≤ 2 ^ 64 → stack + (bytes + 8) - b + m ≤ 2 ^ 64 →
      Region.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 a, k⟩ ⟨s.gpr .rsp - BitVec.ofNat 64 b, m⟩ :=
    fun ha hb' h hk hm x h₁ h₂ => Offset.sep_below _ (stack + (bytes + 8)) ha hb' h hk hm x h₁ h₂
  have hsS : ∀ r ∈ s.rd ++ s.wr, (⟨s.gpr .rsp - BitVec.ofNat 64 8, 8⟩ : Region).Disjoint r := fun r hr =>
    ((hdis r hr).2 (by omega_using [])).sub_left (Offset.sub_below _ (by omega_using []) (by omega_using []))
  have hfs := Exec.stackFrame hsafe he (by omega_using [hd, hsb])
  refine ⟨hex, ⟨fun q hq => ?_, ?_, ?_⟩, by show Frame _ _ (lose _ (s₃.gpr .rsp) _ _); rw [hrsp₃]; exact lose_frame _ _ _ _, ?_⟩
  · -- The callee-saved registers.
    simp only [popState, State.setReg, State.setFlags, State.withRegions_gpr]
    by_cases hqs : q = .rsp
    · subst hqs; simp only [ite_true, hrsp₃, ← e₁, BitVec.sub_add_cancel]
    · simp only [hqs, ite_false]
      have hqa : q ≠ .rax := fun h => by subst h; simp [calleeSaved] at hq
      rw [ha.1 q hq, hg q hqa hqs, saveIn0_gpr, saveIn_gpr _ hqs]
  · -- The saved `rbp`: neither the frame nor the code reaches it.
    show (lose s₃.mem (s₃.gpr .rsp) bytes s₃.unknowns).readW ((saveIn0 [.rbp] s).gpr .rsp) 64 =
      (saveIn0 [.rbp] s).mem.readW ((saveIn0 [.rbp] s).gpr .rsp) 64
    rw [hslot, saveIn0_mem]
    rw [(lose_frame _ _ _ _).readW (r := ⟨s.gpr .rsp - BitVec.ofNat 64 8, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hrsp₃]
      exact hsep (by omega_using []) (by omega_using []) (.inr (by omega_using [])) (by omega_using [hst])
        (by omega_using [hst])) (by decide)]
    rw [hfs.readW (r := ⟨s.gpr .rsp - BitVec.ofNat 64 8, 8⟩) (Region.contains_self _ _) ?_ (by decide)]
    · exact hf.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [harea]
        exact hsep (by omega_using []) (by omega_using []) (.inr (by omega_using [hb])) (by omega_using [hst])
          (by omega_using [hst, hb])) (by decide)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
        simp only [oldRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ((ha | rfl) | ha) | rfl
        · exact hsS _ (List.mem_append_right _ (hbufW a ha hf'))
        · rw [hscr]
          exact hsep (by omega_using []) (by omega_using []) (.inr (by omega_using [hb])) (by omega_using [hst])
            (by omega_using [hst, hb])
        · obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha; simp at hf'
        · simp at hf'
      · simp only [List.mem_singleton] at hr; subst hr
        rw [hrsp]
        show (⟨s.gpr .rsp - BitVec.ofNat 64 8, 8⟩ : Region).Disjoint
          ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) - BitVec.ofNat 64 c.x86_64Depth, c.x86_64Depth⟩
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]
        exact hsep (by omega_using []) (by omega_using [hd]) (.inr (by omega_using [hd])) (by omega_using [hst])
          (by omega_using [hst, hd])
  · -- MXCSR.
    show s₃.mxcsr.extractLsb' 6 10 = (saveIn0 [.rbp] s).mxcsr.extractLsb' 6 10
    rw [ha.2.2, hmx, saveIn0_mxcsr]
  · simp [popState, State.setReg, State.setFlags]

/-- The code's run from `narrowS`, and the run of the frame of `bytes` bytes
from the state after the push of `rbp` it gives, which keeps what the
calling convention requires of it and meets the function's postcondition. -/
theorem argScratchCorrect {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes + 8 < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    {s : State} (hs : (sig.contract abi pre post wa (stack + (bytes + 8)) leak).pre s) :
    ∃ t s₃, Exec isa c (narrowS sig e n (bytes + 8) s) t s₃ ∧
      Exec isa (argScratchFrame bytes (nStack sig) c) (saveIn0 [.rbp] s)
        (setArgsTrace (bytes + 8) (s.gpr .rsp - BitVec.ofNat 64 (bytes + 8)) (nStack sig) ++ t)
        (popState bytes (saveIn0 [.rbp] s) s₃) ∧
      abiPreserved (saveIn0 [.rbp] s) (popState bytes (saveIn0 [.rbp] s) s₃) ∧
      (sig.contract abi pre post wa (stack + (bytes + 8)) leak).post s (popState bytes (saveIn0 [.rbp] s) s₃) := by
  obtain ⟨hcor, -, -⟩ := h
  have hb' : 16 + 8 * nStack sig + n * e.size ≤ bytes + 8 := by omega_using [hb.1]
  have hk' : 6 ≤ ((sig.withScratch nm e n).words abi.ptrBits).length := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]; omega_using [hk]
  obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowS_pre hk hb' hb.2.1 hpre hs)
  obtain ⟨hex, ha', hm, hrax⟩ := argScratchFrame_run hk hb hst (SpSafe.of_all hsp) hd hs he ha
  refine ⟨t, s₃, he, hex, ha', ?_⟩
  rw [post_args hk]
  have hq' := (post_args (sig := sig.withScratch nm e n)
    (pre := Curry.withScratch abi.ptrBits nm e n sig.params pre)
    (post := Curry.withScratch abi.ptrBits nm e n sig.params post) hk').mp hq
  obtain ⟨-, -, -, hargs, -⟩ := narrowS_facts (nm := nm) hk hb' hb.2.1 hs
  rw [hargs] at hq'
  rw [hrax]
  have hq'' := Eq.mp (congrFun (congrFun (congrFun (Curry.apply_withScratch abi.ptrBits nm e n
    sig.params post _ _ (allArgs_length sig s hk)) _) s₃.mem) _) hq'
  have h₄ := hpost _ _ _ _ _ (allArgs_length sig s hk) (narrowS_agree hk hb' hb.2.1 hs)
    (fun r hr x hx => narrowS_agreeLists hk hb' hb.2.1 hs r ((narrowS_lists hk hb' hb.2.1 hs) ▸ hr) x hx) hq''
  -- The memory on return: after the `addRsp`, which loses only the frame.
  have hF := frameArg_disjoint hk (by omega_using [hb.1]) hs
  have hsub : Region.Sub ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes⟩
      ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes + 8⟩ := Region.sub_prefix (by omega_using [])
  refine hpostOut _ _ _ _ _ (allArgs_length sig s hk) ((pre_args hk).mp hs).2.2.2.2.2.2
    (fun b hb' a ha' => ?_) (fun r hr a ha' => ?_) h₄
  · exact (hm a fun r' hr' => by
      simp only [List.mem_singleton] at hr'; subst hr'
      exact ((hF b (List.mem_append_left _ hb')).sub_right hsub) a ha').symm
  · exact (hm a fun r' hr' => by
      simp only [List.mem_singleton] at hr'; subst hr'
      exact ((hF (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).sub_right hsub) a ha').symm

/-- The frame of `bytes` bytes is verified with `argsKin` of the function's
contract with `bytes + 8` bytes more stack. -/
theorem argScratchVerified {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes + 8 < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + (bytes + 8)) leak).pre s)
    (hleak : Sig.LeakLocalL abi.ptrBits sig leak) :
    Verified target (argScratchFrame bytes (nStack sig) c)
      (argsKin (sig.contract abi pre post wa (stack + (bytes + 8)) leak)) := by
  have hct := h.2.1
  have hb' : 16 + 8 * nStack sig + n * e.size ≤ bytes + 8 := by omega_using [hb.1]
  refine ⟨fun u ⟨s, hs, hu⟩ => ?_, fun u₁ u₂ t₁ t₂ r₁ r₂ _ _ hp e₁ e₂ => ?_, ?_⟩
  · subst hu
    obtain ⟨t, s₃, -, hx, ha, -⟩ := argScratchCorrect h hk hb hst hsp hd hpre hpost hpostOut hs
    refine ⟨_, _, hx, ha, fun s' hs' hp' => ?_⟩
    obtain ⟨t', s₃', -, hx', -, hq'⟩ := argScratchCorrect h hk hb hst hsp hd hpre hpost hpostOut hp'
    rw [hs'] at hx'
    rw [(Exec.det hx hx').2]; exact hq'
  · obtain ⟨s₁, s₂, rfl, rfl, h₁, h₂, hp⟩ := hp
    obtain ⟨t, s₃, he, hx, -⟩ := argScratchCorrect h hk hb hst hsp hd hpre hpost hpostOut h₁
    obtain ⟨t', s₃', he', hx', -⟩ := argScratchCorrect h hk hb hst hsp hd hpre hpost hpostOut h₂
    rw [(Exec.det e₁ hx).1, (Exec.det e₂ hx').1, ((pubL_args hk).mp hp).1.1.1,
      hct _ _ _ _ _ _ (narrowS_pre hk hb' hb.2.1 hpre h₁) (narrowS_pre hk hb' hb.2.1 hpre h₂)
        (narrowS_pub hk hb' hb.2.1 h₁ h₂ hp hleak) he he']
  · obtain ⟨s, hs⟩ := hsat
    exact ⟨_, s, hs, rfl⟩

/-- Code verified for a function whose last argument, a scratch buffer of `n`
elements `e`, is passed on the stack after the six argument registers and
`nStack sig` other stack arguments, with `stack` bytes of stack, is verified
for the function without it in `withSaveArgScratch bytes`, a frame that saves
`rbp` and below it a frame of `bytes` bytes that holds the buffer, with
`bytes + 8` more bytes of stack, if the buffer leaves the frame's top
quadword alone (`hb`), the precondition, postcondition and leak read memory
on entry only within the function's buffers and its lists of slices (`hpre`,
`hpost`, `hleak`, which holds of no leak), and the postcondition reads the
memory on return only within them (`hpostOut`). -/
theorem Verified.saveArgScratchL {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes + 8 < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + (bytes + 8))).pre s)
    (hleak : Sig.LeakLocalL abi.ptrBits sig leak := by trivial) :
    Verified target (withSaveArgScratch bytes (nStack sig) c)
      (sig.contract abi pre post wa (stack + (bytes + 8)) leak) := by
  have hsat' : ∃ s, (sig.contract abi pre post wa (stack + (bytes + 8)) leak).pre s := by
    obtain ⟨s, hs⟩ := hsat; exact ⟨s, hs⟩
  have hin := argScratchVerified h hk hb hst hsp hd hpre hpost hpostOut hsat' hleak
  have hroom : ∀ s, (sig.contract abi pre post wa (stack + (bytes + 8)) leak).pre s →
      SaveRoom [.rbp] (stack + bytes) s := by
    intro s hs
    obtain ⟨hst', hdis⟩ := Scrub.contract_pre_scrub Scrub.ScrubAbi.plain hs
    refine ⟨?_, fun r hr => ⟨((hdis r hr).2 (by omega_using [])).symm, ((hdis r hr).1).symm⟩⟩
    rcases hst' with h0 | h0
    · omega_using [h0]
    · exact h0
  have hD : 8 * [Reg.rbp].length + (stack + bytes) + 8 ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]
    omega_using [hst]
  refine Verified.withSave saveRegs_rbp hin (argScratchFrame_spSafe hsp) (argScratchFrame_depth hd) hD hroom
    (fun s hs => ⟨s, hs, rfl⟩) (fun s r hs hr hq => ?_) (fun s₁ s₂ h₁ h₂ hp => ?_) hsat'
  · have hq' := hq s rfl hs
    rw [post_args hk] at hq' ⊢
    have hx : (saveEnd [.rbp] s r).gpr .rax = r.gpr .rax :=
      (popRegs_eq _ [Reg.rbp].reverse).2.2.2 .rax (by decide) fun hm => saveRegs_rbp.rax (List.mem_reverse.mp hm)
    rw [hx]
    have hm : ∀ a, ¬ (saveSlots [.rbp] s).Contains a 1 → (saveEnd [.rbp] s r).mem a = r.mem a := by
      intro a hns
      show lose (overlay (saveSlots [.rbp] s) (saveIn [.rbp] s).mem r.mem) (r.gpr .rsp) _ _ a = r.mem a
      simp only [lose, overlay, hns, ite_false]
      rw [hr]
      have : ¬ (a - (s.gpr .rsp - BitVec.ofNat 64 (8 * [Reg.rbp].length))).toNat < 8 * [Reg.rbp].length :=
        fun h' => hns (by simp only [saveSlots, Region.Contains]; omega_using [h'])
      simp only [this, ite_false]
    have hF := frameArg_disjoint hk (by omega_using []) hs
    have hsub : Region.Sub (saveSlots [.rbp] s)
        ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), bytes + 8⟩ :=
      Offset.sub_below _ (by simp only [List.length_cons, List.length_nil]; omega_using [])
        (by simp only [List.length_cons, List.length_nil]; omega_using [])
    refine hpostOut _ _ _ _ _ (allArgs_length sig s hk) ((pre_args hk).mp hs).2.2.2.2.2.2
      (fun b hb' a ha' => ?_) (fun r' hr' a ha' => ?_) hq'
    · exact (hm a fun hc => (hF b (List.mem_append_left _ hb')) a ha' (hsub a hc)).symm
    · exact (hm a fun hc => (hF (r', false) (List.mem_append_right _ (List.mem_map.mpr ⟨r', hr', rfl⟩)))
        a ha' (hsub a hc)).symm
  · exact ⟨((pubL_args hk).mp hp).1.1.1, s₁, s₂, rfl, rfl, h₁, h₂, hp⟩

/-- `Verified.saveArgScratchL`, for a precondition, postcondition and leak
that read memory only within the function's buffers. -/
theorem Verified.saveArgScratchPre {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes + 8 < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + (bytes + 8))).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (withSaveArgScratch bytes (nStack sig) c)
      (sig.contract abi pre post wa (stack + (bytes + 8)) leak) :=
  Verified.saveArgScratchL h hk hb hst hsp hd (fun vs m₁ m₂ hl hb _ => hpre vs m₁ m₂ hl hb)
    (fun vs m₁ m₂ m' r hl hb _ => hpost vs m₁ m₂ m' r hl hb)
    (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) hsat hleak.toL

/-- `Verified.saveArgScratchL`, for a precondition, postcondition and leak
that read memory only within the function's buffers, the postcondition the
memory on return whatever the precondition. -/
theorem Verified.saveArgScratch {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes + 8 < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + (bytes + 8))).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (withSaveArgScratch bytes (nStack sig) c)
      (sig.contract abi pre post wa (stack + (bytes + 8)) leak) :=
  Verified.saveArgScratchL h hk hb hst hsp hd (fun vs m₁ m₂ hl hb _ => hpre vs m₁ m₂ hl hb)
    (fun vs m₁ m₂ m' r hl hb _ => hpost vs m₁ m₂ m' r hl hb)
    (fun vs m m₁ m₂ r hl _ hb _ => hpostOut vs m m₁ m₂ r hl hb) hsat hleak.toL

end

end VG.X86_64
