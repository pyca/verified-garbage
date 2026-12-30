module

public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
public import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec

/-!
# Functions with the shared cleanup (PPC64LE)

`sharedScrubbedAll` and `sharedScrubbedWiped` are `framedScrubbedAll` and
`framedScrubbedWiped` for functions whose cleanup is a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`): it clears every volatile register and
`n` bytes of stack, which may be more than the function's code uses, but not
more than its contract allows.

The call ends where `scrubTail` with `Clear.all` would, but for the unknowns
it takes (`clearTail_run`), so what `Verified.scrubOfTail` needs of it is
that.
-/

@[expose] public section

open VG.Impl.Scrub.PPC64LE VG.Impl.StackScratch.PPC64LE

namespace VG.PPC64LE.Scrub

theorem clearAllRegs_wf (cs : List Nat) : clearAllRegs.WF cs :=
  ⟨fun _ => rfl, fun _ => by decide, by decide⟩

theorem clearAll_wf (cs : List Nat) : Clear.all.WF cs :=
  ⟨fun _ => rfl, fun _ => by decide, by decide⟩

/-- The run of `clearTail`: that of `scrubTail` with `Clear.all`, from four
unknowns later, which its call takes. -/
theorem clearTail_run {rb n : Nat} (hv : ChunksOk (chunks n)) (u : State) (hs : (chunks n).sum ≤ u.sp.toNat) :
    Exec isa (clearTail rb n) u (tailTr (chunks n) u.sp)
      (finState rb (chunks n) Clear.all u.sp { u with unknowns := fun i => u.unknowns (i + 4) }) := by
  obtain ⟨a, ha⟩ : ∃ a, call (u.write .r4 u.lr) = some a := ⟨_, rfl⟩
  have hasp : a.sp = u.sp := by cases ha; rfl
  have e := tail_run (rb := 64) (cl := clearAllRegs) hv (clearAllRegs_wf _) a (by rw [hasp]; exact hs)
  have hr : ret a (finState 64 (chunks n) clearAllRegs a.sp a) =
      some (finState 64 (chunks n) clearAllRegs a.sp a) := by simp only [ret, finState, ite_true]
  have ec : Exec isa (clearAll n) (u.write .r4 u.lr) _ _ := .call ha e hr
  have hl := retFix_run (rb := rb) (({ finState 64 (chunks n) clearAllRegs a.sp a with
    lr := (finState 64 (chunks n) clearAllRegs a.sp a).gpr .r4 } : State).write .r4 0)
  have eb : execBlock isa (.mtlr .r4 :: zeroR .r4 :: retFix rb) (finState 64 (chunks n) clearAllRegs a.sp a) =
      some (finState rb (chunks n) Clear.all u.sp { u with unknowns := fun i => u.unknowns (i + 4) }, []) := by
    simp only [execBlock, zeroR, isa, exec_mtlr, exec_li (show 0 < 2 ^ 15 by decide)] at hl ⊢
    rw [show (BitVec.ofNat 64 0) = 0 from rfl, hl]
    clear hr ec e hs hv
    cases ha
    clear hl hasp
    simp only [Option.map_some, addrs, List.map_nil, List.append_nil, Option.some.injEq, Prod.mk.injEq, and_true]
    simp only [finState, State.write, State.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · funext r
      cases r <;> simp [finG, Clear.Zeroes, clearAllRegs, Clear.all, scratchRegs, fixA]
    · simp [finG, Clear.Zeroes, clearAllRegs]
      exact ⟨rfl, rfl, fun h => nomatch h⟩
  have h := Exec.seq (.block (show execBlock isa [.mflr .r4] u = some (u.write .r4 u.lr, []) from rfl))
    (.seq ec (.block eb))
  have et : ([] ++ (((isa.callAddrs (u.write .r4 u.lr)).map Leak.addr ++ tailTr (chunks n) a.sp ++
      (isa.retAddrs (finState 64 (chunks n) clearAllRegs a.sp a)).map Leak.addr) ++ []) : List Leak) =
      tailTr (chunks n) u.sp := by
    simp only [List.map_nil, List.nil_append, List.append_nil, hasp]
  rw [← et]
  exact h

/-- Two runs of verified code, whose frames use at most the `cs.sum` bytes of
stack that the cleanup wipes, leave memories that agree outside the buffers
and those bytes, as `Verified.scrubOfTail` asks. -/
theorem Verified.agreeWithin {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa} {cs : List Nat}
    (hA : ScrubAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hd : c.ppc64leDepth ≤ cs.sum) (hcs : cs.sum ≤ stack)
    (hsy : ∀ s₁ s₂, (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      ∀ n ∈ inames c, s₁.syms n = s₂.syms n) :
    ∀ s₁ s₂ t₁ t₂ u₁ u₂, (sig.contract A pre post wa stack leak).pre s₁ →
      (sig.contract A pre post wa stack leak).pre s₂ → (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      Outside 0 s₁ s₂ → s₁.unknowns = s₂.unknowns → Exec isa c s₁ t₁ u₁ → Exec isa c s₂ t₂ u₂ →
      u₁.unknowns = u₂.unknowns ∧
        ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ¬ Cover cs s₁.sp x → u₁.mem x = u₂.mem x := by
  intro s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp ho hun a₁ a₂
  have hD₁ : cs.sum ≤ s₁.sp.toNat := by
    rcases (contract_pre_scrub hA h₁).1 with h0 | h0
    · omega_using [h0, hcs]
    · omega_using [h0, hcs]
  have hL : (s₁.sp - BitVec.ofNat 64 cs.sum).toNat = s₁.sp.toNat - cs.sum := toNat_sub_ofNat _ _ hD₁
  obtain ⟨-, hwr, -, -, -, -, -, hsp, -, hm⟩ := ho
  obtain ⟨-, hU, hA'⟩ := Exec.agreeS (R := s₁.rd ++ s₁.wr) (L := s₁.sp - BitVec.ofNat 64 cs.sum)
    (T := s₁.sp) a₁ [] [] a₂ (hsy _ _ hp) hsp hwr hun (fun r hr => .inl (List.mem_append_right _ hr))
    (by rw [hL]; omega_using [hD₁, hd]) (Nat.le_refl _) (fun x hx _ => hm x hx)
    (by rw [List.append_nil, List.append_nil]; exact (h.2.1) _ _ _ _ _ _ h₁ h₂ hp a₁ a₂)
  refine ⟨hU, fun x hx hc => hA' x hx fun hz => hc ?_⟩
  simp only [Cover]; simp only [InZ, hL] at hz; exact hz

/-! ## What the cleanup needs of a registration -/

/-- What `sharedScrubbedAll` needs of code `c` that cleans `n` bytes of stack:
that its frames use no more, that `n` is a size the cleanup can wipe, that it
calls indirectly only functions of `ts`, and that the result has at most 64
bits. -/
noncomputable def sharedSide (c : Prog isa) (n rb : Nat) (ts : List (String × List FnTable) := []) : Bool :=
  decide (depthK c ≤ n) && n % 16 == 0 && (n == 0 || decide (48 ≤ n)) && decide (rb ≤ 64) &&
    CodeWalk.namesIn (tableFns ts) c

/-- `sharedSide` for code that wipes its own frame
(`withStackScratchWiped bytes reg words body`), whose cleanup wipes no stack. -/
noncomputable def sharedWipedSide (body : Prog isa) (bytes words rb : Nat) : Bool :=
  decide (32 < bytes) && decide (bytes < 4096) && bytes % 16 == 0 && 8 * words == bytes - 32 &&
    CodeWalk.namesIn [] body && Nat.beq (depthK body) 0 && decide (rb ≤ 64)

/-- Code keeps what `Clear.all` does not clear: nothing volatile. -/
theorem keeps_all (c : Prog isa) : Clear.all.Keeps c := by
  intro s t u _
  refine ⟨fun r _ hv hz => absurd ?_ hz, fun h => absurd h (by decide), fun v hv => absurd ?_ hv,
    fun h => absurd h (by decide), fun f hf => absurd ?_ hf⟩
  · rcases hv with rfl | hv
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr hv
  · cases v <;> decide
  · cases f <;> decide

/-- The result of code followed by `clearTail`, as ELFv2 requires it. -/
theorem retAbi_shared {A : Abi isa} (hA : ScrubAbi A) {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack n : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa}
    (h : Verified target c (sig.contract A pre post wa stack leak)) (hv : ChunksOk (chunks n))
    (hn : (chunks n).sum ≤ stack) :
    RetAbi target (scrubAllShared (sig.retBits A.ptrBits) n c) (sig.contract A pre post wa stack leak) := by
  refine retAbi_of_fixA (rb := sig.retBits A.ptrBits) (fun f hf => retBits_of_retExt hA hf)
    fun _ s t s' hs he => ?_
  cases he with | seq a b =>
  rename_i u _ _
  obtain ⟨_, u', a', ha, -⟩ := h.1 s hs
  obtain ⟨-, rfl⟩ := Exec.det a a'
  have hsp : (chunks n).sum ≤ u.sp.toNat := by
    rw [show u.sp = s.sp from ha.2.1]
    rcases (contract_pre_scrub hA hs).1 with h0 | h0
    · omega_using [h0, hn]
    · omega_using [h0, hn]
  rw [(Exec.det b (clearTail_run hv u hsp)).2]
  exact ⟨u.gpr .r3, by simp [finState, finG, Clear.Zeroes, Clear.all, scratchRegs]⟩

/-- The stack the shared cleanup uses, and the functions it calls. -/
theorem depth_scrubAllShared {rb n : Nat} {c : Prog isa} (h16 : n % 16 = 0) :
    (scrubAllShared rb n c).ppc64leDepth ≤ max c.ppc64leDepth n := by
  have := depth_scrubAll (rb := 64) (cl := clearAllRegs) (c := c) h16
  simp only [scrubAllShared, clearTail, clearAll, scrubAll, Code.ppc64leDepth] at this ⊢
  omega_using [this]

theorem inames_scrubAllShared {rb n : Nat} {c : Prog isa} : inames (scrubAllShared rb n c) = inames c := by
  simp only [scrubAllShared, clearTail, clearAll, scrubTail, inames, inames_wipe, List.append_nil]

/-! ## A contract with more stack -/

/-- A calling convention whose functions may use less stack than they
reserve. -/
structure StackMono (A : Abi isa) : Prop where
  wf : ∀ ws n N s, n ≤ N → A.wf ws N s → A.wf ws n s
  reserved : ∀ ws n N s (r : Region), n ≤ N → A.wf ws N s → (∀ q ∈ A.reserved N s, q.Disjoint r) →
    ∀ q ∈ A.reserved n s, q.Disjoint r

theorem StackMono.abi : StackMono abi where
  wf ws n N s hn h := by
    simp only [VG.PPC64LE.abi] at h ⊢
    split at h <;> cases n <;> cases N <;> simp_all <;> omega_using [h, hn]
  reserved ws n N s r hn h hr := by
    refine resv_mono hn ?_ hr
    rcases abi_wf_stack h with h' | h'
    · omega_using [h']
    · exact Nat.lt_of_le_of_lt h' s.sp.isLt

theorem StackMono.consts {A : Abi isa} (hA : StackMono A) (cs : List (String × List (BitVec 64))) :
    StackMono (A.withConsts cs) := by
  unfold Abi.withConsts
  split
  · exact hA
  · exact hA
  · exact {
      wf := fun ws n N s hn ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨hA.wf ws n N s hn h₁, h₂, h₃, fun t ht =>
        ⟨(h₄ t ht).1, (h₄ t ht).2.1, fun q hq => (hA.reserved ws n N s t hn h₁
          (fun y hy => ((h₄ t ht).2.2 y hy).symm) q hq).symm⟩, h₅⟩
      reserved := fun ws n N s r hn h hr => hA.reserved ws n N s r hn h.1 hr }

theorem StackMono.tables {A : Abi isa} (hA : StackMono A) (sig : Sig) (ts : List (String × List FnTable)) :
    StackMono (A.withTables sig ts) := by
  cases ts with
  | nil => exact hA
  | cons t ts => exact {
      wf := fun ws n N s hn h => ⟨hA.wf ws n N s hn h.1, h.2⟩
      reserved := fun ws n N s r hn h hr => hA.reserved ws n N s r hn h.1 hr }

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {n N : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- A state that satisfies a contract satisfies it with less stack. -/
theorem StackMono.contractPre (hA : StackMono A) (hn : n ≤ N) {s : State} (hs : (sig.contract A pre post wa N leak).pre s) :
    (sig.contract A pre post wa n leak).pre s := by
  simp only [Sig.contract] at hs ⊢
  split at hs
  · exact hs.elim
  · obtain ⟨hwf, hrd, hwr, hpw, hres, h⟩ := hs
    exact ⟨hA.wf _ _ _ s hn hwf, hrd, hwr, hpw,
      fun r hr a ha => hA.reserved _ _ _ s _ hn hwf (fun q hq => hres q hq a ha) r hr, h⟩

/-- Code verified with less stack is verified with more, for a contract that
some state satisfies. -/
theorem StackMono.verified (hA : StackMono A) (hn : n ≤ N) {c : Prog isa}
    (h : Verified target c (sig.contract A pre post wa n leak)) (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) :
    Verified target c (sig.contract A pre post wa N leak) :=
  ⟨fun s hs => h.1 s (hA.contractPre hn hs), fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => h.2.1 s₁ s₂ t₁ t₂ s₁' s₂' (hA.contractPre hn h₁) (hA.contractPre hn h₂), hsat⟩

/-! ## Code followed by the shared cleanup -/

/-- Code `c` followed by the shared cleanup of `m` bytes of stack meets its
contract, with `N ≥ n` bytes of stack, in constant time and returns without
secret residue, if two runs of it leave memories that agree outside the
buffers and what the cleanup wipes (`hag`). -/
theorem VerifiedScrubbed.shared {c : Prog isa} {m : Nat} (hA : ScrubAbi A) (hM : StackMono A)
    (h : Verified target c (sig.contract A pre post wa n leak))
    (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) (hn : n ≤ N) (hm : m ≤ N)
    (h16 : m % 16 = 0) (h48 : m = 0 ∨ 48 ≤ m) (hrb : sig.retBits A.ptrBits ≤ 64)
    (hpost : PostOut (sig.contract A pre post wa n leak) (sig.retBits A.ptrBits))
    (hag : ∀ s₁ s₂ t₁ t₂ u₁ u₂, (sig.contract A pre post wa N leak).pre s₁ →
      (sig.contract A pre post wa N leak).pre s₂ → (sig.contract A pre post wa N leak).pub s₁ s₂ →
      Outside 0 s₁ s₂ → s₁.unknowns = s₂.unknowns → Exec isa c s₁ t₁ u₁ → Exec isa c s₂ t₂ u₂ →
      u₁.unknowns = u₂.unknowns ∧
        ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ¬ Cover (chunks m) s₁.sp x → u₁.mem x = u₂.mem x) :
    VerifiedScrubbed target (scrubAllShared (sig.retBits A.ptrBits) m c) (sig.contract A pre post wa N leak)
      (sig.retBits A.ptrBits) := by
  have hv := hM.verified hn h hsat
  have hc := chunks_ok h16 h48
  have hs : (chunks m).sum ≤ N := by rwa [chunks_sum h16]
  have h' := Verified.scrubOfTail (fun u hu => clearTail_run hc u hu) hA hv hc hs (clearAll_wf _) (keeps_all _) hrb
    (fun s u u' hp => hpost s u u' (hM.contractPre hn hp)) hag
  exact ⟨h'.1, h'.2, retAbi_shared hA hv hc hs, Code.fpSafe_of_forall (fun _ => rfl) _⟩

/-- `VerifiedScrubbed.shared` of code that `sharedSide` holds of. -/
theorem VerifiedScrubbed.sharedAll {c : Prog isa} {m : Nat} {ts : List (String × List FnTable)}
    (hA : ScrubAbi A) (hM : StackMono A) (h : Verified target c (sig.contract A pre post wa n leak))
    (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) (hn : n ≤ N) (hm : m ≤ N)
    (hs : sharedSide c m (sig.retBits A.ptrBits) ts = true)
    (hpost : PostOut (sig.contract A pre post wa n leak) (sig.retBits A.ptrBits))
    (hsy : ∀ s₁ s₂, (sig.contract A pre post wa N leak).pub s₁ s₂ → ∀ f ∈ tableFns ts, s₁.syms f = s₂.syms f) :
    VerifiedScrubbed target (scrubAllShared (sig.retBits A.ptrBits) m c) (sig.contract A pre post wa N leak)
        (sig.retBits A.ptrBits) ∧
      (scrubAllShared (sig.retBits A.ptrBits) m c).ppc64leDepth ≤ N ∧
      ∀ s₁ s₂, (sig.contract A pre post wa N leak).pub s₁ s₂ →
        ∀ f ∈ inames (scrubAllShared (sig.retBits A.ptrBits) m c), s₁.syms f = s₂.syms f := by
  simp only [sharedSide, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, depthK_eq] at hs
  obtain ⟨⟨⟨⟨hd, h16⟩, h48⟩, hrb⟩, hnm⟩ := hs
  have hsum := chunks_sum h16
  have hsy' : ∀ s₁ s₂, (sig.contract A pre post wa N leak).pub s₁ s₂ → ∀ f ∈ inames c, s₁.syms f = s₂.syms f :=
    fun s₁ s₂ hp f hf => hsy s₁ s₂ hp f (CodeWalk.namesIn_iff.mp hnm f (by rwa [inames_walk]))
  refine ⟨VerifiedScrubbed.shared hA hM h hsat hn hm h16 h48 hrb hpost
    (Verified.agreeWithin hA (hM.verified hn h hsat) (by rwa [hsum]) (by rwa [hsum]) hsy'), ?_,
    fun s₁ s₂ hp f hf => hsy' s₁ s₂ hp f (by rwa [inames_scrubAllShared] at hf)⟩
  have := depth_scrubAllShared (rb := sig.retBits A.ptrBits) (c := c) h16
  omega_using [this, hd, hm]

end

/-! ## The theorems a registration binds -/

/-- `r`'s code with the shared cleanup of `m` bytes of stack, in its frame
(`framed`), meets its contract `k'`, the registration's with 56 more bytes of
stack than `N ≥ m`, in constant time and returns without secret residue. -/
theorem sharedScrubbedAll {api : Api} (r : Unscrubbed api target) (m : Nat) {W N rb : Nat} {k' : Contract isa}
    (hpost : PostOut r.contract rb) (hs : sharedSide r.code m rb r.tables = true) (hsat : ∃ s, k'.pre s)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (N + 56) leak := by ppc_framed_sig)
    (hW : W ≤ N := by first | decide | (dsimp only; decide))
    (hm : m ≤ N := by first | decide | (dsimp only; decide)) (hb : retBitsOf r = rb := by rfl)
    (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framed (scrubAllShared rb m r.code)) k' rb := by
  obtain ⟨pre, post, leak, e, rfl⟩ := hk'
  have hv := r.verified
  have hF := frameAbiOf r hk
  have hM := (StackMono.abi.consts r.consts).tables api.sig r.tables
  replace hk := words_rabi r hk
  subst hb
  rw [e] at hv hpost
  obtain ⟨h, hd, hsy⟩ := VerifiedScrubbed.sharedAll (ScrubAbi.of r.consts api.sig r.tables) hM hv
    (hF.stackMono hk (Nat.le_add_right _ _) hsat) hW hm hs hpost
    (fun s₁ s₂ hp => tables_pub_syms (contract_pub hp))
  exact framed_keptS hF h hsy hk hd (hF.kept_of_scrubPost hk fun s u u' hp => hpost s u u' (hM.contractPre hW hp)) hsat

/-- `sharedScrubbedAll` of code that wipes its own frame
(`withStackScratchWiped bytes reg words body`, with no frame inside it): the
shared cleanup clears the registers alone. -/
theorem sharedScrubbedWiped {api : Api} (r : Unscrubbed api target) (bytes : Nat) (reg : Reg) (words : Nat)
    (body : Prog isa) {W rb : Nat} {k' : Contract isa}
    (hc : r.code = withStackScratchWiped bytes reg words body) (hpost : PostOut r.contract rb)
    (hs : sharedWipedSide body bytes words rb = true) (hsat : ∃ s, k'.pre s)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (W + 56) leak := by ppc_framed_sig)
    (hst : bytes ≤ W := by first | decide | (dsimp only; decide)) (hb : retBitsOf r = rb := by rfl)
    (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framed (scrubAllShared rb 0 r.code)) k' rb := by
  obtain ⟨pre, post, leak, e, rfl⟩ := hk'
  simp only [sharedWipedSide, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, depthK_eq, Nat.beq_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hw⟩, hic⟩, hd⟩, hrb⟩ := hs
  have hic := icallFree_of_namesIn hic
  have sh : WipedShape r.code W := ⟨bytes, reg, words, body, hc, ⟨hB1, hB2, hB3⟩, hw, hic, hd, hst⟩
  have hv := r.verified
  have hA := ScrubAbi.of r.consts api.sig r.tables
  have hF := frameAbiOf r hk
  have hM := (StackMono.abi.consts r.consts).tables api.sig r.tables
  replace hk := words_rabi r hk
  subst hb
  rw [e] at hv hpost
  have hdep : r.code.ppc64leDepth = bytes := by
    rw [hc]
    simp only [withStackScratchWiped, withStackScratch, Code.ppc64leDepth, frameBytes, hd]
    omega_using []
  have hin : inames r.code = [] := by
    refine inames_of_icallFree ?_
    rw [hc]; simp [withStackScratchWiped, withStackScratch, icallFree, hic]
  have h := VerifiedScrubbed.shared (m := 0) hA hM hv (hF.stackMono hk (Nat.le_add_right _ _) hsat) (Nat.le_refl _)
    (Nat.zero_le _) rfl (.inl rfl) hrb hpost (WipedShape.agree hA hv sh)
  exact framed_keptS hF h (fun s₁ s₂ _ f hf => by rw [inames_scrubAllShared, hin] at hf; cases hf) hk
    (by have := depth_scrubAllShared (rb := retBitsOf r) (n := 0) (c := r.code) rfl; omega_using [this, hdep, hst])
    (hF.kept_of_scrubPost hk hpost) hsat

/-- `sharedScrubbedAll` of a function of which `k` arguments are on the stack,
all public (`framedArgsScrubbedAll`), with `argDrop k` more bytes of stack than
the larger of `r`'s and `m`. -/
theorem sharedArgsScrubbedAll {api : Api} {K : Nat → Contract isa} (r : Unscrubbed api target)
    (hl : LocalContract (abi.withTables api.sig r.tables) api.sig K) (m : Nat) {W rb N k : Nat}
    (hpost : PostOut r.contract rb) (hs : sharedSide r.code m rb r.tables = true) (hsat : ∃ s, (K N).pre s)
    (hr : r.contract = K W := by rfl)
    (hW : W + argDrop k ≤ N := by decide) (hm : m + argDrop k ≤ N := by decide)
    (hb : api.sig.retBits 64 = rb := by rfl)
    (hk : k = (api.sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (hpub : stackPub api.sig = true := by decide)
    (ht : tablesFit api.sig.params r.tables = true := by first | decide | (dsimp only; decide)) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framedArgs k (scrubAllShared rb m r.code)) (K N) rb := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + argDrop k := ⟨N - argDrop k, by omega_using [hW]⟩
  have hW := Nat.le_of_add_le_add_right hW
  have hm := Nat.le_of_add_le_add_right hm
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  have hA := ScrubAbi.plain.tables api.sig r.tables
  have hM := StackMono.abi.tables api.sig r.tables
  have hv := r.verified
  subst hb
  rw [hr, hK] at hv hpost
  rw [hK] at hsat ⊢
  obtain ⟨h, hd, hsy⟩ := VerifiedScrubbed.sharedAll hA hM hv
    (hsat.elim fun s h => ⟨s, hM.contractPre (Nat.le_add_right _ _) h⟩) hW hm (by rw [hA.ptrBits]; exact hs)
    (by rw [hA.ptrBits]; exact hpost) (fun s₁ s₂ hp => tables_pub_syms (contract_pub hp))
  rw [hA.ptrBits] at h hd hsy
  exact framedArgs_kept h hloc ht hsy hd hk h0 hk' hpub hsat

end VG.PPC64LE.Scrub
