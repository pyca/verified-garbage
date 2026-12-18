module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSaved
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
public import VerifiedGarbage.Proof.Framework.X86_64.TableFill
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG

/-!
# Cleanups of code that calls functions of public address, in a frame that saves `rbp` (x86-64)

`verifiedScrubbedAllFns` and `verifiedScrubbedSlottedR` with the function,
cleanup included, in a frame that saves `rbp` (`Impl.Save.X86_64.withSave`):
the calling convention with functions of public address (`Abi.withFns`) is
one the save frame takes (`SaveAbi.fns`), and the code calls indirectly only
those functions, whose addresses two runs that agree on what is public agree
on.
-/

@[expose] public section

namespace VG.X86_64

theorem SaveAbi.fns {A : Abi isa} (hS : SaveAbi A) (fs : List String) : SaveAbi (A.withFns fs) := by
  cases fs with
  | nil => exact hS
  | cons f fs =>
    exact ⟨hS.rd, hS.wf, fun rs s₁ s₂ h => ⟨hS.pub rs s₁ s₂ h.1, fun g hg => by
      rw [fnAddr_saveIn0, fnAddr_saveIn0]; exact h.2 g hg⟩, hS.mono⟩

namespace Scrub

open VG.Impl.Scrub.X86_64

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {x : String} {xs : List String}

/-- `verifiedScrubbedAllFns` in a frame that saves `rbp`. -/
theorem verifiedScrubbedAllFnsS {lm : Nat} {c : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak))
    (hpost : PostOut (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : ∀ n ∈ UpperLock.inames c, n ∈ x :: xs)
    (hsat : ∃ s, (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + 8) leak).pre s)
    (hk : (sig.words abi.ptrBits).length ≤ 6)
    (hb : sig.retBits 64 = rb := by rfl) (hl : litSide stack rb = true := by decide)
    (hst : stack + 16 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubAll v rb stack c lm))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + 8) leak) rb := by
  have h' := verifiedScrubbedAllFns (lm := lm) v h hpost hsp hd hlv hmx hin hb hl
  subst hb
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  exact VerifiedScrubbed.saveRbp (scrubAbi_fns x xs) (SaveAbi.plain.fns _) h' (scrubKs_spSafe hsp) hpost hsat hk
    hst (scrubKs_depth_of hd hl'.1.1.2) fun s₁ s₂ hp n hn =>
      fns_pub hp n (hin n (by unfold scrubAll at hn; rwa [scrubKs_inames_eq] at hn))

end

open VG.Impl.ForwardCall.X86_64 (forwardAt) in
/-- `verifiedScrubbedSlottedR` in a frame that saves `rbp`. -/
theorem verifiedScrubbedSlottedRS {lm : Nat} {name x : String} {xs : List String} {c c' : Prog isa} (v : VecLevel) {rb : Nat}
    {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {j bytes : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs j (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hln : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s)
    (hsat' : ∃ s, (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 8) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hst' : stack + bytes + 8 + 16 ≤ 2 ^ 64)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide) :
    VerifiedScrubbed target
      (Impl.Save.X86_64.withSave [.rbp] (scrubAll v rb (stack + bytes + 8) (forwardAt bytes j (x :: xs) name c') lm))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 8) leak) rb := by
  have h' := verifiedScrubbedSlottedR (lm := lm) (name := name) v h hc hsp hside hk hln hb hst hpre hpost hpostOut hsat hleak hrb hl
  subst hrb
  have hside' := hside
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside'
  obtain ⟨⟨hd, -⟩, hn⟩ := hside'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hsp' : c'.all (fun i => !isa.writesSp i) = true := hc.all (fun _ => rfl) hsp
  refine VerifiedScrubbed.saveRbp (scrubAbi_fns x xs) (SaveAbi.plain.fns _) h'
    (scrubKs_spSafe (forwardAt_spSafe hsp')) (PostOut.withFns (postOut_of_local_pre ScrubAbi.plain hpostOut))
    hsat' hk hst' (scrubKs_depth_of ?_ hl'.1.1.2) fun s₁ s₂ hp n hn' => fns_pub hp n ?_
  · simp only [forwardAt, Code.x86_64Depth, hc.depth, Instr.frameBytes]
    omega
  · unfold scrubAll at hn'
    rw [scrubKs_inames_eq] at hn'
    have := hc.inames hn n (by simpa [forwardAt, UpperLock.inames] using hn')
    simpa [slotOffs, List.mem_map, Function.comp_def] using this

/-- `verifiedScrubbedAllUpFill` in a frame that saves `rbp`. -/
theorem verifiedScrubbedAllUpFillS {lm : Nat} {api : Api} (r : Unscrubbed api target) {a : Prog isa} {m : Nat}
    {N : List String} {stack rb : Nat}
    (hpost : PostOut r.contract (retBitsOf r)) (hf : TFill m N a r.code)
    (hN : ∀ f ∈ N, f ∈ tableFns r.tables)
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl)
    (ha : stubUp a stack = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    (hsf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack := by save_facts)
    {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubAll .sse rb stack r.code lm)) kc rb := by
  subst hkc
  have h := verifiedScrubbedAllUpFill (lm := lm) r hpost hf hN hn hb ha hl
  subst hn hb
  have ha' := ha
  simp only [stubUp, lvAll_one, Bool.and_eq_true, decide_eq_true_eq] at ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hic : tablesCall r.code r.tables = true := by
    unfold tablesCall
    exact List.all_eq_true.mpr fun f hf' => decide_eq_true (hN f (hf.inames f hf'))
  exact Unscrubbed.saved r h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_le ha'.1.1) hl'.1.1.2) (scrubKs_inames_eq ..) hic hpost hsf

/-! ## Witnesses with more stack

A state that meets a contract with `n` bytes of stack meets it with `m`
bytes once the calling convention's own conditions on the stack hold
(`hup`) and `Sig.check` of the contract with `m` bytes holds of it: so the
witness of a function's contract (`Verified`'s satisfiability) gives the
witness of its contract in a frame that saves `rbp`, without proving its
precondition again. -/

/-- `Sig.contract`'s precondition with `m` bytes of stack from that with
`n` bytes, the calling convention's well-formedness with `m` bytes, and
`Sig.check` with `m` bytes. -/
theorem contract_pre_up {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {n m : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {leak' : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract A pre post wa n leak).pre s)
    (hup : A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) n s →
      A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) m s)
    (hc : Sig.check A sig wa m s = true) :
    (sig.contract A pre post wa m leak').pre s := by
  refine Sig.contract_pre_of_check hc ?_
  simp only [Sig.contract] at h
  simp only [Sig.wfPre]
  split at h
  · exact h.elim
  · rename_i vals hv
    rw [hv]
    obtain ⟨hwf, -, -, -, -, -, hp⟩ := h
    refine ⟨hup hwf, ?_⟩
    cases e : A.alignsBufs
    · simp only [e, Bool.cond_false] at hp; exact hp
    · simp only [e, Bool.cond_true] at hp; exact hp.1

/-- x86-64's calling convention is well-formed with any stack that does
not wrap below the stack pointer. -/
theorem abi_wf_up {ws : List Nat} {n m : Nat} {s : State} (h : abi.wf ws n s)
    (hm : m ≤ (s.gpr .rsp).toNat) : abi.wf ws m s := by
  simp only [abi] at h ⊢
  split
  · cases m with
    | zero => trivial
    | succ k => exact hm
  · rename_i hl
    simp only [hl, ite_false] at h
    refine ⟨?_, h.2⟩
    cases m with
    | zero => trivial
    | succ k => exact hm

/-- `abi_wf_up` with the tables of constants `cs` and of functions `ts`
(`artAbi`): each table of constants is apart from the stack (`hcr`). -/
theorem artAbi_wf_up {cs : List (String × List (BitVec 64))} {sig : Sig}
    {ts : List (String × List FnTable)} {ws : List Nat} {n m : Nat} {s : State}
    (h : (artAbi cs sig ts).wf ws n s) (hm : m ≤ (s.gpr .rsp).toNat)
    (hcr : (Abi.constRegions s.syms cs).all (fun t => (abi.reserved m s).all (Region.sep t)) = true) :
    (artAbi cs sig ts).wf ws m s := by
  have hc : (abi.withConsts cs).wf ws n s → (abi.withConsts cs).wf ws m s := by
    intro h
    cases cs with
    | nil => exact abi_wf_up h hm
    | cons c cs =>
      obtain ⟨hw, hd, hh, ht, ha⟩ := h
      refine ⟨abi_wf_up hw hm, hd, hh, fun t htm => ⟨(ht t htm).1, (ht t htm).2.1, fun r hr => ?_⟩, ha⟩
      simp only [List.all_eq_true] at hcr
      exact Region.disjoint_of_sep (hcr t htm r hr)
  cases ts with
  | nil => exact hc h
  | cons t ts => exact ⟨hc h.1, h.2⟩

/-- `contract_pre_up` under an artifact's calling convention (`artAbi`):
`Sig.check`, the stack below the stack pointer and the tables of constants
apart from it, by evaluation. -/
theorem artAbi_pre_up {cs : List (String × List (BitVec 64))} {sig : Sig}
    {ts : List (String × List FnTable)} {pre : Curry (sig.words (artAbi cs sig ts).ptrBits) (Mem → Prop)}
    {post : sig.Post (artAbi cs sig ts).ptrBits} {wa : Bool} {n m : Nat}
    {leak leak' : Option (Curry (sig.words (artAbi cs sig ts).ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract (artAbi cs sig ts) pre post wa n leak).pre s)
    (hc : (Sig.check (artAbi cs sig ts) sig wa m s && decide (m ≤ (s.gpr .rsp).toNat) &&
      (Abi.constRegions s.syms cs).all (fun t => (abi.reserved m s).all (Region.sep t))) = true) :
    (sig.contract (artAbi cs sig ts) pre post wa m leak').pre s := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact contract_pre_up h (fun hw => artAbi_wf_up hw hc.1.2 hc.2) hc.1.1

/-- `artAbi_pre_up` from regions: a state that meets a contract with `n`
bytes of stack meets it with `m` bytes if the `m` bytes below its stack
pointer are apart from each region it reads or writes (`s.rd`, `s.wr`, which
the contract makes its buffers and tables), so that a witness whose regions
are terms (not evaluated) gives the witness with more stack. -/
theorem artAbi_pre_up_regs {cs : List (String × List (BitVec 64))} {sig : Sig}
    {ts : List (String × List FnTable)} {pre : Curry (sig.words (artAbi cs sig ts).ptrBits) (Mem → Prop)}
    {post : sig.Post (artAbi cs sig ts).ptrBits} {wa : Bool} {n m : Nat}
    {leak leak' : Option (Curry (sig.words (artAbi cs sig ts).ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract (artAbi cs sig ts) pre post wa n leak).pre s)
    (hm : m ≤ (s.gpr .rsp).toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, (⟨s.gpr .rsp - BitVec.ofNat 64 m, m⟩ : Region).Disjoint r) :
    (sig.contract (artAbi cs sig ts) pre post wa m leak').pre s := by
  have hrdA : ∀ r ∈ (artAbi cs sig ts).rd s, r ∈ s.rd := by
    intro r hr
    cases cs with
    | nil => cases ts <;> exact hr
    | cons c cs => cases ts <;> exact List.mem_of_mem_take hr
  have hwrA : (artAbi cs sig ts).wr s = s.wr := by
    cases cs <;> cases ts <;> rfl
  have hresA : (artAbi cs sig ts).reserved m s = ⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) m := by
    cases cs <;> cases ts <;> rfl
  have hresN : (artAbi cs sig ts).reserved n s = ⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) n := by
    cases cs <;> cases ts <;> rfl
  have hst : ∀ r ∈ stackBelow (s.gpr .rsp) m, ∀ q ∈ s.rd ++ s.wr, r.Disjoint q := by
    intro r hr q hq
    cases m with
    | zero => simp [stackBelow] at hr
    | succ k =>
      simp only [stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact hd q hq
  -- the stack is apart from the tables of constants, which the state reads
  have hwf : (artAbi cs sig ts).wf ((sig.words (artAbi cs sig ts).ptrBits).map (·.bits (artAbi cs sig ts).ptrBits)) n s →
      (artAbi cs sig ts).wf ((sig.words (artAbi cs sig ts).ptrBits).map (·.bits (artAbi cs sig ts).ptrBits)) m s := by
    intro hw
    have hc : ∀ {ws}, (abi.withConsts cs).wf ws n s → (abi.withConsts cs).wf ws m s := by
      intro ws hw
      cases cs with
      | nil => exact abi_wf_up hw hm
      | cons c cs =>
        obtain ⟨hw0, hdr, hh, ht, ha⟩ := hw
        refine ⟨abi_wf_up hw0 hm, hdr, hh, fun t htm => ⟨(ht t htm).1, (ht t htm).2.1, fun r hr => ?_⟩, ha⟩
        have htr : t ∈ s.rd := by
          have : t ∈ (abi.rd s).drop ((abi.rd s).length - (c :: cs).length) := by
            rw [hdr]; exact htm
          exact List.mem_of_mem_drop this
        simp only [abi, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact (ht t htm).2.2 _ (List.mem_cons_self ..)
        · exact (hst r hr t (List.mem_append_left _ htr)).symm
    cases ts with
    | nil => exact hc hw
    | cons t ts => exact ⟨hc hw.1, hw.2⟩
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · rename_i vals hv
    try rw [hv]
    obtain ⟨hw, hrd, hwr, hpw, hres, hb, hp⟩ := h
    refine ⟨hwf hw, hrd, hwr, hpw, ?_, hb, hp⟩
    intro r hr a ha
    rw [hresA] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hres _ (by rw [hresN]; exact List.mem_cons_self ..) a ha
    · refine hst r hr a.1 ?_
      cases e : a.2
      · refine List.mem_append_left _ (hrdA _ ?_)
        rw [hrd]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [e]⟩, rfl⟩
      · refine List.mem_append_right _ ?_
        rw [← hwrA, hwr]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [e]⟩, rfl⟩

/-- `contract_pre_up` with functions of public address (`Abi.withFns`). -/
theorem withFns_pre_up {fs : List String} {sig : Sig}
    {pre : Curry (sig.words (abi.withFns fs).ptrBits) (Mem → Prop)}
    {post : sig.Post (abi.withFns fs).ptrBits} {wa : Bool} {n m : Nat}
    {leak leak' : Option (Curry (sig.words (abi.withFns fs).ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract (abi.withFns fs) pre post wa n leak).pre s)
    (hc : (Sig.check (abi.withFns fs) sig wa m s && decide (m ≤ (s.gpr .rsp).toNat)) = true) :
    (sig.contract (abi.withFns fs) pre post wa m leak').pre s := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  refine contract_pre_up h (fun hw => ?_) hc.1
  cases fs with
  | nil => exact abi_wf_up hw hc.2
  | cons f fs => exact abi_wf_up hw hc.2

/-- `SaveFacts` of an `Api` whose contracts are one `Sig.contract`
(`contract_eq_of`), from a witness of its contract (`hsat`). -/
theorem SaveFacts.of_sat {A : Abi isa} {api : Api}
    {pre : {M : ISA} → (A : Abi M) → Curry (api.sig.words A.ptrBits) (Mem → Prop)}
    {post : {M : ISA} → (A : Abi M) → api.sig.Post A.ptrBits}
    {leak : {M : ISA} → (A : Abi M) → Option (Curry (api.sig.words A.ptrBits) (Mem → List Nat))}
    (hc : api.contracts = some (fun {M} (A : Abi M) n =>
      api.sig.contract A (pre A) (post A) api.writeArgs n (leak A) : Contracts))
    {stack : Nat} (hk : (api.sig.words A.ptrBits).length ≤ 6) (hr : stack + 16 ≤ 2 ^ 64)
    (hsat : ∃ s, (api.contract A (stack + 8)).pre s) : SaveFacts A api stack :=
  ⟨⟨_, _, _, contract_eq_of hc A⟩, hk, hr, hsat⟩

/-- `SelScrub.scrubbed` in a frame that saves `rbp`. -/
theorem SelScrub.scrubbedS {lm : Nat} {api : Api} (r : Unscrubbed api target) {n rb : Nat}
    (a : SelScrub api.sig n rb r.code) (hpost : PostOut r.contract (retBitsOf r))
    (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl) (ht : r.tables = [] := by rfl)
    (hf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack := by save_facts)
    {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubSel a.level rb n a.runs r.code lm)) kc rb := by
  subst hkc
  have h' := SelScrub.scrubbed (lm := lm) r a hpost hn hb ht
  subst hn hb
  have hs := a.side
  rw [← ht] at hs
  exact Unscrubbed.saved r h' (scrubKs_spSafe r.spSafe) (scrubKs_depth hs) (scrubKs_inames_eq ..)
    (tablesCall_of_side hs) hpost hf

/-- `verifiedScrubbedAllFillG` in a frame that saves `rbp`. -/
theorem verifiedScrubbedAllFillGS {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb : Nat}
    (hpost : PostOut r.contract (retBitsOf r)) (hf : FillG k n a r.code)
    (hks : ks ≤ k) (hk : k ≤ v.level) (ts : List (String × List FnTable) := [])
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl) (htb : r.tables = ts := by rfl)
    (ha : stubSideG a ks n stack ts = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    (hsf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack := by save_facts)
    {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubAll v rb stack r.code lm)) kc rb := by
  subst hkc
  have h := verifiedScrubbedAllFillG (lm := lm) r v hpost hf hks hk ts hn hb htb ha hl
  subst hn hb htb
  have ha' := ha
  simp only [stubSideG, ble_depthGK, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha'
  obtain ⟨⟨hd, -⟩, ht⟩ := ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hic : tablesCall r.code r.tables = true := by rw [tablesCall, hf.inames_eq]; exact ht
  exact Unscrubbed.saved r h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_le hd) hl'.1.1.2) (scrubKs_inames_eq ..) hic hpost hsf

end Scrub

end VG.X86_64
