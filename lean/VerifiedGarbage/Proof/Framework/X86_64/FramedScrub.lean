module

public import VerifiedGarbage.Proof.Framework.X86_64.Framed
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.SigRfl
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
public import VerifiedGarbage.Proof.Framework.X86_64.TableFill
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# A function with its cleanup, in a frame with a record (x86-64)

`framedKs`: a function's code with its cleanup (`scrubKs`, and so `scrubAll`
and `scrubSel`), verified for its contract with `stack` bytes of stack, is
verified as `framed` runs it, with 16 more: the cleanup runs inside the
frame, which keeps the record that a profiler follows (`push rbp; mov rbp,
rsp`) for the whole function.
-/

@[expose] public section

namespace VG.X86_64.Scrub

open VG.Impl.Scrub.X86_64 VG.Impl.Frame.X86_64

/-! ## What the cleanup adds to the code -/

theorem chunksAux_sum : ∀ f n, n ≤ 4080 * f → (chunksAux f n).sum = n
  | 0, n, h => by have : n = 0 := by omega
                  subst this; rfl
  | f + 1, 0, _ => rfl
  | f + 1, n + 1, h => by
    simp only [chunksAux]
    split
    · simp
    · rw [List.sum_cons, chunksAux_sum f _ (by omega)]; omega

theorem chunksA_sum (n : Nat) : (chunksA n).sum = n := by
  unfold chunksA chunks
  split
  · exact chunksAux_sum _ _ (by omega)
  · rw [List.sum_cons, chunksAux_sum _ _ (by omega)]; omega

theorem zeroRuns_depth (lm : Nat) (w : Bool) (ks : List Nat) (off base : Nat) :
    ∀ f k, (zeroRuns lm w ks off base f k).x86_64Depth = 0 ∧ UpperLock.inames (zeroRuns lm w ks off base f k) = []
  | 0, k => ⟨rfl, rfl⟩
  | f + 1, k => by
    have ih := zeroRuns_depth lm w ks off base f
    simp only [zeroRuns]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · simp only [Code.x86_64Depth, UpperLock.inames, zeroLoop, (ih _).1, (ih _).2]; exact ⟨rfl, rfl⟩
      · simp only [Code.x86_64Depth, UpperLock.inames, (ih _).1, (ih _).2]; exact ⟨rfl, rfl⟩

theorem chunk_depth (lm : Nat) (lp w : Bool) (ks : List Nat) (off b : Nat) :
    (chunk lm lp w ks off b).x86_64Depth = 0 ∧ UpperLock.inames (chunk lm lp w ks off b) = [] := by
  unfold chunk
  split
  · obtain ⟨h₁, h₂⟩ := zeroRuns_depth lm w ks off (b % 16) (b / 16) (b / 16)
    simp only [Code.x86_64Depth, UpperLock.inames, h₁, h₂]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem wipe_depth (lm : Nat) (lp w : Bool) (ks : List Nat) :
    ∀ cs, (wipe lm lp w ks cs).x86_64Depth = cs.sum ∧ UpperLock.inames (wipe lm lp w ks cs) = []
  | [] => ⟨rfl, rfl⟩
  | b :: bs => by
    obtain ⟨h₁, h₂⟩ := wipe_depth lm lp w ks bs
    obtain ⟨h₃, h₄⟩ := chunk_depth lm lp w ks bs.sum b
    simp only [wipe, Code.x86_64Depth, UpperLock.inames, h₁, h₂, h₃, h₄, Instr.frameBytes, List.sum_cons]
    exact ⟨by omega, rfl⟩

theorem kSeq_depth (c : Prog isa) : ∀ kc, (kSeq c kc).x86_64Depth = c.x86_64Depth ∧
    UpperLock.inames (kSeq c kc) = UpperLock.inames c
  | [] => ⟨rfl, rfl⟩
  | _ :: _ => by simp [kSeq, Code.x86_64Depth, UpperLock.inames]

/-- The cleanup's frames are within the stack it wipes, and it calls nothing. -/
theorem scrubKs_depth {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c : Prog isa}
    (hd : c.x86_64Depth ≤ n) :
    (scrubKs v rb n ks c (lm := lm)).x86_64Depth ≤ n ∧
      UpperLock.inames (scrubKs v rb n ks c (lm := lm)) = UpperLock.inames c := by
  obtain ⟨h₁, h₂⟩ := kSeq_depth (scrubWith v rb xregs (psOf ks) (gsAll ks) ks (chunksA n) c .avx lm) (kRegsOf c)
  obtain ⟨h₃, h₄⟩ := wipe_depth lm ((gsAll ks).contains .rcx) v.wide ks (chunksA n)
  unfold scrubKs
  rw [h₁, h₂]
  simp only [scrubWith, scrubTail, Code.x86_64Depth, UpperLock.inames, mxFix, h₃, h₄, chunksA_sum,
    List.append_nil]
  exact ⟨by omega, trivial⟩

theorem framed_spSafe {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (framed c).all (fun i => !isa.writesSp i) = true := by
  simp only [framed, Code.all, h, List.all_cons, List.all_nil]
  decide

/-! ## The function in a frame with a record -/

/-- `framed_scrubbedS` of a registration's code with its cleanup, whose
contract with 16 more bytes of stack some state meets. -/
theorem framedKs {lm : Nat} {api : Api} (r : Unscrubbed api target) {v : VecLevel} {rb n : Nat}
    {ks : List Nat}
    {pre : Curry (api.sig.words ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits) (Mem → Prop)}
    {post : api.sig.Post ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits}
    {leak : Option (Curry (api.sig.words ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits)
      (Mem → List Nat))}
    (he : r.contract = api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
      api.writeArgs r.stack leak)
    (h : VerifiedScrubbed target (scrubKs v rb n ks r.code (lm := lm)) r.contract rb)
    (hpost : PostOut r.contract rb) (hd : r.code.x86_64Depth ≤ r.stack) (hn : r.stack = n)
    (hic : tablesCall r.code r.tables = true) (hk : (api.sig.words 64).length ≤ 6)
    (hsat : ∃ s, (api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
      api.writeArgs (n + 16) leak).pre s)
    (h64 : n + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target (framed (scrubKs v rb n ks r.code (lm := lm)))
      (api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
        api.writeArgs (n + 16) leak) rb := by
  subst hn
  rw [he] at h hpost
  obtain ⟨hdep, hin⟩ := scrubKs_depth (v := v) (rb := rb) (ks := ks) (lm := lm) hd
  refine framed_scrubbedS (FrameAbi.of r.consts api.sig hk r.tables) h (fun s₁ s₂ hp f hf => ?_)
    (by rw [Abi.ptrBits_withTables, Abi.ptrBits_withConsts]; exact hk)
    (SpSafe.of_all (scrubKs_spSafe r.spSafe)) hdep hpost hsat h64
  rw [hin] at hf
  have := List.all_eq_true.mp hic f hf
  simp only [decide_eq_true_eq] at this
  exact tables_pub_syms hp f this

/-! ## The cleanups the registrations' proofs use, in a frame with a record -/

theorem scrubSideG_facts {c : Prog isa} {stack rb : Nat} {v : VecLevel} {vec : Bool} {ks cs : List Nat}
    {gs : List Reg} {ts : List (String × List FnTable)} (hs : scrubSideG c stack rb v vec ks cs gs ts = true) :
    c.x86_64Depth ≤ stack ∧ tablesCall c ts = true := by
  simp only [scrubSideG, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.ble_eq,
    depthK_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hall⟩ := hs
  exact ⟨hd, (of_sidesB hall).2.2⟩

/-- `verifiedScrubbedAll` in a frame with a record. -/
theorem framedAll {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {n rb : Nat}
    {pre : Curry (api.sig.words ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits) (Mem → Prop)}
    {post : api.sig.Post ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits}
    {leak : Option (Curry (api.sig.words ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits)
      (Mem → List Nat))}
    (hpost : PostOut r.contract (retBitsOf r))
    (hsat : ∃ s, (api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
      api.writeArgs (n + 16) leak).pre s)
    (hs : scrubSideG r.code r.stack (retBitsOf r) v true (wipeKs (chunksA r.stack)) (chunksA r.stack)
      (gsAll (wipeKs (chunksA r.stack))) r.tables = true := by
      (try dsimp only [VG.X86_64.Scrub.retBitsOf]); lit_decide)
    (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl)
    (he : r.contract = api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
      api.writeArgs r.stack leak := by sig_rfl)
    (hk : (api.sig.words 64).length ≤ 6 := by decide) (h64 : n + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (framed (scrubAll v rb n r.code (lm := lm)))
      (api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
        api.writeArgs (n + 16) leak) rb := by
  have h := verifiedScrubbedAll (lm := lm) r v hpost hs hn hb
  obtain ⟨hd, hic⟩ := scrubSideG_facts hs
  subst hb
  exact framedKs r he h hpost hd hn hic hk hsat h64

/-- `verifiedScrubbedAllUpFill` in a frame with a record. -/
theorem framedAllUpFill {lm : Nat} {api : Api} (r : Unscrubbed api target) {a : Prog isa} {m : Nat}
    {N : List String} {stack rb : Nat}
    {pre : Curry (api.sig.words ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits) (Mem → Prop)}
    {post : api.sig.Post ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits}
    {leak : Option (Curry (api.sig.words ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits)
      (Mem → List Nat))}
    (hpost : PostOut r.contract (retBitsOf r)) (hf : TFill m N a r.code)
    (hN : ∀ f ∈ N, f ∈ tableFns r.tables)
    (hsat : ∃ s, (api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
      api.writeArgs (stack + 16) leak).pre s)
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl)
    (ha : stubUp a stack = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    (he : r.contract = api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
      api.writeArgs r.stack leak := by sig_rfl)
    (hk : (api.sig.words 64).length ≤ 6 := by decide) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (framed (scrubAll .sse rb stack r.code (lm := lm)))
      (api.sig.contract ((abi.withConsts r.consts).withTables api.sig r.tables) pre post
        api.writeArgs (stack + 16) leak) rb := by
  have h := verifiedScrubbedAllUpFill (lm := lm) r hpost hf hN hn hb ha hl
  have ha' := ha
  simp only [stubUp, lvAll_one, Bool.and_eq_true, decide_eq_true_eq] at ha'
  have hic : tablesCall r.code r.tables = true := by
    unfold tablesCall
    exact List.all_eq_true.mpr fun f hf' => decide_eq_true (hN f (hf.inames f hf'))
  subst hb
  exact framedKs r he h hpost (hn ▸ Nat.le_trans hf.depth_le ha'.1.1) hn hic hk hsat h64

/-- What `framed_scrubKs` needs of code that `calleeSide` checks. -/
theorem calleeSide_facts {c : Prog isa} {k n : Nat} (h : calleeSide c k n = true) :
    c.x86_64Depth ≤ n ∧ (UpperLock.inames c).isEmpty = true := by
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.2⟩

/-- What `framed_scrubKs` needs of code generic over the implementations it
calls (`Fill k n a b`), from `stubSide` of its code with a stub. -/
theorem fill_facts {ks k : Nat} {n : String → Nat} {a b : Prog isa} {stack : Nat} (hf : Fill k n a b)
    (ha : stubSide a ks n stack [] = true) :
    b.x86_64Depth ≤ stack ∧ (UpperLock.inames b).isEmpty = true := by
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hd, -⟩, ht⟩ := ha
  refine ⟨Nat.le_trans hf.depth_leH hd, ?_⟩
  rw [hf.inames_eq]
  unfold tablesCall at ht
  cases h : UpperLock.inames a with
  | nil => rfl
  | cons f fs =>
    rw [h] at ht
    simp [tableFns] at ht

/-- `framed_scrubbedS` of code with a cleanup `scrubKs` (`scrubAll`,
`scrubSel`), from its proof: the depth, the indirect calls and `SpSafe` of the
code without its cleanup. -/
theorem framed_scrubKsS {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {K K' : Contract isa}
    {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c C : Prog isa}
    (h : VerifiedScrubbed target C K rb)
    (hpost : PostOut K rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (hn : n ≤ stack)
    (hcs : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hC : C = scrubKs v rb n ks c (lm := lm) := by rfl)
    (hK : K = sig.contract A pre post wa stack leak := by sig_rfl)
    (hK' : K' = sig.contract A pre post wa (stack + 16) leak := by sig_rfl)
    (hF : FrameAbi A := by
      first | exact FrameAbi.plain | exact FrameAbi.consts _ | exact FrameAbi.of _ _ (by decide) _)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (framed C) K' rb := by
  subst hC hK hK'
  obtain ⟨hdep, hin⟩ := scrubKs_depth (v := v) (rb := rb) (ks := ks) (lm := lm) hd
  exact framed_scrubbedS hF h (by rw [hin]; exact hcs) hk (SpSafe.of_all (scrubKs_spSafe hsp))
    (Nat.le_trans hdep hn) hpost hsat h64

/-- `framed_scrubKsS` of code that calls nothing indirectly. -/
theorem framed_scrubKs {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {K K' : Contract isa}
    {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c C : Prog isa}
    (h : VerifiedScrubbed target C K rb)
    (hpost : PostOut K rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (hn : n ≤ stack)
    (hi : (UpperLock.inames c).isEmpty = true)
    (hC : C = scrubKs v rb n ks c (lm := lm) := by rfl)
    (hK : K = sig.contract A pre post wa stack leak := by sig_rfl)
    (hK' : K' = sig.contract A pre post wa (stack + 16) leak := by sig_rfl)
    (hF : FrameAbi A := by
      first | exact FrameAbi.plain | exact FrameAbi.consts _ | exact FrameAbi.of _ _ (by decide) _)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (framed C) K' rb :=
  framed_scrubKsS h hpost hsp hd hn
    (fun _ _ _ _ hf => absurd (List.isEmpty_iff.mp hi ▸ hf) List.not_mem_nil) hC hK hK' hF hsat hk h64

end VG.X86_64.Scrub
