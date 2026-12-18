module

public import VerifiedGarbage.Proof.Framework.X86_64.Save
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# Cleanups in a frame that saves `rbp` (x86-64)

A function called from outside whose code writes `rbp` runs, cleanup
included, in a frame that saves it (`Impl.Save.X86_64.withSave [.rbp]`), so
that a walk of the stack from anywhere inside it finds its caller's `rbp`,
which libunwind needs to go on past it (`VerifiedScrubbed.saveRbp`). The
frame takes 8 bytes more of stack: the function's contract is its `Api`'s
for 8 bytes more than its code's.

`Unscrubbed.saved` puts the frame around any cleanup of an `Unscrubbed`
function, given what the cleanup's own theorem gives (its code's depth and
the functions it calls indirectly) and `SaveFacts` of the function's `Api`
under its artifact's calling convention, which `save_facts` proves of a
contract with no precondition beyond the calling convention's. The other
theorems are the shared cleanups' (`verifiedScrubbedAll`,
`verifiedScrubbedSel`, `verifiedScrubbedAllFill`) in the frame, each with
the cleanup's facts derived from what it already checks.
-/

@[expose] public section

namespace VG.X86_64.Scrub

open VG.X86_64 VG.Impl.Scrub.X86_64

/-- The calling convention of an artifact on x86-64 with the tables of
constants `cs` and of functions `ts`. -/
abbrev artAbi (cs : List (String × List (BitVec 64))) (sig : Sig) (ts : List (String × List FnTable)) :
    Abi isa :=
  (abi.withConsts cs).withTables sig ts

theorem artAbi_ptrBits (cs : List (String × List (BitVec 64))) (sig : Sig)
    (ts : List (String × List FnTable)) : (artAbi cs sig ts).ptrBits = 64 := by
  cases cs <;> cases ts <;> rfl

/-- The cleanup uses no more stack than the code it follows, if its granules
sum to the stack (`litSide`, `scrubSideG`): it wipes in frames that sum to
it. -/
theorem scrubKs_depth_of {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c : Prog isa}
    (hd : c.x86_64Depth ≤ n) (hcs : (chunksA n).sum = n) :
    (scrubKs v rb n ks c (lm := lm)).x86_64Depth ≤ n := by
  have hw := fun lp w => wipe_depth lm lp w ks (chunksA n)
  unfold scrubKs
  rw [kSeq_depth]
  simp only [scrubWith, scrubTail, mxFix, Code.x86_64Depth]
  have := hw ((gsAll ks).contains .rcx) v.wide
  omega_using [hd, this, hcs]

/-- The cleanup calls nothing indirectly: the code with it calls indirectly
what the code alone does. -/
theorem scrubKs_inames_eq (v : VecLevel) (rb n : Nat) (ks : List Nat) (c : Prog isa) (lm : Nat) :
    UpperLock.inames (scrubKs v rb n ks c (lm := lm)) = UpperLock.inames c := by
  unfold scrubKs
  rw [kSeq_inames]
  simp [scrubWith, scrubTail, mxFix, UpperLock.inames, wipe_inames]

theorem tablesCall_of_side {c : Prog isa} {n rb : Nat} {v : VecLevel} {vec : Bool}
    {ks cs : List Nat} {gs : List Reg} {ts : List (String × List FnTable)}
    (hs : scrubSideG c n rb v vec ks cs gs ts = true) : tablesCall c ts = true := by
  simp only [scrubSideG, Bool.and_eq_true] at hs
  exact (of_sidesB hs.2).2.2

theorem depth_of_side {c : Prog isa} {n rb : Nat} {v : VecLevel} {vec : Bool}
    {ks cs : List Nat} {gs : List Reg} {ts : List (String × List FnTable)}
    (hs : scrubSideG c n rb v vec ks cs gs ts = true) : c.x86_64Depth ≤ n := by
  simp only [scrubSideG, Bool.and_eq_true, Nat.ble_eq, depthK_eq] at hs
  exact hs.1.1.1.1.1.1.1.1

/-- An `Unscrubbed` function's code `c` with its cleanup, in a frame that
saves `rbp`, meets its `Api`'s contract for 8 bytes more of stack, in
constant time, and returns without secret residue: from the cleanup's
theorem (`h`) and facts of the code with it (that it does not write the
stack pointer, its depth, that it calls indirectly only what `r`'s code
does), and `SaveFacts` of the `Api` under the artifact's calling
convention. -/
theorem Unscrubbed.saved {api : Api} (r : Unscrubbed api target) {c : Prog isa} {rb rb' : Nat}
    (h : VerifiedScrubbed target c r.contract rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ r.stack)
    (hin : UpperLock.inames c = UpperLock.inames r.code) (hic : tablesCall r.code r.tables = true)
    (hpost : PostOut r.contract rb')
    (hf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] c)
      (api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8)) rb := by
  obtain ⟨⟨pre, post, leak, hu⟩, hk, hr, hsat⟩ := hf
  have e : r.contract = api.sig.contract (artAbi r.consts api.sig r.tables) pre post api.writeArgs
      r.stack leak := r.ofApi.trans (hu _)
  rw [e] at h hpost
  rw [hu] at hsat ⊢
  have hk' : (api.sig.words abi.ptrBits).length ≤ 6 := by
    have := artAbi_ptrBits r.consts api.sig r.tables
    simp only [this] at hk; exact hk
  have hsy := tablesCall_syms (r := r) hic (A := artAbi r.consts api.sig r.tables) (pre := pre)
    (post := post) (wa := api.writeArgs) (stack := r.stack + 8) (leak := leak) rfl
  rw [← hin] at hsy
  exact VerifiedScrubbed.saveRbp (ScrubAbi.of r.consts api.sig r.tables)
    (SaveAbi.of r.consts hk' r.tables) h hsp hpost hsat hk hr hd hsy

/-- `verifiedScrubbedAll` in a frame that saves `rbp`. -/
theorem verifiedScrubbedAllS {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {n rb : Nat}
    (hpost : PostOut r.contract (retBitsOf r))
    (hs : scrubSideG r.code r.stack (retBitsOf r) v true (wipeKs (chunksA r.stack)) (chunksA r.stack)
      (gsAll (wipeKs (chunksA r.stack))) r.tables = true := by
      (try dsimp only [VG.X86_64.Scrub.retBitsOf]); lit_decide)
    (hf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack := by save_facts)
    (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl)
    {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubAll v rb n r.code lm)) kc rb := by
  subst hkc
  have h := verifiedScrubbedAll (lm := lm) r v hpost hs hn hb
  subst hn
  exact Unscrubbed.saved r h (scrubKs_spSafe r.spSafe) (scrubKs_depth hs) (scrubKs_inames_eq ..)
    (tablesCall_of_side hs) hpost hf

/-- `verifiedScrubbedSel` in a frame that saves `rbp`. -/
theorem verifiedScrubbedSelS {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) (rs : List (Nat × Nat))
    {code : Prog isa} {n rb : Nat} (hpost : PostOut r.contract (retBitsOf r)) {pubs : List (Nat × Nat × Nat)}
    (hpub : RScrub.PubOk r.contract pubs) {h : VG.Taint.Hint RTaint.FT}
    (hc : (VG.Taint.check RTaint.rtaint (RScrub.init api.sig n pubs) code h).any
      (RScrub.resOkF · n (runKs rs) (chunksA n)) = true)
    (hs : scrubSideG r.code r.stack (retBitsOf r) v true (runKs rs) (chunksA r.stack)
      (gsAll (runKs rs)) r.tables = true := by
      (try dsimp only [VG.X86_64.Scrub.retBitsOf]); lit_decide)
    (hfit : RScrub.pubsFit api.sig pubs = true := by decide)
    (hf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack := by save_facts)
    (hcode : r.code = code := by rfl) (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl)
    {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubSel v rb n rs code lm)) kc rb := by
  subst hkc
  have h' := verifiedScrubbedSel (lm := lm) r v rs hpost hpub hc hs hfit hcode hn hb
  subst hcode hn
  exact Unscrubbed.saved r h' (scrubKs_spSafe r.spSafe) (scrubKs_depth hs) (scrubKs_inames_eq ..)
    (tablesCall_of_side hs) hpost hf

/-- `verifiedScrubbedAllFill` in a frame that saves `rbp`. -/
theorem verifiedScrubbedAllFillS {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb : Nat}
    (hpost : PostOut r.contract (retBitsOf r)) (hf : Fill k n a r.code)
    (hks : ks ≤ k) (hk : k ≤ v.level) (ts : List (String × List FnTable) := [])
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl) (htb : r.tables = ts := by rfl)
    (ha : stubSide a ks n stack ts = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    (hsf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack := by save_facts)
    {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubAll v rb stack r.code lm)) kc rb := by
  subst hkc
  have h := verifiedScrubbedAllFill (lm := lm) r v hpost hf hks hk ts hn hb htb ha hl
  subst hn hb htb
  have ha' := ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha'
  obtain ⟨⟨hd, -⟩, ht⟩ := ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hic : tablesCall r.code r.tables = true := by rw [tablesCall, hf.inames_eq]; exact ht
  exact Unscrubbed.saved r h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_leH hd) hl'.1.1.2) (scrubKs_inames_eq ..) hic hpost hsf

/-- Any function `c` called from outside, under its artifact's calling
convention with the tables of constants `cs` and of functions `ts`, in a
frame that saves `rbp`: from its theorem (`h`, a cleanup's in any form), the
`PostOut` of its contract, `SaveFacts` of its `Api`, and facts of its code:
it does not write the stack pointer, its depth, and that it calls indirectly
only functions of its tables (`tablesCall`). -/
theorem savedArt {api : Api} {cs : List (String × List (BitVec 64))}
    {ts : List (String × List FnTable)} {c : Prog isa} {S rb rb' : Nat}
    (h : VerifiedScrubbed target c (api.contract (artAbi cs api.sig ts) S) rb)
    (hpost : PostOut (api.contract (artAbi cs api.sig ts) S) rb')
    (hf : SaveFacts (artAbi cs api.sig ts) api S)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hd : c.x86_64Depth ≤ S := by lit_decide)
    (hic : tablesCall c ts = true := by lit_decide) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] c)
      (api.contract (artAbi cs api.sig ts) (S + 8)) rb := by
  obtain ⟨⟨pre, post, leak, hu⟩, hk, hr, hsat⟩ := hf
  rw [hu] at h hpost hsat ⊢
  have hk' : (api.sig.words abi.ptrBits).length ≤ 6 := by
    have := artAbi_ptrBits cs api.sig ts
    simp only [this] at hk; exact hk
  have hsy : ∀ s₁ s₂, (api.sig.contract (artAbi cs api.sig ts) pre post api.writeArgs (S + 8) leak).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n := by
    intro s₁ s₂ hp n hn
    have := List.all_eq_true.mp hic n hn
    simp only [decide_eq_true_eq] at this
    exact tables_pub_syms (contract_pub hp) n this
  exact VerifiedScrubbed.saveRbp (ScrubAbi.of cs api.sig ts) (SaveAbi.of cs hk' ts) h hsp hpost hsat hk hr hd hsy

end VG.X86_64.Scrub

namespace VG.X86_64

open VG.X86_64.Scrub

/-- The address of the `j`th function of a witness. -/
def fnAt (j : Nat) : Addr := BitVec.ofNat 64 (2 ^ 61 + 64 * j)

/-- The functions of the tables `ts`. -/
def artFns (ts : List (String × List FnTable)) : List String := ts.flatMap fun t => t.2.flatMap (·.fns)

/-- A witness's addresses of the statics: the tables of constants `cs` at
`constsAt i` for the `i`th, the functions `fns` at `fnAt j` for the `j`th. -/
def artSyms (cs : List (String × List (BitVec 64))) (fns : List String) (n : String) : Addr :=
  if (cs.map (·.1)).contains n then constsAt (cs.findIdx (·.1 == n)) else fnAt (fns.idxOf n)

/-- `satRegsV` with the witness's statics. -/
def satArt0 (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64)))
    (ts : List (String × List FnTable)) : State :=
  { satRegsV sig ints with syms := artSyms cs (artFns ts) }

/-- The first table of each parameter of `ts`, at its argument. -/
def tableBlocks (sig : Sig) (ts : List (String × List FnTable)) (s : State) :
    List (Addr × List (BitVec 64)) :=
  ts.filterMap fun t => match Sig.wordIndex sig.params t.1, t.2 with
    | some k, T :: _ => some ((regArgs sig s).getD k 0, T.words isa s)
    | _, _ => none

/-- The blocks of a witness: its tables of constants, then of functions. -/
def artBlocks (sig : Sig) (cs : List (String × List (BitVec 64))) (ts : List (String × List FnTable))
    (s : State) : List (Addr × List (BitVec 64)) :=
  cs.map (fun c => (s.syms c.1, c.2)) ++ tableBlocks sig ts s

/-- A witness of a contract of an artifact with the tables of constants `cs`
and of functions `ts`: `satRegsV`, the tables in its memory, read-only after
its buffers: the lists of its parameters (the regions of its tables of
functions), then its tables of constants. -/
def satArt (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64)))
    (ts : List (String × List FnTable)) : State :=
  let s0 := satArt0 sig ints cs ts
  let m := blocksMem (artBlocks sig cs ts s0)
  { s0 with
    mem := m
    rd := s0.rd ++ Sig.lists 64 m sig.params (regArgs sig s0) ++ Abi.constRegions s0.syms cs }

/-- What `artAbi` states of the tables, of `satArt`, by evaluation. -/
def artOk (sig : Sig) (cs : List (String × List (BitVec 64))) (ts : List (String × List FnTable))
    (stack : Nat) (s : State) : Bool :=
  blocksOk (artBlocks sig cs ts s) &&
    (Abi.constRegions s.syms cs).all (fun t =>
      decide (t.base.toNat + t.len ≤ 2 ^ 64) && s.wr.all (Region.sep t) &&
        (abi.reserved stack s).all (Region.sep t) && decide (t.base.toNat % 64 = 0)) &&
    ts.all (fun t => (Sig.wordIndex sig.params t.1).isSome && !t.2.isEmpty) &&
    decide ((artFns ts).Pairwise fun f g => f ≠ g → s.syms f ≠ s.syms g)

theorem satArt_gpr (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64)))
    (ts : List (String × List FnTable)) : (satArt sig ints cs ts).gpr = (satRegsV sig ints).gpr := rfl

theorem satArt_syms (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64)))
    (ts : List (String × List FnTable)) :
    (satArt sig ints cs ts).syms = (satArt0 sig ints cs ts).syms := rfl

theorem satArt_regArgs (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64)))
    (ts : List (String × List FnTable)) :
    regArgs sig (satArt sig ints cs ts) = regArgs sig (satArt0 sig ints cs ts) := rfl

theorem satArt_words (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64)))
    (ts : List (String × List FnTable)) (T : FnTable) :
    T.words isa (satArt sig ints cs ts) = T.words isa (satArt0 sig ints cs ts) := rfl

/-- The tables of constants of `satArt` are held. -/
theorem satArt_consts {sig : Sig} {ints : List Nat} {cs : List (String × List (BitVec 64))}
    {ts : List (String × List FnTable)} {stack : Nat}
    (ho : artOk sig cs ts stack (satArt sig ints cs ts) = true) :
    Abi.constsHeld (satArt sig ints cs ts).mem (satArt sig ints cs ts).syms cs := by
  simp only [artOk, Bool.and_eq_true] at ho
  intro c hc i hi
  have hb : ((satArt0 sig ints cs ts).syms c.1, c.2) ∈ artBlocks sig cs ts (satArt0 sig ints cs ts) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact blocksMem_held_of ho.1.1.1 hb i hi

/-- The tables of functions of `satArt` are held at their arguments. -/
theorem satArt_tables {sig : Sig} {ints : List Nat} {cs : List (String × List (BitVec 64))}
    {ts : List (String × List FnTable)} {stack : Nat}
    (ho : artOk sig cs ts stack (satArt sig ints cs ts) = true) :
    ∀ t ∈ ts, ∃ p, (Sig.wordIndex sig.params t.1).map (fun k => (regArgs sig (satArt sig ints cs ts)).getD k 0) = some p ∧
      ∃ T ∈ t.2, Abi.tableHeld 64 (satArt sig ints cs ts).mem p (T.words isa (satArt sig ints cs ts)) := by
  simp only [artOk, Bool.and_eq_true, List.all_eq_true] at ho
  intro t ht
  have h1 := ho.1.2 t ht
  simp only [Option.isSome_iff_exists, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h1
  obtain ⟨⟨k, hk⟩, hne⟩ := h1
  obtain ⟨T, Ts, hT⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨(regArgs sig (satArt0 sig ints cs ts)).getD k 0, by rw [hk]; rfl, T, by rw [hT]; exact .head _, ?_⟩
  intro i hi
  have hb : ((regArgs sig (satArt0 sig ints cs ts)).getD k 0, T.words isa (satArt0 sig ints cs ts)) ∈
      artBlocks sig cs ts (satArt0 sig ints cs ts) := by
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨t, ht, ?_⟩)
    rw [hk, hT]
  have := blocksMem_held_of ho.1.1.1 hb i hi
  rw [BitVec.setWidth_eq]
  exact this

theorem satArt_wf {sig : Sig} {cs : List (String × List (BitVec 64))} {ts : List (String × List FnTable)}
    {stack : Nat} {ints : List Nat}
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hs : stack ≤ 2 ^ 63) :
    abi.wf ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) stack (satArt sig ints cs ts) := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 6 := hk
    simpa [argRegs] using this
  simp only [abi, List.length_map, hk', ite_true]
  cases stack with
  | zero => trivial
  | succ m => simp only [satArt, satArt0, satRegsV, BitVec.toNat_ofNat]; omega_using [hs]

theorem satArt_constsWf {sig : Sig} {cs : List (String × List (BitVec 64))} {ts : List (String × List FnTable)}
    {stack : Nat} {ints : List Nat} (ho : artOk sig cs ts stack (satArt sig ints cs ts) = true) :
    (satArt sig ints cs ts).rd.drop ((satArt sig ints cs ts).rd.length - cs.length) =
      Abi.constRegions (fun n => (satArt sig ints cs ts).syms n) cs ∧
    Abi.constsHeld (satArt sig ints cs ts).mem (fun n => (satArt sig ints cs ts).syms n) cs ∧
    (∀ t ∈ Abi.constRegions (fun n => (satArt sig ints cs ts).syms n) cs,
      t.base.toNat + t.len ≤ 2 ^ 64 ∧ (∀ r ∈ (satArt sig ints cs ts).wr, t.Disjoint r) ∧
        ∀ r ∈ abi.reserved stack (satArt sig ints cs ts), t.Disjoint r) ∧
    ∀ t ∈ Abi.constRegions (fun n => (satArt sig ints cs ts).syms n) cs, t.base.toNat % 64 = 0 := by
  have hcs := satArt_consts ho
  simp only [artOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨-, hr⟩, -⟩, -⟩ := ho
  refine ⟨?_, hcs, fun t ht => ?_, fun t ht => (hr t ht).2⟩
  · simp only [satArt]
    rw [List.length_append, Abi.constRegions, List.length_map, Nat.add_sub_cancel, List.drop_left]
  · obtain ⟨⟨⟨hb, hw⟩, hres⟩, -⟩ := hr t ht
    exact ⟨hb, fun r hr' => Region.disjoint_of_sep (hw r hr'),
      fun r hr' => Region.disjoint_of_sep (hres r hr')⟩

theorem satArt_fns {sig : Sig} {cs : List (String × List (BitVec 64))} {ts : List (String × List FnTable)}
    {stack : Nat} {ints : List Nat} (ho : artOk sig cs ts stack (satArt sig ints cs ts) = true) :
    (artFns ts).Pairwise fun f g => f ≠ g → isa.fnAddr (satArt sig ints cs ts) f ≠ isa.fnAddr (satArt sig ints cs ts) g := by
  simp only [artOk, Bool.and_eq_true, decide_eq_true_eq] at ho
  exact ho.2

theorem sat_art {sig : Sig} {cs : List (String × List (BitVec 64))} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words (artAbi cs sig ts).ptrBits) (Mem → Prop)}
    {post : sig.Post (artAbi cs sig ts).ptrBits} {wa : Bool} {stack : Nat} {ints : List Nat}
    {leak : Option (Curry (sig.words (artAbi cs sig ts).ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hs : stack ≤ 2 ^ 63)
    (hc : Sig.check (artAbi cs sig ts) sig wa stack (satArt sig ints cs ts) = true)
    (ho : artOk sig cs ts stack (satArt sig ints cs ts) = true)
    (hp : Curry.apply (sig.words (artAbi cs sig ts).ptrBits) pre (regArgs sig (satArt sig ints cs ts))
      (satArt sig ints cs ts).mem) :
    ∃ s, (sig.contract (artAbi cs sig ts) pre post wa stack leak).pre s := by
  have hwf := satArt_wf (cs := cs) (ts := ts) (ints := ints) hk hs
  have hcw := satArt_constsWf ho
  have hts := satArt_tables ho
  have hfn := satArt_fns ho
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 6 := hk
    simpa [argRegs] using this
  refine ⟨satArt sig ints cs ts, Sig.contract_pre_of_check hc ?_⟩
  cases cs with
  | nil =>
    cases ts with
    | nil =>
      simp only [Sig.wfPre, artAbi, Abi.withConsts, Abi.withTables, abi, List.length_map, hk', ite_true] at hwf hp ⊢
      exact ⟨hwf, hp⟩
    | cons t ts =>
      simp only [Sig.wfPre, artAbi, Abi.withConsts, Abi.withTables, abi, List.length_map, hk', ite_true] at hwf hp hts hfn ⊢
      exact ⟨⟨hwf, fun t' ht' => hts t' ht', hfn⟩, hp⟩
  | cons c cs =>
    cases ts with
    | nil =>
      simp only [Sig.wfPre, artAbi, Abi.withConsts, Abi.withTables, abi, List.length_map, hk', ite_true] at hwf hp hcw ⊢
      exact ⟨⟨hwf, hcw⟩, hp⟩
    | cons t ts =>
      simp only [Sig.wfPre, artAbi, Abi.withConsts, Abi.withTables, abi, List.length_map, hk', ite_true] at hwf hp hcw hts hfn ⊢
      exact ⟨⟨⟨hwf, hcw⟩, fun t' ht' => hts t' ht', hfn⟩, hp⟩

/-- `SaveFacts` under an artifact's calling convention (`artAbi`, with its
tables of constants `cs` and of functions `ts`) of an `Api` whose contracts
are one `Sig.contract` (`contract_eq_of`), whose precondition the witness
`satArt api.sig ints cs ts` meets: what `Sig.check` and `artOk` check, by
evaluation, and the further precondition (`hp`). -/
theorem SaveFacts.of_art {api : Api}
    {pre : {M : ISA} → (A : Abi M) → Curry (api.sig.words A.ptrBits) (Mem → Prop)}
    {post : {M : ISA} → (A : Abi M) → api.sig.Post A.ptrBits}
    {leak : {M : ISA} → (A : Abi M) → Option (Curry (api.sig.words A.ptrBits) (Mem → List Nat))}
    (hc : api.contracts = some (fun {M} (A : Abi M) n =>
      api.sig.contract A (pre A) (post A) api.writeArgs n (leak A) : Contracts))
    {cs : List (String × List (BitVec 64))} {ts : List (String × List FnTable)}
    {stack : Nat} (ints : List Nat) (hk : (api.sig.words abi.ptrBits).length ≤ 6) (hr : stack + 16 ≤ 2 ^ 64)
    (hs : stack + 8 ≤ 2 ^ 63)
    (hch : Sig.check (artAbi cs api.sig ts) api.sig api.writeArgs (stack + 8) (satArt api.sig ints cs ts) = true)
    (ho : artOk api.sig cs ts (stack + 8) (satArt api.sig ints cs ts) = true)
    (hp : Curry.apply (api.sig.words (artAbi cs api.sig ts).ptrBits) (pre (artAbi cs api.sig ts))
      (regArgs api.sig (satArt api.sig ints cs ts)) (satArt api.sig ints cs ts).mem) :
    SaveFacts (artAbi cs api.sig ts) api stack := by
  refine ⟨⟨_, _, _, contract_eq_of hc _⟩, ?_, hr, ?_⟩
  · rw [Scrub.artAbi_ptrBits]; exact hk
  · rw [contract_eq_of hc _]
    exact sat_art hk hs hch ho hp

/-- `SaveFacts.of_art` of contracts without `leak`. -/
theorem SaveFacts.of_art0 {api : Api}
    {pre : {M : ISA} → (A : Abi M) → Curry (api.sig.words A.ptrBits) (Mem → Prop)}
    {post : {M : ISA} → (A : Abi M) → api.sig.Post A.ptrBits}
    (hc : api.contracts = some (fun {M} (A : Abi M) n =>
      api.sig.contract A (pre A) (post A) api.writeArgs n none : Contracts))
    {cs : List (String × List (BitVec 64))} {ts : List (String × List FnTable)}
    {stack : Nat} (ints : List Nat) (hk : (api.sig.words abi.ptrBits).length ≤ 6) (hr : stack + 16 ≤ 2 ^ 64)
    (hs : stack + 8 ≤ 2 ^ 63)
    (hch : Sig.check (artAbi cs api.sig ts) api.sig api.writeArgs (stack + 8) (satArt api.sig ints cs ts) = true)
    (ho : artOk api.sig cs ts (stack + 8) (satArt api.sig ints cs ts) = true)
    (hp : Curry.apply (api.sig.words (artAbi cs api.sig ts).ptrBits) (pre (artAbi cs api.sig ts))
      (regArgs api.sig (satArt api.sig ints cs ts)) (satArt api.sig ints cs ts).mem) :
    SaveFacts (artAbi cs api.sig ts) api stack :=
  SaveFacts.of_art (leak := fun _ => none) hc ints hk hr hs hch ho hp

/-- `save_facts_with` under an artifact's calling convention (`artAbi`), with
the witness `satArt` (`SaveFacts.of_art`). -/
syntax "save_facts_art_with " term : tactic
macro_rules
  | `(tactic| save_facts_art_with $ints) => `(tactic| (
      show VG.X86_64.SaveFacts (VG.X86_64.Scrub.artAbi _ _ _) _ _
      try dsimp only
      first
        | exact VG.X86_64.SaveFacts.of_art0 rfl $ints (by first | decide | (dsimp only; decide))
            (by first | decide | (dsimp only; decide)) (by first | decide | (dsimp only; decide))
            (by lit_decide) (by lit_decide)
            (by first | (rw [VG.Curry.apply_const]; trivial) | trivial | ((conv => whnf); first | trivial | decide | (simp only [Nat.le_eq, Nat.lt_eq]; decide)))
        | exact VG.X86_64.SaveFacts.of_art rfl $ints (by first | decide | (dsimp only; decide))
            (by first | decide | (dsimp only; decide)) (by first | decide | (dsimp only; decide))
            (by lit_decide) (by lit_decide)
            (by first | (rw [VG.Curry.apply_const]; trivial) | trivial | ((conv => whnf); first | trivial | decide | (simp only [Nat.le_eq, Nat.lt_eq]; decide)))))

/-- `save_facts` for a goal under an artifact's calling convention with
tables (`artAbi`): `save_facts_art_with` for the first witness that meets
its precondition, as `save_facts` tries them. -/
macro_rules
  | `(tactic| save_facts) => `(tactic| first
      | save_facts_plain
      | save_facts_art_with []
      | save_facts_art_with [16, 16, 16, 16, 16, 16]
      | save_facts_art_with [32, 32, 32, 32, 32, 32]
      | save_facts_art_with [24, 24, 24, 24, 24, 24]
      | save_facts_art_with [64, 64, 64, 64, 64, 64]
      | save_facts_art_with [1, 1, 1, 1, 1, 1]
      | save_facts_art_with [8, 8, 8, 8, 8, 8]
      | save_facts_art_with [10, 10, 10, 10, 10, 10])

end VG.X86_64
