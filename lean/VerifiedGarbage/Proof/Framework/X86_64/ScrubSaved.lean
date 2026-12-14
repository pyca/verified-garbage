module

public import VerifiedGarbage.Proof.Framework.X86_64.Save
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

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
theorem scrubKs_depth_of {v : VecLevel} {rb n : Nat} {ks : List Nat} {c : Prog isa}
    (hd : c.x86_64Depth ≤ n) (hcs : (chunksA n).sum = n) :
    (scrubKs v rb n ks c).x86_64Depth ≤ n := by
  have hw := fun lp w => wipe_depth lp w ks (chunksA n)
  unfold scrubKs
  rw [kSeq_depth]
  simp only [scrubWith, scrubTail, mxFix, Code.x86_64Depth]
  have := hw ((gsAll ks).contains .rcx) v.wide
  omega_using [hd, this, hcs]

/-- The cleanup calls nothing indirectly: the code with it calls indirectly
what the code alone does. -/
theorem scrubKs_inames_eq (v : VecLevel) (rb n : Nat) (ks : List Nat) (c : Prog isa) :
    UpperLock.inames (scrubKs v rb n ks c) = UpperLock.inames c := by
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
theorem verifiedScrubbedAllS {api : Api} (r : Unscrubbed api target) (v : VecLevel) {n rb : Nat}
    (hpost : PostOut r.contract (retBitsOf r))
    (hs : scrubSideG r.code r.stack (retBitsOf r) v true (wipeKs (chunksA r.stack)) (chunksA r.stack)
      (gsAll (wipeKs (chunksA r.stack))) r.tables = true := by
      (try dsimp only [VG.X86_64.Scrub.retBitsOf]); lit_decide)
    (hf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack := by save_facts)
    (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl)
    {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubAll v rb n r.code)) kc rb := by
  subst hkc
  have h := verifiedScrubbedAll r v hpost hs hn hb
  subst hn
  exact Unscrubbed.saved r h (scrubKs_spSafe r.spSafe) (scrubKs_depth hs) (scrubKs_inames_eq ..)
    (tablesCall_of_side hs) hpost hf

/-- `verifiedScrubbedSel` in a frame that saves `rbp`. -/
theorem verifiedScrubbedSelS {api : Api} (r : Unscrubbed api target) (v : VecLevel) (rs : List (Nat × Nat))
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
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubSel v rb n rs code)) kc rb := by
  subst hkc
  have h' := verifiedScrubbedSel r v rs hpost hpub hc hs hfit hcode hn hb
  subst hcode hn
  exact Unscrubbed.saved r h' (scrubKs_spSafe r.spSafe) (scrubKs_depth hs) (scrubKs_inames_eq ..)
    (tablesCall_of_side hs) hpost hf

/-- `verifiedScrubbedAllFill` in a frame that saves `rbp`. -/
theorem verifiedScrubbedAllFillS {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb : Nat}
    (hpost : PostOut r.contract (retBitsOf r)) (hf : Fill k n a r.code)
    (hks : ks ≤ k) (hk : k ≤ v.level) (ts : List (String × List FnTable) := [])
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl) (htb : r.tables = ts := by rfl)
    (ha : stubSide a ks n stack ts = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    (hsf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack := by save_facts)
    {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp] (scrubAll v rb stack r.code)) kc rb := by
  subst hkc
  have h := verifiedScrubbedAllFill r v hpost hf hks hk ts hn hb htb ha hl
  subst hn hb htb
  have ha' := ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha'
  obtain ⟨⟨hd, -⟩, ht⟩ := ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hic : tablesCall r.code r.tables = true := by rw [tablesCall, hf.inames_eq]; exact ht
  exact Unscrubbed.saved r h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_leH hd) hl'.1.1.2) (scrubKs_inames_eq ..) hic hpost hsf

end VG.X86_64.Scrub
