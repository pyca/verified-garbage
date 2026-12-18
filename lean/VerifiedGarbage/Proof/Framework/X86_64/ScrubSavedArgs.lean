module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSaved
public import VerifiedGarbage.Proof.Framework.X86_64.SaveArgs
public import VerifiedGarbage.Proof.Framework.X86_64.SatAnti
public import VerifiedGarbage.Proof.Framework.X86_64.MxCall

/-!
# Cleanups of functions with stack arguments in a frame that saves `rbp` (x86-64)

A function called from outside with arguments on the stack runs, cleanup
included, in a frame that saves `rbp` and copies its stack arguments below
it (`Impl.Save.X86_64.withSaveArgs b m`), so that a walk of the stack from
anywhere inside it finds its caller's `rbp` (`VerifiedScrubbed.saveArgs`).
The frame takes `b + 8` bytes more of stack: the function's contract is its
`Api`'s for `b + 8` bytes more than its code's.

`Unscrubbed.savedArgs` puts the frame around any cleanup of an `Unscrubbed`
function with no tables, given what the cleanup's own theorem gives and
`SaveArgsFacts` of the function's `Api`: its contract is one `Sig.contract`
whose precondition, postcondition and leak read memory only within the
function's buffers and lists of slices, and the frame's size `b` holds the
copies and keeps the stack pointer's alignment (`b % 16 = 8`: the code runs
at the alignment it had without the frame). `verifiedScrubbedAllFillA` is
`verifiedScrubbedAllFill` in the frame.
-/

@[expose] public section

namespace VG.X86_64.Scrub

open VG.X86_64 VG.Impl.Scrub.X86_64

/-- `pre` reads memory only within the buffers and lists of slices of
`sig`'s arguments. -/
def PreLocalA (sig : Sig) (pre : Curry (sig.words abi.ptrBits) (Mem → Prop)) : Prop :=
  ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂

/-- `post` reads the memory on entry only within the buffers and lists of
slices of `sig`'s arguments. -/
def PostLocalA (sig : Sig) (post : sig.Post abi.ptrBits) : Prop :=
  ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
      Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r

/-- `post` reads the memory on entry only within the buffers and lists of
slices of `sig`'s arguments, where `pre` holds of the memory it is read in
(`m₂`): `PostLocalA` for a postcondition whose reads `pre` bounds (a slice it
reads for the length of another argument that `pre` says is its own). -/
def PostLocalP (sig : Sig) (pre : Curry (sig.words abi.ptrBits) (Mem → Prop)) (post : sig.Post abi.ptrBits) :
    Prop :=
  ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
    Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
    (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
      Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r

theorem PostLocalA.toP {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    (h : PostLocalA sig post) : PostLocalP sig pre post :=
  fun vs m₁ m₂ m' r hl _ hb hls hp => h vs m₁ m₂ m' r hl hb hls hp

/-- `withSaveArgs` writes `rsp` only in its frames if its code does. -/
theorem withSaveArgs_spSafe {b m : Nat} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (Impl.Save.X86_64.withSaveArgs b m c).all (fun i => !isa.writesSp i) = true := by
  rw [withSaveArgs_eq]; exact withSave_spSafe _ (argsFrame_spSafe h)

/-- A satisfiable contract of a function with stack arguments leaves room
above its stack: the stack it reserves is below the stack pointer, and its
stack arguments do not wrap around. -/
theorem room_of_sat {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {k : Nat}
    (hm : 0 < nStack sig) (h : ∃ s, (sig.contract abi pre post wa k leak).pre s) : k + 16 ≤ 2 ^ 64 := by
  obtain ⟨s, hs⟩ := h
  revert hs
  simp only [Sig.contract]
  split
  · exact False.elim
  · rintro ⟨hwf, -⟩
    have h6 : argRegs.length = 6 := rfl
    have hp : abi.ptrBits = 64 := rfl
    simp only [nStack, hp] at hm
    have hl : ¬ ((sig.words 64).map (·.bits 64)).length ≤ argRegs.length := by
      rw [List.length_map, h6]; omega
    dsimp only [abi] at hwf
    simp only [hl, ↓reduceIte] at hwf
    obtain ⟨h1, h2⟩ := hwf
    simp only [List.length_map, h6] at h2
    have := (s.gpr .rsp).isLt
    split at h1
    · omega
    · omega

/-- `PreLocalA` of a precondition that reads memory only within the buffers. -/
theorem PreLocalA.of {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    (h : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂) :
    PreLocalA sig pre :=
  fun vs m₁ m₂ hl hb _ => h vs m₁ m₂ hl hb

/-- `PostLocalA` of a postcondition that reads the memory on entry only
within the buffers. -/
theorem PostLocalA.of {sig : Sig} {post : sig.Post abi.ptrBits}
    (h : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r) :
    PostLocalA sig post :=
  fun vs m₁ m₂ m' r hl hb _ => h vs m₁ m₂ m' r hl hb

/-- A precondition that reads no memory. -/
theorem PreLocalA.const {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    (h : ∀ vs m₁ m₂, Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂) :
    PreLocalA sig pre :=
  fun vs m₁ m₂ _ _ _ => h vs m₁ m₂

/-- What the frame that saves `rbp` and copies the stack arguments needs of
a function's `Api`, at the stack `stack` of its code and the frame size `b`. -/
structure SaveArgsFacts (api : Api) (stack b : Nat) : Prop where
  uniform : ∃ pre post leak, (∀ n, api.contract abi n = api.sig.contract abi pre post api.writeArgs n leak) ∧
    PreLocalA api.sig pre ∧ PostLocalA api.sig post ∧ Sig.LeakLocalL abi.ptrBits api.sig leak
  args : 6 ≤ (api.sig.words abi.ptrBits).length ∧ 0 < nStack api.sig
  frame : 8 * nStack api.sig + 8 ≤ b ∧ b < 4096 ∧ b % 16 = 8
  sat : ∃ s, (api.contract abi (stack + b + 8)).pre s

/-- `SaveArgsFacts` with a postcondition local where its precondition holds
(`PostLocalP`). -/
structure SaveArgsFactsP (api : Api) (stack b : Nat) : Prop where
  uniform : ∃ pre post leak, (∀ n, api.contract abi n = api.sig.contract abi pre post api.writeArgs n leak) ∧
    PreLocalA api.sig pre ∧ PostLocalP api.sig pre post ∧ Sig.LeakLocalLP abi.ptrBits api.sig pre leak
  args : 6 ≤ (api.sig.words abi.ptrBits).length ∧ 0 < nStack api.sig
  frame : 8 * nStack api.sig + 8 ≤ b ∧ b < 4096 ∧ b % 16 = 8
  sat : ∃ s, (api.contract abi (stack + b + 8)).pre s

theorem SaveArgsFacts.toP {api : Api} {stack b : Nat} (h : SaveArgsFacts api stack b) :
    SaveArgsFactsP api stack b :=
  let ⟨⟨pre, post, leak, hu, hlp, hlq, hll⟩, ha, hf, hs⟩ := h
  ⟨⟨pre, post, leak, hu, hlp, hlq.toP, hll.toP⟩, ha, hf, hs⟩

/-- An `Unscrubbed` function's code `c` with its cleanup, in a frame that
saves `rbp` and copies its stack arguments, meets its `Api`'s contract for
`b + 8` bytes more of stack, in constant time, and returns without secret
residue: from the cleanup's theorem (`h`) and facts of the code with it
(that it does not write the stack pointer, its depth, that it calls
indirectly only what `r`'s code does), the `PostOut` of the `Api`'s
contract, and `SaveArgsFacts` of the `Api`. -/
theorem Unscrubbed.savedArgsP {api : Api} (r : Unscrubbed api target) {c : Prog isa} {rb rb' b : Nat}
    (h : VerifiedScrubbed target c r.contract rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ r.stack)
    (hin : UpperLock.inames c = UpperLock.inames r.code) (hic : tablesCall r.code r.tables = true)
    (hpost : ∀ n, PostOut (api.contract abi n) rb')
    (hcs : r.consts = []) (htb : r.tables = [])
    (hf : SaveArgsFactsP api r.stack b) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack api.sig) c)
      (api.contract abi (r.stack + b + 8)) rb := by
  obtain ⟨⟨pre, post, leak, hu, hlp, hlq, hll⟩, ⟨hk, hm⟩, ⟨hb₁, hb₂, hb₃⟩, hsat⟩ := hf
  have hA : (abi.withConsts r.consts).withTables api.sig r.tables = abi := by rw [hcs, htb]; rfl
  have e : r.contract = api.sig.contract abi pre post api.writeArgs r.stack leak := by
    rw [r.ofApi, hA]; exact hu _
  rw [e] at h
  have hpo := hpost (r.stack + b + 8)
  rw [hu] at hpo hsat ⊢
  have hsy := tablesCall_syms (r := r) hic (A := abi) (pre := pre) (post := post) (wa := api.writeArgs)
    (stack := r.stack + b + 8) (leak := leak) hA.symm
  rw [← hin] at hsy
  have hr := room_of_sat hm hsat
  exact VerifiedScrubbed.saveArgs h hk hm ⟨hb₁, hb₂, by omega⟩ hsp hd hlp hlq hpo hll
    (fun s₁ s₂ _ _ hp => hsy s₁ s₂ hp) hsat (by omega)

theorem Unscrubbed.savedArgs {api : Api} (r : Unscrubbed api target) {c : Prog isa} {rb rb' b : Nat}
    (h : VerifiedScrubbed target c r.contract rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ r.stack)
    (hin : UpperLock.inames c = UpperLock.inames r.code) (hic : tablesCall r.code r.tables = true)
    (hpost : ∀ n, PostOut (api.contract abi n) rb')
    (hcs : r.consts = []) (htb : r.tables = [])
    (hf : SaveArgsFacts api r.stack b) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack api.sig) c)
      (api.contract abi (r.stack + b + 8)) rb :=
  Unscrubbed.savedArgsP r h hsp hd hin hic hpost hcs htb hf.toP

/-! ## Functions with tables of constants -/

/-- `room_of_sat` of a contract with tables of constants. -/
theorem room_of_satC {cs : List (String × List (BitVec 64))} {sig : Sig}
    {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {k : Nat}
    (hm : 0 < nStack sig) (h : ∃ s, (sig.contract (abiC cs) pre post wa k leak).pre s) : k + 16 ≤ 2 ^ 64 := by
  obtain ⟨s, hs⟩ := h
  revert hs
  simp only [Sig.contract]
  split
  · exact False.elim
  · rintro ⟨hwf, -⟩
    dsimp only [abiC] at hwf
    replace hwf := hwf.1
    have h6 : argRegs.length = 6 := rfl
    have hp : abi.ptrBits = 64 := rfl
    simp only [nStack, hp] at hm
    have hl : ¬ ((sig.words 64).map (·.bits 64)).length ≤ argRegs.length := by
      rw [List.length_map, h6]; omega
    dsimp only [abi] at hwf
    simp only [hl, ↓reduceIte] at hwf
    obtain ⟨h1, h2⟩ := hwf
    simp only [List.length_map, h6] at h2
    have := (s.gpr .rsp).isLt
    split at h1
    · omega
    · omega

/-- `SaveArgsFactsP` of a function with the tables of constants `cs`
(`abiC cs`, which is `abi.withConsts cs` but for `cs = []`). -/
structure SaveArgsFactsC (api : Api) (cs : List (String × List (BitVec 64))) (stack b : Nat) : Prop where
  uniform : ∃ pre post leak,
    (∀ n, api.contract (abiC cs) n = api.sig.contract (abiC cs) pre post api.writeArgs n leak) ∧
    PreLocalA api.sig pre ∧ PostLocalP api.sig pre post ∧ Sig.LeakLocalLP abi.ptrBits api.sig pre leak
  args : 6 ≤ (api.sig.words abi.ptrBits).length ∧ 0 < nStack api.sig
  frame : 8 * nStack api.sig + 8 ≤ b ∧ b < 4096 ∧ b % 16 = 8
  sat : ∃ s, (api.contract (abiC cs) (stack + b + 8)).pre s

/-- A function with tables of constants and no indirect calls, `c`, in the
frame that saves `rbp` and copies its stack arguments: `Unscrubbed.savedArgsP`
of its theorem. -/
theorem VerifiedScrubbed.savedArgsC {api : Api} {cs : List (String × List (BitVec 64))} {c : Prog isa}
    {rb rb' stack b : Nat}
    (h : VerifiedScrubbed target c (api.contract (abiC cs) stack) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hic : tablesCall c [] = true)
    (hpost : PostOut (api.contract (abiC cs) (stack + b + 8)) rb')
    (hf : SaveArgsFactsC api cs stack b) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack api.sig) c)
      (api.contract (abiC cs) (stack + b + 8)) rb := by
  obtain ⟨⟨pre, post, leak, hu, hlp, hlq, hll⟩, ⟨hk, hm⟩, ⟨hb₁, hb₂, hb₃⟩, hsat⟩ := hf
  rw [hu] at h hpost hsat ⊢
  have hr := room_of_satC hm hsat
  refine VerifiedScrubbed.saveArgsC h hk hm ⟨hb₁, hb₂, by omega⟩ hsp hd hlp hlq hpost hll
    (fun _ _ _ _ _ n hn => ?_) hsat (by omega)
  have := List.all_eq_true.mp hic n hn
  simp [tableFns] at this

/-- `verifiedScrubbedAll` of a function with tables of constants, in a frame
that saves `rbp` and copies the stack arguments. -/
theorem verifiedScrubbedAllAC {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel)
    {cs : List (String × List (BitVec 64))} {n rb b m : Nat}
    (hpost : ∀ k, PostOut (api.contract (abiC cs) k) (retBitsOf r))
    (hsf : SaveArgsFactsC api cs r.stack b)
    (hA : r.contract = api.contract (abiC cs) r.stack := by exact rfl)
    (hs : scrubSideG r.code r.stack (retBitsOf r) v true (wipeKs (chunksA r.stack)) (chunksA r.stack)
      (gsAll (wipeKs (chunksA r.stack))) r.tables = true := by
      (try dsimp only [VG.X86_64.Scrub.retBitsOf]); lit_decide)
    (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl)
    (htb : r.tables = [] := by rfl) (hm : nStack api.sig = m := by rfl)
    {kc : Contract isa}
    (hkc : api.contract (abiC cs) (r.stack + b + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b m (scrubAll v rb n r.code lm)) kc rb := by
  subst hkc hm
  have hpr : PostOut r.contract (retBitsOf r) := by rw [hA]; exact hpost _
  have h := verifiedScrubbedAll (lm := lm) r v hpr hs hn hb
  have hic := tablesCall_of_side hs
  rw [htb] at hic
  subst hn hb
  have hin : UpperLock.inames (scrubAll v (retBitsOf r) r.stack r.code lm) = UpperLock.inames r.code :=
    scrubKs_inames_eq ..
  rw [hA] at h
  exact VerifiedScrubbed.savedArgsC h (scrubKs_spSafe r.spSafe) (scrubKs_depth hs)
    (by rw [tablesCall, hin]; exact hic) (hpost _) hsf

/-- A contract whose `SaveArgsFacts` hold is satisfiable for less stack than
the frame's. -/
theorem SaveArgsFacts.sat_le {api : Api} {stack b : Nat} (h : SaveArgsFacts api stack b) {k : Nat}
    (hk : k ≤ stack + b + 8) : ∃ s, (api.contract abi k).pre s := by
  obtain ⟨⟨pre, post, leak, hu, -⟩, -, -, hsat⟩ := h
  rw [hu] at hsat ⊢
  exact sat_anti hk hsat

/-- `verifiedScrubbedAll` in a frame that saves `rbp` and copies the stack
arguments, of `SaveArgsFactsP`. -/
theorem verifiedScrubbedAllAP {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {n rb b m : Nat}
    (hpost : ∀ n, PostOut (api.contract abi n) (retBitsOf r))
    (hsf : SaveArgsFactsP api r.stack b)
    (hs : scrubSideG r.code r.stack (retBitsOf r) v true (wipeKs (chunksA r.stack)) (chunksA r.stack)
      (gsAll (wipeKs (chunksA r.stack))) r.tables = true := by
      (try dsimp only [VG.X86_64.Scrub.retBitsOf]); lit_decide)
    (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl)
    (hcs : r.consts = [] := by rfl) (htb : r.tables = [] := by rfl)
    (hm : nStack api.sig = m := by rfl)
    {kc : Contract isa}
    (hkc : api.contract abi (r.stack + b + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b m (scrubAll v rb n r.code lm)) kc rb := by
  subst hkc hm
  have hA : (abi.withConsts r.consts).withTables api.sig r.tables = abi := by rw [hcs, htb]; rfl
  have hpr : PostOut r.contract (retBitsOf r) := by rw [r.ofApi, hA]; exact hpost _
  have h := verifiedScrubbedAll (lm := lm) r v hpr hs hn hb
  subst hn
  exact Unscrubbed.savedArgsP r h (scrubKs_spSafe r.spSafe) (scrubKs_depth hs) (scrubKs_inames_eq ..)
    (tablesCall_of_side hs) hpost hcs htb hsf

/-- `verifiedScrubbedAll` in a frame that saves `rbp` and copies the stack
arguments. -/
theorem verifiedScrubbedAllA {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {n rb b m : Nat}
    (hpost : ∀ n, PostOut (api.contract abi n) (retBitsOf r))
    (hsf : SaveArgsFacts api r.stack b)
    (hs : scrubSideG r.code r.stack (retBitsOf r) v true (wipeKs (chunksA r.stack)) (chunksA r.stack)
      (gsAll (wipeKs (chunksA r.stack))) r.tables = true := by
      (try dsimp only [VG.X86_64.Scrub.retBitsOf]); lit_decide)
    (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl)
    (hcs : r.consts = [] := by rfl) (htb : r.tables = [] := by rfl)
    (hm : nStack api.sig = m := by rfl)
    {kc : Contract isa}
    (hkc : api.contract abi (r.stack + b + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b m (scrubAll v rb n r.code lm)) kc rb :=
  verifiedScrubbedAllAP r v hpost hsf.toP hs hn hb hcs htb hm hkc

/-- `verifiedScrubbedAllFill` in a frame that saves `rbp` and copies the
stack arguments. -/
theorem verifiedScrubbedAllFillA {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb b m : Nat}
    (hpost : ∀ n, PostOut (api.contract abi n) (retBitsOf r)) (hf : Fill k n a r.code)
    (hks : ks ≤ k) (hk : k ≤ v.level)
    (hsf : SaveArgsFacts api r.stack b)
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl)
    (hcs : r.consts = [] := by rfl) (htb : r.tables = [] := by rfl)
    (hm : nStack api.sig = m := by rfl)
    (ha : stubSide a ks n stack [] = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    {kc : Contract isa}
    (hkc : api.contract abi (r.stack + b + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b m (scrubAll v rb stack r.code lm))
      kc rb := by
  subst hkc hm
  have hA : (abi.withConsts r.consts).withTables api.sig r.tables = abi := by rw [hcs, htb]; rfl
  have hpr : PostOut r.contract (retBitsOf r) := by rw [r.ofApi, hA]; exact hpost _
  have h := verifiedScrubbedAllFill (lm := lm) r v hpr hf hks hk [] hn hb htb ha hl
  subst hn hb
  have ha' := ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha'
  obtain ⟨⟨hd, -⟩, ht⟩ := ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hic : tablesCall r.code r.tables = true := by rw [tablesCall, hf.inames_eq, htb]; exact ht
  exact Unscrubbed.savedArgs r h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_leH hd) hl'.1.1.2) (scrubKs_inames_eq ..) hic hpost hcs htb hsf

/-- A cleanup's theorem, its code's depth and the functions it calls
indirectly, in a frame that saves `rbp` and copies the stack arguments: what
each form of `verifiedScrubbedAll…A` derives from its own checks. -/
theorem Unscrubbed.savedArgsScrub {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {rb stack b : Nat}
    (h : VerifiedScrubbed target (scrubAll v rb stack r.code lm) r.contract rb)
    (hd : r.code.x86_64Depth ≤ stack) (hic : tablesCall r.code r.tables = true)
    (hl : litSide stack rb = true) (hn : r.stack = stack)
    (hpost : ∀ n, PostOut (api.contract abi n) (retBitsOf r))
    (hcs : r.consts = []) (htb : r.tables = []) (hsf : SaveArgsFacts api r.stack b) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack api.sig) (scrubAll v rb stack r.code lm))
      (api.contract abi (r.stack + b + 8)) rb := by
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  subst hn
  exact Unscrubbed.savedArgs r h (scrubKs_spSafe r.spSafe) (scrubKs_depth_of hd hl'.1.1.2)
    (scrubKs_inames_eq ..) hic hpost hcs htb hsf

/-- `verifiedScrubbedAllFillM` in a frame that saves `rbp` and copies the
stack arguments. -/
theorem verifiedScrubbedAllFillMA {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb b m : Nat}
    (hpost : ∀ n, PostOut (api.contract abi n) (retBitsOf r)) (hf : Fill k n a r.code)
    (hks : ks ≤ k) (hk : k ≤ v.level)
    (hsf : SaveArgsFacts api r.stack b)
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl)
    (hcs : r.consts = [] := by rfl) (htb : r.tables = [] := by rfl)
    (hm : nStack api.sig = m := by rfl)
    (ha : stubSideM a ks n stack [] = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    {kc : Contract isa}
    (hkc : api.contract abi (r.stack + b + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b m (scrubAll v rb stack r.code lm))
      kc rb := by
  subst hkc hm
  have hA : (abi.withConsts r.consts).withTables api.sig r.tables = abi := by rw [hcs, htb]; rfl
  have hpr : PostOut r.contract (retBitsOf r) := by rw [r.ofApi, hA]; exact hpost _
  have h := verifiedScrubbedAllFillM (lm := lm) r v hpr hf hks hk [] hn hb htb ha hl
  subst hb
  have ha' := ha
  simp only [stubSideM, lvRAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha'
  obtain ⟨⟨⟨hd, -⟩, -⟩, ht⟩ := ha'
  have hic : tablesCall r.code r.tables = true := by rw [tablesCall, hf.inames_eq, htb]; exact ht
  exact Unscrubbed.savedArgsScrub r v h (Nat.le_trans hf.depth_leH hd) hic hl hn hpost hcs htb hsf

/-! ## A calling convention that makes functions' addresses public -/

/-- The states agree on the addresses of the symbols `fns`. -/
def fnsAgree (fns : List String) (s₁ s₂ : State) : Prop := ∀ g ∈ fns, s₁.syms g = s₂.syms g

theorem symsOnly_fnsAgree (fns : List String) : SymsOnly (fnsAgree fns) :=
  fun _ _ _ _ h₁ h₂ h g hg => by rw [h₁, h₂]; exact h g hg

/-- The contract under `abi.withFns` is the plain one with the functions'
addresses public. -/
theorem contract_withFns {x : String} {xs : List String} {sig : Sig}
    {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool} {n : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} :
    sig.contract (abi.withFns (x :: xs)) pre post wa n leak =
      (sig.contract abi pre post wa n leak).andPub (fnsAgree (x :: xs)) := by
  have ha : (abi.withFns (x :: xs)).args = abi.args := rfl
  have e : ∀ k₁ k₂ : Contract isa, k₁.pre = k₂.pre → k₁.post = k₂.post → k₁.pub = k₂.pub →
      k₁.retExt = k₂.retExt → k₁ = k₂ := by
    intro k₁ k₂ h₁ h₂ h₃ h₄; cases k₁; cases k₂; cases h₁; cases h₂; cases h₃; cases h₄; rfl
  refine e _ _ rfl rfl ?_ rfl
  funext s₁ s₂
  dsimp only [Sig.contract, Contract.andPub]
  rw [ha, show List.map (fun w => ArgWord.bits (abi.withFns (x :: xs)).ptrBits w)
      (sig.words (abi.withFns (x :: xs)).ptrBits) = List.map (fun w => ArgWord.bits abi.ptrBits w)
      (sig.words abi.ptrBits) from rfl]
  split
  · exact propext ⟨False.elim, fun h => h.1⟩
  · cases leak
    · exact propext ⟨fun ⟨⟨a, q⟩, c⟩ => ⟨⟨a, c⟩, q⟩, fun ⟨⟨a, c⟩, q⟩ => ⟨⟨a, q⟩, c⟩⟩
    · exact propext ⟨fun ⟨⟨⟨a, q⟩, l⟩, c⟩ => ⟨⟨⟨a, l⟩, c⟩, q⟩, fun ⟨⟨⟨a, l⟩, c⟩, q⟩ => ⟨⟨⟨a, q⟩, l⟩, c⟩⟩

/-- `VerifiedScrubbed.saveArgs` under a calling convention that makes the
addresses of the functions `c` calls indirectly public (`Abi.withFns`). -/
theorem VerifiedScrubbed.saveArgsFns {x : String} {xs : List String} {sig : Sig}
    {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
    {stack b : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak) rb)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : PreLocalA sig pre) (hpost : PostLocalP sig pre post)
    {rb' : Nat} (hpostOut : PostOut (sig.contract abi pre post wa (stack + b + 8) leak) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hin : ∀ n ∈ UpperLock.inames c, n ∈ x :: xs)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + b + 8) leak).pre s)
    (hst : stack + b + 16 ≤ 2 ^ 64) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack sig) c)
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + b + 8) leak) rb := by
  rw [contract_withFns] at h ⊢
  exact VerifiedScrubbed.saveArgsQ (symsOnly_fnsAgree _) h hk hm hb hsp hd hpre hpost hpostOut hleak
    (fun _ _ _ _ hp n hn => hp.2 n (hin n hn)) hsat hst

end VG.X86_64.Scrub
