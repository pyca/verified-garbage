module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSaved
public import VerifiedGarbage.Proof.Framework.X86_64.SaveArgs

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

/-- `withSaveArgs` writes `rsp` only in its frames if its code does. -/
theorem withSaveArgs_spSafe {b m : Nat} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (Impl.Save.X86_64.withSaveArgs b m c).all (fun i => !isa.writesSp i) = true := by
  rw [withSaveArgs_eq]; exact withSave_spSafe _ (argsFrame_spSafe h)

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
  room : stack + b + 16 ≤ 2 ^ 64
  sat : ∃ s, (api.contract abi (stack + b + 8)).pre s

/-- An `Unscrubbed` function's code `c` with its cleanup, in a frame that
saves `rbp` and copies its stack arguments, meets its `Api`'s contract for
`b + 8` bytes more of stack, in constant time, and returns without secret
residue: from the cleanup's theorem (`h`) and facts of the code with it
(that it does not write the stack pointer, its depth, that it calls
indirectly only what `r`'s code does), the `PostOut` of the `Api`'s
contract, and `SaveArgsFacts` of the `Api`. -/
theorem Unscrubbed.savedArgs {api : Api} (r : Unscrubbed api target) {c : Prog isa} {rb rb' b : Nat}
    (h : VerifiedScrubbed target c r.contract rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ r.stack)
    (hin : UpperLock.inames c = UpperLock.inames r.code) (hic : tablesCall r.code r.tables = true)
    (hpost : ∀ n, PostOut (api.contract abi n) rb')
    (hcs : r.consts = []) (htb : r.tables = [])
    (hf : SaveArgsFacts api r.stack b) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack api.sig) c)
      (api.contract abi (r.stack + b + 8)) rb := by
  obtain ⟨⟨pre, post, leak, hu, hlp, hlq, hll⟩, ⟨hk, hm⟩, ⟨hb₁, hb₂, hb₃⟩, hr, hsat⟩ := hf
  have hA : (abi.withConsts r.consts).withTables api.sig r.tables = abi := by rw [hcs, htb]; rfl
  have e : r.contract = api.sig.contract abi pre post api.writeArgs r.stack leak := by
    rw [r.ofApi, hA]; exact hu _
  rw [e] at h
  have hpo := hpost (r.stack + b + 8)
  rw [hu] at hpo hsat ⊢
  have hsy := tablesCall_syms (r := r) hic (A := abi) (pre := pre) (post := post) (wa := api.writeArgs)
    (stack := r.stack + b + 8) (leak := leak) hA.symm
  rw [← hin] at hsy
  exact VerifiedScrubbed.saveArgs h hk hm ⟨hb₁, hb₂, by omega⟩ hsp hd hlp hlq hpo hll
    (fun s₁ s₂ _ _ hp => hsy s₁ s₂ hp) hsat (by omega)

/-- `verifiedScrubbedAllFill` in a frame that saves `rbp` and copies the
stack arguments. -/
theorem verifiedScrubbedAllFillA {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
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
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b m (scrubAll v rb stack r.code))
      kc rb := by
  subst hkc hm
  have hA : (abi.withConsts r.consts).withTables api.sig r.tables = abi := by rw [hcs, htb]; rfl
  have hpr : PostOut r.contract (retBitsOf r) := by rw [r.ofApi, hA]; exact hpost _
  have h := verifiedScrubbedAllFill r v hpr hf hks hk [] hn hb htb ha hl
  subst hn hb
  have ha' := ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha'
  obtain ⟨⟨hd, -⟩, ht⟩ := ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hic : tablesCall r.code r.tables = true := by rw [tablesCall, hf.inames_eq, htb]; exact ht
  exact Unscrubbed.savedArgs r h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_leH hd) hl'.1.1.2) (scrubKs_inames_eq ..) hic hpost hcs htb hsf

end VG.X86_64.Scrub
