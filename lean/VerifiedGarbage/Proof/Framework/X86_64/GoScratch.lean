module

public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratchG
public import VerifiedGarbage.Proof.Framework.X86_64.GoForward
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardCallG
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86_64.MxCall
import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelFramed
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# A Go-shaped frame record around a scratch buffer after stack arguments (x86-64)

A function with stack arguments and a scratch buffer on the stack
(`withStackArgScratch`) takes a frame record in Go's shape (`goFramed`) as
`goFramed (scrubAll … (withStackArgScratchG bytes 16 …))`: inside the record
its stack arguments sit 16 bytes higher, which `withStackArgScratchG` copies
from (`StackArgScratchG.lean`). `goVerifiedScrubbedFillG` composes that with
the wipe (`verifiedScrubbedAllA`, under `abiG 16`) and the record
(`goFramed_scrubKsSP`, `goPair_args`), from the code's facts with a stub for
its callees (`Fill`, `stubSide`), as `verifiedScrubbedAllFill` does without a
record.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.StackScratch.X86_64 Scrub VG.Impl.Scrub.X86_64 VG.Impl.Frame.X86_64 GoFramed

section

variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64} {wa : Bool} {stack bytes : Nat}
  {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- The contract under `abiG 16` at `stack` is satisfiable if the one under
`abi` at `stack + 16` is: `goInner` of a state that meets it. -/
theorem satG_of_sat (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 16) leak).pre s) :
    ∃ s, (sig.contract (abiG 16) pre post wa stack leak).pre s :=
  let ⟨s, hs⟩ := hsat
  ⟨goInner s, ((goPair_args (stack := stack) hk).pre s hs).2.2⟩

/-- Code `C` verified against a contract with stack arguments 16 bytes higher
(`abiG 16`), wiped whole on return (`scrubAll`) and inside a Go-shaped frame
record (`goFramed`), meets its contract with the record's 16 more bytes of
stack and returns without secret residue, given what the wipe and the record
need of its code: its depth, the level of its vector instructions, that it
leaves MXCSR as it found it, calls nothing indirectly and keeps `rbp`. -/
theorem goVerifiedScrubbedFacts {lm : Nat} {C : Prog isa} (v : VecLevel) {S rb : Nat}
    (hV : Verified target C (sig.contract (abiG 16) pre post wa S leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hspC : C.all (fun i => !isa.writesSp i) = true) (hdep : C.x86_64Depth ≤ S)
    (hlv : C.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame C)
    (hin : (UpperLock.inames C).isEmpty = true) (hfp : noFp C = true)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (S + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb) (hl : litSide S rb = true) (h64 : S + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target (goFramed (scrubAll v rb S C (lm := lm)))
      (sig.contract abi pre post wa (S + 16) leak) rb := by
  subst hrb
  have hnil : ∀ f ∈ UpperLock.inames C, False := by
    intro f hf'
    rw [List.isEmpty_iff] at hin
    rw [hin] at hf'
    exact absurd hf' List.not_mem_nil
  have hpo := postOut_of_local_preC (scrubAbiCore_abiG 16) (pre := pre) (post := post) (wa := wa)
    (stack := S) (leak := leak) hpostOut
  have hS := verifiedScrubbedAllA (lm := lm) (scrubAbiCore_abiG 16) v hV hpo hspC hdep hlv
    hmx (fun _ _ _ f hf' => (hnil f hf').elim) hfp rfl hl
  exact goFramed_scrubKsSP (goPair_args hk) hS hpo hspC hdep (Nat.le_refl _)
    (fun _ _ _ f hf' => (hnil f hf').elim) hsat h64

/-- `goVerifiedScrubbedFacts`, given the facts of the same code with a stub
for its callees (`hf`, `ha`), as `verifiedScrubbedAllFill`. -/
theorem goVerifiedScrubbedFillCore {lm : Nat} {C a : Prog isa} {ks k : Nat} {nf : String → Nat}
    (v : VecLevel) {S rb : Nat}
    (hV : Verified target C (sig.contract (abiG 16) pre post wa S leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hspC : C.all (fun i => !isa.writesSp i) = true)
    (hf : Fill k nf a C) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (S + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb) (ha : stubSide a ks nf S [] = true)
    (hl : litSide S rb = true) (h64 : S + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target (goFramed (scrubAll v rb S C (lm := lm)))
      (sig.contract abi pre post wa (S + 16) leak) rb := by
  obtain ⟨hdep, hin⟩ := fill_facts hf ha
  have hs := ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level hkv (hf.side (side_mono hks hs.1.2))
  exact goVerifiedScrubbedFacts v hV hk hspC hdep hlv (mxSame_of_noLoad hmx) hin hfp hpostOut hsat
    hrb hl h64

/-- `goVerifiedScrubbedFacts`, given the wipe's side check of the code
(`scrubSideG`, as `verifiedScrubbedAll` takes it), with no tables. -/
theorem goVerifiedScrubbedSideCore {lm : Nat} {C : Prog isa} (v : VecLevel) {S rb : Nat}
    (hV : Verified target C (sig.contract (abiG 16) pre post wa S leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hspC : C.all (fun i => !isa.writesSp i) = true)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (S + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb)
    (hs : scrubSideG C S rb v true (wipeKs (chunksA S)) (chunksA S) (gsAll (wipeKs (chunksA S))) [] = true)
    (h64 : S + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target (goFramed (scrubAll v rb S C (lm := lm)))
      (sig.contract abi pre post wa (S + 16) leak) rb := by
  obtain ⟨hdep, hin⟩ := scrubSideG_frameFacts hs
  simp only [scrubSideG, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, h8⟩, hsum⟩, hcv⟩, hrb'⟩, hgs⟩, hgne⟩, -⟩, hall⟩ := hs
  have hl : litSide S rb = true := by
    simp only [litSide, Bool.and_eq_true]
    exact ⟨⟨⟨h8, hsum⟩, hcv⟩, hrb'⟩
  obtain ⟨hmx, hI, -⟩ := of_sidesB hall
  obtain ⟨-, -, -, hlv, hfp⟩ := sideI_facts rb hI hgs hgne
  exact goVerifiedScrubbedFacts v hV hk hspC hdep
    ((Code.allInstrs_eq _ C).trans (List.all_eq_true.mpr fun i hi => decide_eq_true (hlv i hi)))
    hmx hin hfp hpostOut hsat hrb hl h64

/-- A function with stack arguments, its scratch buffer of `n` elements `e`
on the stack after them (`withStackArgScratchG`, its stack arguments read 16
bytes higher), wiped whole on return (`scrubAll`) and inside a Go-shaped frame
record (`goFramed`), meets its contract with the record's 16 more bytes of
stack and returns without secret residue: from the code without the buffer
verified against its contract with it (`Sig.scratchContract`), as
`Verified.stackArgScratchL`, and the whole code's facts from the same code
with a stub for its callees (`hf`, `ha`), as `verifiedScrubbedAllFill`. -/
theorem goVerifiedScrubbedFillGL {lm : Nat} {c a : Prog isa} {ks k : Nat} {nf : String → Nat}
    (v : VecLevel) {rb : Nat}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hf : Fill k nf a (withStackArgScratchG bytes 16 (nStack sig) c)) (hks : ks ≤ k) (hkv : k ≤ v.level)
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
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 16) leak).pre s)
    (hleak : Sig.LeakLocalL abi.ptrBits sig leak := by trivial)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : stubSide a ks nf (stack + bytes) [] = true := by lit_decide)
    (hl : litSide (stack + bytes) rb = true := by decide)
    (h64 : stack + bytes + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes) (withStackArgScratchG bytes 16 (nStack sig) c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 16) leak) rb :=
  goVerifiedScrubbedFillCore v
    (Verified.stackArgScratchLG h hk hb (by decide) (by omega) hsp hd hpre hpost
      (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) (satG_of_sat hk hsat) hleak)
    hk (withStackArgScratchG_spSafe hsp) hf hks hkv hpostOut hsat hrb ha hl h64

/-- `goVerifiedScrubbedFillGL`, for a precondition and postcondition that
read memory only within the function's buffers (`Verified.stackArgScratchPre`). -/
theorem goVerifiedScrubbedFillG {lm : Nat} {c a : Prog isa} {ks k : Nat} {nf : String → Nat}
    (v : VecLevel) {rb : Nat}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hf : Fill k nf a (withStackArgScratchG bytes 16 (nStack sig) c)) (hks : ks ≤ k) (hkv : k ≤ v.level)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 16) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : stubSide a ks nf (stack + bytes) [] = true := by lit_decide)
    (hl : litSide (stack + bytes) rb = true := by decide)
    (h64 : stack + bytes + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes) (withStackArgScratchG bytes 16 (nStack sig) c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 16) leak) rb :=
  goVerifiedScrubbedFillGL v h hk hb hsp hd hf hks hkv (fun vs m₁ m₂ hl hb _ => hpre vs m₁ m₂ hl hb)
    (fun vs m₁ m₂ m' r hl hb _ => hpost vs m₁ m₂ m' r hl hb) hpostOut hsat hleak.toL hrb ha hl h64

/-- `goVerifiedScrubbedFillG`, given the wipe's side check of the whole code
(`scrubSideG`, as `verifiedScrubbedAll` takes it) in place of the facts of
the code with a stub for its callees. -/
theorem goVerifiedScrubbedSideG {lm : Nat} {c : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 16) leak).pre s)
    (hs : scrubSideG (withStackArgScratchG bytes 16 (nStack sig) c) (stack + bytes) rb v true
      (wipeKs (chunksA (stack + bytes))) (chunksA (stack + bytes))
      (gsAll (wipeKs (chunksA (stack + bytes)))) [] = true)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial)
    (hrb : sig.retBits 64 = rb := by rfl)
    (h64 : stack + bytes + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes) (withStackArgScratchG bytes 16 (nStack sig) c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 16) leak) rb :=
  goVerifiedScrubbedSideCore v
    (Verified.stackArgScratchLG h hk hb (by decide) (by omega) hsp hd
      (fun vs m₁ m₂ hl hb _ => hpre vs m₁ m₂ hl hb) (fun vs m₁ m₂ m' r hl hb _ => hpost vs m₁ m₂ m' r hl hb)
      (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) (satG_of_sat hk hsat) hleak.toL)
    hk (withStackArgScratchG_spSafe hsp) hpostOut hsat hrb hs h64

/-! ## A forwarding call in a Go-shaped frame record -/

theorem forwardG_allInstrs {p : Instr → Bool} {bytes g m : Nat} {name : String} {body : Prog isa}
    (hc : ∀ j, (Impl.ForwardCall.X86_64.copyDown (bytes + g) j).all p = true)
    (hs : p (.subRsp bytes) = true) (ha : p (.addRsp bytes) = true) (hb : body.allInstrs p = true) :
    (Impl.ForwardCall.X86_64.forwardG bytes g m name body).allInstrs p = true := by
  have hcs : (Code.block (Impl.ForwardCall.X86_64.copies (bytes + g) m) : Prog isa).allInstrs p = true := by
    rw [Code.allInstrs_eq]
    refine List.all_eq_true.mpr fun i hi => ?_
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
    exact List.all_eq_true.mp (hc j) i hj
  simp only [Impl.ForwardCall.X86_64.forwardG, Code.allInstrs, hs, ha, hb, Bool.and_true, Bool.true_and]
  exact hcs

theorem forwardG_depth {bytes g m stack : Nat} {name : String} {body : Prog isa}
    (hd : body.x86_64Depth ≤ stack) :
    (Impl.ForwardCall.X86_64.forwardG bytes g m name body).x86_64Depth ≤ stack + bytes + 8 := by
  simp only [Impl.ForwardCall.X86_64.forwardG, Code.x86_64Depth, Instr.frameBytes, Nat.zero_max]
  omega

theorem forwardG_inames {bytes g m : Nat} {name : String} {body : Prog isa} :
    UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes g m name body) = UpperLock.inames body := by
  simp only [Impl.ForwardCall.X86_64.forwardG, UpperLock.inames, List.nil_append]

/-- A contract's leak, local on entry (`EntryLocal.onLeak`), as `Verified.forwardG`
takes it. -/
theorem _root_.VG.EntryLocal.leakP {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
    {leak : Option (Curry (sig.words 64) (Mem → List Nat))} (hL : EntryLocal 64 sig pre post leak) :
    LeakLocalPre sig pre leak := by
  cases leak with
  | none => trivial
  | some f => exact fun vs m₁ m₂ hl hb hr hp => hL.onLeak f rfl vs m₁ m₂ hl ⟨hb, hr⟩ hp

/-- A contract whose precondition, postcondition and leak read the memory
only within the function's buffers, with no need of the precondition, is
local on entry (`EntryLocal`). -/
theorem _root_.VG.EntryLocal.ofBufs {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hexit : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) : EntryLocal abi.ptrBits sig pre post leak where
  onPre vs m m' hl ha hp := hpre vs m m' hl ha.1 hp
  onPost vs m m' m₁ r hl ha _ _ hq := hpost vs m m' m₁ r hl ha.1 hq
  onExit vs m m₁ m₂ r hl ha hp hq := hexit vs m m₁ m₂ r hl hp ha hq
  onLeak g hg vs m m' hl ha _ := by
    subst hg
    exact hleak vs m m' hl ha.1

/-- `Verified.forwardG` into a Go-shaped record (16 bytes), for a contract
local on entry (`EntryLocal`). -/
theorem Verified.forwardGE {c : Prog isa} {name : String}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64) :
    Verified target (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c)
      (sig.contract (abiG 16) pre post wa (stack + bytes + 8) leak) :=
  Verified.forwardG (g := 16) (name := name) h hk hm hb (by decide) (by omega) hsp hd
    (fun vs m₁ m₂ hl hb hr hp => hL.onPre vs m₁ m₂ hl ⟨hb, hr⟩ hp)
    (fun vs m₁ m₂ m' r hl hb hr p₁ p₂ hq => hL.onPost vs m₁ m₂ m' r hl ⟨hb, hr⟩ p₁ p₂ hq)
    (fun vs m m₁ m₂ r hl hp hb _ => hL.onExit vs m m₁ m₂ r hl hb hp) (satG_of_sat hk hsat) hL.leakP

/-- A function that reads its stack arguments where `abi` puts them, called
by a forwarding call (`forwardG bytes 16`) that copies them from where they
sit inside a Go-shaped frame record, wiped whole on return (`scrubAll`) and
inside that record (`goFramed`), meets its contract with the record's 16
more bytes of stack, the call's frame and its return address, and returns
without secret residue: from the function verified against its contract
(`Verified.forwardG`), its depth, that it calls nothing indirectly, and
what its instructions touch (the vector level, MXCSR and `rbp`). -/
theorem goVerifiedScrubbedForwardFacts {lm : Nat} {c : Prog isa} {k : Nat}
    {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hdep : c.x86_64Depth ≤ stack) (hin : (UpperLock.inames c).isEmpty = true)
    (hI : c.allInstrs (fun i => (decide (i.vecLevelR ≤ k) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true)
    (hkv : k ≤ v.level)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb)
    (hl : litSide (stack + bytes + 8) rb = true)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak) rb := by
  have hIF := forwardG_allInstrs (bytes := bytes) (g := 16) (m := nStack sig) (name := name)
    (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers, reduceDstOf])
    (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers])
    (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers]) hI
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level hkv hIF
  have hV := Verified.forwardGE (name := name) h hk hm hb hsp hdep hL hsat h64
  exact goVerifiedScrubbedFacts v hV hk (forward_spSafeG hsp) (forwardG_depth hdep) hlv
    (mxSame_of_noLoad hmx) (by rw [forwardG_inames]; exact hin) hfp
    (fun vs m m₁ m₂ r hl hp hb => hL.onExit vs m m₁ m₂ r hl hb hp) hsat hrb hl h64

/-- `goVerifiedScrubbedForwardFacts`, its facts from the same code with a
stub for its callees (`hf`, `ha`), as `verifiedScrubbedAllFill`. -/
theorem goVerifiedScrubbedForwardG {lm : Nat} {c a : Prog isa} {ks k : Nat} {nf : String → Nat}
    {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hf : Fill k nf a c) (hks : ks ≤ k) (hkv : k ≤ v.level)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : stubSide a ks nf stack [] = true := by lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak) rb := by
  obtain ⟨hdep, hin⟩ := fill_facts hf ha
  have hs := ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact goVerifiedScrubbedForwardFacts v h hk hm hb hsp hdep hin (hf.side (side_mono hks hs.1.2)) hkv
    (EntryLocal.ofBufs hpre hpost hpostOut hleak) hsat hrb hl h64

/-- `goVerifiedScrubbedForwardFacts`, its facts from the same code with a
stub for its callees (`hf`, `ha`), as `verifiedScrubbedAllFillG`. -/
theorem goVerifiedScrubbedForwardFillGE {lm : Nat} {c a : Prog isa} {ks k : Nat} {nf : String → Nat}
    {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hf : FillG k nf a c) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : stubSideG a ks nf stack [] = true := by lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak) rb := by
  simp only [stubSideG, ble_depthGK, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hd, hs⟩, ht⟩ := ha
  have hin : (UpperLock.inames c).isEmpty = true := by
    rw [hf.inames_eq]
    unfold tablesCall at ht
    cases h' : UpperLock.inames a with
    | nil => rfl
    | cons f fs =>
      rw [h'] at ht
      simp [tableFns] at ht
  exact goVerifiedScrubbedForwardFacts v h hk hm hb hsp (Nat.le_trans hf.depth_le hd) hin
    (hf.side (side_mono hks hs)) hkv hL hsat hrb hl h64

/-- `goVerifiedScrubbedForwardSideG`, for a contract local on entry
(`EntryLocal`). -/
theorem goVerifiedScrubbedForwardSideE {lm : Nat} {c : Prog isa} {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hs : scrubSideG (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (stack + bytes + 8) rb
      v true (wipeKs (chunksA (stack + bytes + 8))) (chunksA (stack + bytes + 8))
      (gsAll (wipeKs (chunksA (stack + bytes + 8)))) [] = true)
    (hrb : sig.retBits 64 = rb := by rfl)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak) rb :=
  goVerifiedScrubbedSideCore v (Verified.forwardGE h hk hm hb hsp hd hL hsat h64)
    hk (forward_spSafeG hsp) (fun vs m m₁ m₂ r hl hp hb => hL.onExit vs m m₁ m₂ r hl hb hp) hsat hrb hs h64

/-- `goVerifiedScrubbedForwardG`, given the wipe's side check of the whole
code (`scrubSideG`, as `verifiedScrubbedAll` takes it) and the function's
depth, rather than the facts of its code with a stub for its callees. -/
theorem goVerifiedScrubbedForwardSideG {lm : Nat} {c : Prog isa} {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hs : scrubSideG (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (stack + bytes + 8) rb
      v true (wipeKs (chunksA (stack + bytes + 8))) (chunksA (stack + bytes + 8))
      (gsAll (wipeKs (chunksA (stack + bytes + 8)))) [] = true)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial)
    (hrb : sig.retBits 64 = rb := by rfl)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak) rb :=
  goVerifiedScrubbedForwardSideE v h hk hm hb hsp hd (EntryLocal.ofBufs hpre hpost hpostOut hleak) hsat hs hrb h64


/-- `goVerifiedScrubbedForwardSideE` of contracts local on entry for every
size of stack (`LocalContract`). -/
theorem goVerifiedScrubbedForwardSideK {lm : Nat} {c : Prog isa} {name : String} {K : Nat → Contract isa}
    (v : VecLevel) {rb : Nat} (hL : LocalContract abi sig K) (h : Verified target c (K stack))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hsat : ∃ s, (K (stack + bytes + 8 + 16)).pre s)
    (hs : scrubSideG (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (stack + bytes + 8) rb
      v true (wipeKs (chunksA (stack + bytes + 8))) (chunksA (stack + bytes + 8))
      (gsAll (wipeKs (chunksA (stack + bytes + 8)))) [] = true)
    (hrb : sig.retBits 64 = rb := by rfl)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (K (stack + bytes + 8 + 16)) rb := by
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hL
  rw [hK] at h hsat ⊢
  exact goVerifiedScrubbedForwardSideE v h hk hm hb hsp hd hl hsat hs hrb h64

/-- `goVerifiedScrubbedForwardFacts` of contracts local on entry for every
size of stack (`LocalContract`), its facts from the same code with a stub
for its callees (`hf`, `ha`), as `verifiedScrubbedAllFill`. -/
theorem goVerifiedScrubbedForwardK {lm : Nat} {c a : Prog isa} {ks k : Nat} {nf : String → Nat}
    {name : String} {K : Nat → Contract isa} (v : VecLevel) {rb : Nat} (hL : LocalContract abi sig K)
    (h : Verified target c (K stack))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hf : Fill k nf a c) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hsat : ∃ s, (K (stack + bytes + 8 + 16)).pre s)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : stubSide a ks nf stack [] = true := by lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (K (stack + bytes + 8 + 16)) rb := by
  obtain ⟨pre, post, wa, leak, hK, hL⟩ := hL
  rw [hK] at h hsat ⊢
  obtain ⟨hdep, hin⟩ := fill_facts hf ha
  have hs := ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact goVerifiedScrubbedForwardFacts v h hk hm hb hsp hdep hin (hf.side (side_mono hks hs.1.2)) hkv
    hL hsat hrb hl h64

/-- `goVerifiedScrubbedForwardK` of a registration's code `r.code` and the
contract of its `Api` (`r.contract`, at `r.stack`), local on entry for every
size of stack (`hL`), as `verifiedScrubbedAllFill`. -/
theorem goVerifiedScrubbedForwardR {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa} {ks k : Nat}
    {n : String → Nat} {stack rb bytes : Nat} {name : String}
    (hL : LocalContract abi api.sig fun s => api.contract abi s)
    (hf : Fill k n a r.code) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hsat : ∃ s, (api.contract abi (stack + bytes + 8 + 16)).pre s)
    (hn : r.stack = stack := by rfl)
    (hc : r.contract = api.contract abi r.stack := by rfl)
    (hk : 6 ≤ (api.sig.words 64).length := by decide)
    (hm : 0 < nStack api.sig := by decide)
    (hb : 8 * nStack api.sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0 := by decide)
    (hrb : api.sig.retBits 64 = rb := by rfl)
    (ha : stubSide a ks n stack [] = true := by lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack api.sig) name r.code)))
      (api.contract abi (stack + bytes + 8 + 16)) rb := by
  subst hn
  exact goVerifiedScrubbedForwardK (K := fun s => api.contract abi s) v hL
    (hc ▸ r.verified) hk hm hb r.spSafe hf hks hkv hsat hrb ha hl h64

/-- `goVerifiedScrubbedForwardR` of code whose functions load MXCSR
(`vg_mcdt_enter`), from `stubSideM` of its code with a stub, as
`verifiedScrubbedAllFillM`. -/
theorem goVerifiedScrubbedForwardRM {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb bytes : Nat} {name : String}
    (hL : LocalContract abi api.sig fun s => api.contract abi s)
    (hf : Fill k n a r.code) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hsat : ∃ s, (api.contract abi (stack + bytes + 8 + 16)).pre s)
    (hn : r.stack = stack := by rfl)
    (hc : r.contract = api.contract abi r.stack := by rfl)
    (hk : 6 ≤ (api.sig.words 64).length := by decide)
    (hm : 0 < nStack api.sig := by decide)
    (hb : 8 * nStack api.sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0 := by decide)
    (hrb : api.sig.retBits 64 = rb := by rfl)
    (ha : stubSideM a ks n stack [] = true := by lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack api.sig) name r.code)))
      (api.contract abi (stack + bytes + 8 + 16)) rb := by
  subst hn
  obtain ⟨pre, post, wa, leak, hK, hL⟩ := hL
  have h := hc ▸ r.verified
  simp only at hK
  rw [hK] at h hsat ⊢
  simp only [stubSideM, lvRAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hd, hs⟩, hmc⟩, ht⟩ := ha
  have hdep := Nat.le_trans hf.depth_leH hd
  have hin : (UpperLock.inames r.code).isEmpty = true := by
    rw [hf.inames_eq]
    unfold tablesCall at ht
    cases e : UpperLock.inames a with
    | nil => rfl
    | cons f fs =>
      rw [e] at ht
      simp [tableFns] at ht
  have hI := forwardG_allInstrs (bytes := bytes) (g := 16) (m := nStack api.sig) (name := name)
    (p := fun i => decide (i.vecLevelR ≤ v.level) && !Taint.clobbers i .rbp)
    (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, Instr.vecLevelR, reduceVecLevel, reduceClobbers, reduceDstOf])
    (by simp [Instr.vecLevelR, reduceVecLevel, reduceClobbers])
    (by simp [Instr.vecLevelR, reduceVecLevel, reduceClobbers])
    (allInstrs_level_mono hkv (hf.level (allInstrs_level_mono hks hs)))
  obtain ⟨hlv, hfp⟩ := allInstrs_and_fp hI
  have hcp := forwardG_allInstrs (bytes := bytes) (g := 16) (m := nStack api.sig) (name := name) (p := noLd)
    (body := .block []) (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, noLd_eq, loadsMxcsr])
    (by simp [noLd_eq, loadsMxcsr]) (by simp [noLd_eq, loadsMxcsr]) (by simp [Code.allInstrs])
  have hmx : mxCalls (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack api.sig) name r.code) = true := by
    have e := hf.mxCalls hmc
    revert hcp
    simp only [Impl.ForwardCall.X86_64.forwardG, Code.allInstrs, mxCalls, e, Bool.true_or, Bool.and_true]
    exact id
  have hV := Verified.forwardGE (name := name) h hk hm hb r.spSafe hdep hL hsat h64
  exact goVerifiedScrubbedFacts v hV hk (forward_spSafeG r.spSafe) (forwardG_depth hdep) hlv
    (mxSame_of_mxCalls hmx) (by rw [forwardG_inames]; exact hin) hfp
    (fun vs m m₁ m₂ r hl hp hb => hL.onExit vs m m₁ m₂ r hl hb hp) hsat hrb hl h64

/-- `goVerifiedScrubbedForwardFacts` of contracts local on entry for every
size of stack (`LocalContract`), its facts from the same code with a stub
for the code it inlines (`hf`, `ha`), as `verifiedScrubbedAllFillG`. -/
theorem goVerifiedScrubbedForwardFillK {lm : Nat} {c a : Prog isa} {ks k : Nat} {nf : String → Nat}
    {name : String} {K : Nat → Contract isa} (v : VecLevel) {rb : Nat} (hL : LocalContract abi sig K)
    (h : Verified target c (K stack))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hf : FillG k nf a c) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hsat : ∃ s, (K (stack + bytes + 8 + 16)).pre s)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : stubSideG a ks nf stack [] = true := by lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (K (stack + bytes + 8 + 16)) rb := by
  obtain ⟨pre, post, wa, leak, hK, hL⟩ := hL
  rw [hK] at h hsat ⊢
  exact goVerifiedScrubbedForwardFillGE v h hk hm hb hsp hf hks hkv hL hsat hrb ha hl h64

end

end VG.X86_64
