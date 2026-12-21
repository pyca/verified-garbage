module

public import VerifiedGarbage.Proof.Framework.AArch64.RecordedFill
public import VerifiedGarbage.Proof.Sha3.AArch64.CallD8
import VerifiedGarbage.Proof.Framework.Contract

/-!
# Frame records in code that calls a permutation by the address in `d8`

`Contract.d8 p` of a function's contract is the contract under a calling
convention, `Abi.withD8`, so what holds of the contracts of every convention
(`Verified.recordCalls`, `Verified.framedL`) holds of it.
-/

-- separate module: the framework for any caller of functions by the address in `d8`

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.Impl.Frame.AArch64
open VG.AArch64.Scrub

/-- `A`, with the address of the function `p` in `d8`, the same in two runs that agree on what is public. -/
def withD8 (A : Abi isa) (p : String) : Abi isa :=
  { A with wf := fun ws n s => A.wf ws n s ∧ D8 p s, pub := fun s t => A.pub s t ∧ s.syms p = t.syms p }

theorem recAbi_withD8 {A : Abi isa} (h : RecAbi A) (p : String) : RecAbi (withD8 A p) :=
  { h with
    args := fun ws f hf n s α U hw => h.args ws f hf n s α U hw.1
    room := fun ws n s hw => h.room ws n s hw.1
    wf := fun ws n N s α U hw hn hα => ⟨h.wf ws n N s α U hw.1 hn hα, hw.2⟩
    regions := fun ws n s hw => h.regions ws n s hw.1
    pub := fun _ _ _ _ _ _ hp => ⟨h.pub _ _ _ _ _ _ hp.1, hp.2⟩
    pubRefl := fun _ => ⟨h.pubRefl _, rfl⟩
    pubSp := fun _ _ hp => h.pubSp _ _ hp.1 }

theorem frameAbi_withD8 {A : Abi isa} (h : FrameAbi A) (p : String) : FrameAbi (withD8 A p) :=
  { h with
    room := fun ws n s hk hw => h.room ws n s hk hw.1
    wf := fun ws n s hk hw => ⟨h.wf ws n s hk hw.1, hw.2⟩
    mono := fun ws n N s hk hn hw => ⟨h.mono ws n N s hk hn hw.1, hw.2⟩
    regions := fun ws n s hk hw => h.regions ws n s hk hw.1
    pub := fun _ _ hp => ⟨h.pub _ _ hp.1, hp.2⟩
    pubSp := fun _ _ hp => h.pubSp _ _ hp.1 }

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {p : String}

theorem pre_withD8 (s : State) : (sig.contract (withD8 A p) pre post wa stack leak).pre s ↔
    (Contract.d8 p (sig.contract A pre post wa stack leak)).pre s := by
  simp only [Sig.contract, withD8, Contract.d8]
  split
  · simp only [false_and]
  · exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem pub_withD8 (s t : State) : (sig.contract (withD8 A p) pre post wa stack leak).pub s t ↔
    (Contract.d8 p (sig.contract A pre post wa stack leak)).pub s t := by
  simp only [Sig.contract, withD8, Contract.d8]
  split
  · simp only [false_and]
  · cases leak with
    | none => exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    | some f => exact ⟨fun h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩, h.1.2⟩⟩

theorem verified_withD8 {c : Prog isa} : Verified target c (sig.contract (withD8 A p) pre post wa stack leak) ↔
    Verified target c (Contract.d8 p (sig.contract A pre post wa stack leak)) := by
  constructor <;> intro h
  · exact h.of_implies ⟨fun s hs => (pre_withD8 s).mpr hs, fun _ _ _ h => h, fun s t _ _ h => (pub_withD8 s t).mpr h,
      h.2.2.elim fun s hs => ⟨s, (pre_withD8 s).mp hs⟩⟩
  · exact h.of_implies ⟨fun s hs => (pre_withD8 s).mp hs, fun _ _ _ h => h, fun s t _ _ h => (pub_withD8 s t).mp h,
      h.2.2.elim fun s hs => ⟨s, (pre_withD8 s).mpr hs⟩⟩

/-- Verified code that calls the function `p` by the address in `d8` is verified in a frame that holds its
record, with a record in the functions it calls that call others. -/
theorem _root_.VG.Verified.recordD8 {c : Prog isa} {d : Nat} {skip : List String} (hA : RecAbi A) (hB : FrameAbi A)
    (h : Verified target c (Contract.d8 p (sig.contract A pre post wa stack leak)))
    (hp : plain c .rust true = true) (hd : 16 * c.aarch64Depth ≤ stack) (hi : ∀ n ∈ inames c, n = p)
    (hk : (sig.words A.ptrBits).length ≤ 8)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) pre vs m₁ → Curry.apply (sig.words A.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m₁ m' x → Curry.apply (sig.words A.ptrBits) post vs m₂ m' x)
    (hpostR : PostOut A sig pre post) (hleak : Sig.LeakLocal A.ptrBits sig leak)
    (hsat : ∃ s, (Contract.d8 p (sig.contract A pre post wa (stack + 16 * d + 16) leak)).pre s) :
    Verified target (framed (recordCalls d c skip (lf := true)))
      (Contract.d8 p (sig.contract A pre post wa (stack + 16 * d + 16) leak)) := by
  have hl : LocalContract (withD8 A p) sig fun n => sig.contract (withD8 A p) pre post wa n leak :=
    LocalContract.of_bufs hpre hpost hpostR hleak
  have hsat' : ∃ s, (sig.contract (withD8 A p) pre post wa (stack + 16 * d + 16) leak).pre s :=
    hsat.elim fun s hs => ⟨s, (pre_withD8 s).mpr hs⟩
  refine verified_withD8.mp (Verified.framedL (frameAbi_withD8 hB p) hl (Verified.recordCalls (recAbi_withD8 hA p) hl
    (verified_withD8.mpr h) hp hd (fun _ _ hq n hn => by rw [hi n hn]; exact hq.2) ?_) hk hsat')
  exact (recAbi_withD8 hA p).stackMono (Nat.le_add_right _ _) hsat'

end

end VG.Proof.Sha3.AArch64
