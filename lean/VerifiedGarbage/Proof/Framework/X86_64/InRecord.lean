module

public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-!
# Calls inside the function's own frame record (x86-64)

`Code.callsInRecord` of an exported function's code (`Registration.callsInRecord`), for
code generic over variants that the kernel cannot evaluate: a function in a frame record
of its own (`framed`, `goFramed`) makes every call in it, and a cleanup around code
(`scrubKs`, `scrubSel`, `scrubAll`) adds no call, so code whose record is in a variant's
code has the instance its variant structure gives (`InRecordCode`).
-/

@[expose] public section

namespace VG.X86_64.InRecord

open VG.Impl.Scrub.X86_64

abbrev P (c : Prog isa) : Prop := c.callsInRecord isa.recordsCaller = true

theorem seq {a b : Prog isa} (h₁ : P a) (h₂ : P b) : P (.seq a b) :=
  Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

theorem block {is : List Instr} : P (.block is) := rfl

theorem zeroRuns {lm : Nat} {w : Bool} {ks : List Nat} {off base : Nat} :
    ∀ (f k : Nat), P (Impl.Scrub.X86_64.zeroRuns lm w ks off base f k)
  | 0, _ => rfl
  | f + 1, k => by
    unfold Impl.Scrub.X86_64.zeroRuns
    split
    · exact block
    · dsimp only
      split
      · exact seq rfl (zeroRuns f _)
      · exact seq block (zeroRuns f _)

theorem chunk {lm : Nat} {lp w : Bool} {ks : List Nat} {off b : Nat} :
    P (Impl.Scrub.X86_64.chunk lm lp w ks off b) := by
  unfold Impl.Scrub.X86_64.chunk
  split
  · exact seq (zeroRuns _ _) block
  · exact block

theorem wipe {lm : Nat} {lp w : Bool} {ks : List Nat} :
    ∀ cs, P (Impl.Scrub.X86_64.wipe lm lp w ks cs)
  | [] => rfl
  | _ :: bs => Bool.or_eq_true_iff.mpr (.inr (seq chunk (wipe bs)))

theorem mxFix : ∀ v, P (Impl.Scrub.X86_64.mxFix v : Prog isa)
  | .evex => rfl
  | .sse => rfl
  | .avx => rfl

theorem scrubTail {v : VecLevel} {rb : Nat} {xs : List XReg} {ps gs : List Reg} {ks cs : List Nat}
    {f : VecLevel} {lp : Bool} {lm : Nat} : P (Impl.Scrub.X86_64.scrubTail v rb xs ps gs ks cs f lp lm) :=
  seq block (seq (mxFix f) (seq (wipe cs) block))

theorem kSeq {c : Prog isa} (h : P c) : ∀ ks, P (Impl.Scrub.X86_64.kSeq c ks)
  | [] => h
  | _ :: _ => seq h block

theorem scrubKs {v : VecLevel} {rb n : Nat} {ks : List Nat} {c : Prog isa} {lm : Nat} (h : P c) :
    P (Impl.Scrub.X86_64.scrubKs v rb n ks c lm) :=
  kSeq (seq h scrubTail) _

instance {c : Prog isa} : InRecordCode (Impl.Frame.X86_64.framed c) := ⟨rfl⟩

instance {c : Prog isa} : InRecordCode (Impl.Frame.X86_64.goFramed c) := ⟨rfl⟩

instance {v : VecLevel} {rb n : Nat} {ks : List Nat} {c : Prog isa} {lm : Nat} [h : InRecordCode c] :
    InRecordCode (Impl.Scrub.X86_64.scrubKs v rb n ks c lm) := ⟨scrubKs h.ok⟩

instance {v : VecLevel} {rb n : Nat} {rs : List (Nat × Nat)} {c : Prog isa} {lm : Nat} [h : InRecordCode c] :
    InRecordCode (Impl.Scrub.X86_64.scrubSel v rb n rs c lm) := ⟨scrubKs h.ok⟩

instance {v : VecLevel} {rb n : Nat} {c : Prog isa} {lm : Nat} [h : InRecordCode c] :
    InRecordCode (Impl.Scrub.X86_64.scrubAll v rb n c lm) := ⟨scrubKs h.ok⟩

end VG.X86_64.InRecord
