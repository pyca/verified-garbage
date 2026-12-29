module

public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Impl.Scrub.X86

/-!
# Calls inside the function's own frame record (32-bit x86)

`Code.callsInRecord` of an exported function's code (`Registration.callsInRecord`), for
code generic over variants that the kernel cannot evaluate: a function in a frame record
of its own (`framed`, `framedWiped`) makes every call in it, code that makes no call needs
none, and a cleanup around code (`scrub`, `scrubAll`) adds no call.
-/

@[expose] public section

namespace VG.X86.InRecord

abbrev P (c : Prog isa) : Prop := c.callsInRecord isa.recordsCaller = true

theorem of_noCalls {c : Prog isa} (h : c.noCalls = true) : P c := by
  induction c with
  | block => rfl
  | seq a b iha ihb | ite _ a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨iha ha, ihb hb⟩
  | loop _ _ ih => exact ih h
  | call | frame | icall => cases h

theorem scrub {rb : Nat} {c : Prog isa} (h : P c) : P (Impl.Scrub.X86.scrub rb c) :=
  Bool.and_eq_true_iff.mpr ⟨h, rfl⟩

/-- The cleanup's own code is evaluated: its sizes are literals. -/
theorem scrubAll {rb W : Nat} {c : Prog isa} (h : P c) (hw : P (Impl.Scrub.X86.wipeBelow W) := by decide) :
    P (Impl.Scrub.X86.scrubAll rb W c) := Bool.and_eq_true_iff.mpr ⟨h, Bool.and_eq_true_iff.mpr ⟨hw, rfl⟩⟩

theorem framed {m : Nat} {c : Prog isa} : P (Impl.Frame.X86.framed m c) := rfl

end VG.X86.InRecord
