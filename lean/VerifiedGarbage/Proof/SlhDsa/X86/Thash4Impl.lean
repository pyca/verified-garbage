module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Contract
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86.KeepFp

/-!
# SLH-DSA on x86 (32-bit): an implementation of `thash4`

What the code above `thash4` needs of an implementation of it, of the
family of hash functions `φ` (`Thash4Fam.of φ`), for outputs of `n` bytes:
its code, the bytes of stack below the stack pointer its frames and calls
take, its proof against `thash4Contract`, that it writes `esp` only by
frames and calls (`NoSp`), and what the cleanup of a function that calls it
needs of its code (`X86.Scrub.calleeSide`); and the same of its `thash1`,
which promises lane 0's output alone (`thash4Contract … 1`): for SHAKE,
whose verification calls `thash4` where it needs one lane, `thash4` itself. The functions above it
(`Impl/SlhDsa/X86/`) are proven once for any implementation; the
implementations are the elements of `Proof/Variants/SlhDsaThash4/X86.lean`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86

open VG VG.X86

/-- The most stack an implementation of `φ`'s `thash4` may take: the wipes
of the functions above it (`Impl/SlhDsa/X86/Fn.lean`) leave room for this
much. -/
def Thash4Impl.stackMax : Spec.SlhDsa.Family → Nat
  | .shake => 28
  | .sha2 => 36

/-- An implementation of `thash4` of the family `φ` for outputs of `n`
bytes: the suffix of the names of the functions emitted with it (`""` for
the baseline), its code, the bytes of stack below the stack pointer its
frames and calls take (`stack`, at most `stackMax φ`), and what the cleanup
of its callers needs of it (`side`: no indirect call, no MMX, and at most
`stack` bytes of stack). -/
structure Thash4Impl (φ : Spec.SlhDsa.Family) (n : Nat) where
  sfx : String
  code : Prog isa
  stack : Nat
  verified : Verified X86.target code (thash4Contract (Thash4Fam.of φ) n stack)
  nosp : NoSp code
  stack_le : stack ≤ Thash4Impl.stackMax φ
  side : X86.Scrub.calleeSide code stack = true
  /-- `thash1`, lane 0 alone, which SHA2's verification calls (SHAKE's
  calls its `thash4` instead): its code, with the same stack. -/
  code1 : Prog isa
  verified1 : Verified X86.target code1 (thash4Contract (Thash4Fam.of φ) n stack 1)
  nosp1 : NoSp code1
  side1 : X86.Scrub.calleeSide code1 stack = true
  /-- Neither writes `ebp`, the frame pointer. -/
  fp : noFp code = true
  fp1 : noFp code1 = true

namespace Thash4Impl

variable {φ : Spec.SlhDsa.Family} {n : Nat} (T : Thash4Impl φ n)

/-- The stack its frames and calls take is at most `stack`. -/
theorem stackUse_le : stackUse T.code ≤ T.stack := (X86.Scrub.calleeSide_iff.mp T.side).1

/-- What a caller's cleanup needs of it, with `stackMax φ` bytes. -/
theorem sideMax : X86.Scrub.calleeSide T.code (stackMax φ) = true := by
  obtain ⟨h₁, h₂⟩ := X86.Scrub.calleeSide_iff.mp T.side
  exact X86.Scrub.calleeSide_iff.mpr ⟨Nat.le_trans h₁ T.stack_le, h₂⟩

/-- The same of its `thash1`. -/
theorem stackUse1_le : stackUse T.code1 ≤ T.stack := (X86.Scrub.calleeSide_iff.mp T.side1).1

theorem sideMax1 : X86.Scrub.calleeSide T.code1 (stackMax φ) = true := by
  obtain ⟨h₁, h₂⟩ := X86.Scrub.calleeSide_iff.mp T.side1
  exact X86.Scrub.calleeSide_iff.mpr ⟨Nat.le_trans h₁ T.stack_le, h₂⟩

end Thash4Impl

end VG.Proof.SlhDsa.X86
