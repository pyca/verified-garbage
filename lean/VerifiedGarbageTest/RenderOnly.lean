module

public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.Arm.FpSafe
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp

/-!
# A target for the tests of the emitter

A test of the emitter renders the artifact of a small function, which it
proves `Verified` on its target. An `Artifact`'s proof is `VerifiedScrubbed`:
also that the code returns without secret residue, as its target defines it
(`Target.noResidue`). A test of how code is printed proves that of no code:
it makes its artifact on `renderOnly T`, the target `T` with a `noResidue`
that every code meets, and no rule on where its calls are made
(`Target.framesCalls`), so that a fixture of a few instructions may call
without a frame record. Only tests use it: an artifact of the library is one
of a target of `TCB/`.
-/

@[expose] public section

namespace VG.Test

/-- The target `T` with a `noResidue` that every code meets, and no frame
records required: for a test of the emitter, never for an artifact of the
library. -/
abbrev renderOnly (T : Target) : Target :=
  { T with noResidue := some fun _ _ _ => True, framesCalls := .none }

/-- `Verified` on `T` is `VerifiedScrubbed` on `renderOnly T`, on a target whose
calling convention has no rule for any result (`Abi.retExt`), so that `RetAbi` holds of any
code, for code that keeps the frame
pointer as `FpSafe` says: on x86, x86-64 and
32-bit ARM, code that never writes ebp, rbp or r11. -/
theorem renderOnly_verified {T : Target} {c : Prog T.isa} {k : Contract T.isa} {retBits : Nat}
    (h : Verified T c k) (hr : ∀ ty, T.abi.retExt ty = none := by intro ty; cases ty <;> rfl)
    (hf : FpSafe T.isa c k := by
      first
      | exact Code.fpSafe_of_forall (fun _ => rfl) _
      | exact VG.X86_64.fpSafe_of_noFp rfl
      | exact VG.Arm.fpSafe_of_verified h (VG.Arm.fpSafe_of_fpOk rfl)
      | exact ⟨VG.X86.fpSafe_of_fpOk rfl, fun _ _ _ _ e =>
          congrArg (BitVec.setWidth 64) (VG.X86.Exec.fp rfl e)⟩) :
    VerifiedScrubbed (renderOnly T) c k retBits :=
  ⟨h, trivial, (fun ty _ he => by rw [show (renderOnly T).abi = T.abi from rfl, hr ty] at he; cases he), hf⟩

end VG.Test
