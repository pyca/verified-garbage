module

public import VerifiedGarbage.Proof.Framework.Arm.Call

/-! # Calls whose body is verified in its caller's memory regions (ARMv7)

A call of an internal function (`Code.call`) whose code is proven as part of
its caller, as on x86 and x86-64 (`Proof/Framework/X86/CallBody.lean`): the
body runs from the state the call instruction leaves (`State.callEntry`, with
unknown values in `lr`, `r12` and the flags), and the return (`bx lr`) finds
the return address in `lr`, where the call left it. -/

@[expose] public section

namespace VG.Arm

theorem WP.callBody {name : String} {body : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa body s.callEntry fun u => u.gpr .lr = s.callEntry.gpr .lr ∧ Q u) :
    WP isa (.call name body) s Q := by
  obtain ⟨trace, u, he, hlr, hq⟩ := h
  exact ⟨_, _, Exec.call (call_callEntry s) he (by simp only [isa, ret, hlr, ↓reduceIte]), hq⟩

end VG.Arm
