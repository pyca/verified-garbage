module

import VerifiedGarbage.Proof.Modes.LocalBlock
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
public import VerifiedGarbage.Impl.Idea.AArch64.Fn
public meta import VerifiedGarbage.Impl.Idea.AArch64.Fn
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Idea.AArch64.Key
public meta import VerifiedGarbage.Proof.Idea.AArch64.Key
public import VerifiedGarbage.Proof.Idea.AArch64.Invert
public meta import VerifiedGarbage.Proof.Idea.AArch64.Invert
public import VerifiedGarbage.Proof.Idea.AArch64.Ecb
public meta import VerifiedGarbage.Proof.Idea.AArch64.Ecb
public import VerifiedGarbage.Impl.Scrub.AArch64
public meta import VerifiedGarbage.Impl.Scrub.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Clears
meta import VerifiedGarbage.Proof.Framework.AArch64.Clears
import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
import VerifiedGarbage.Proof.Framework.AArch64.ResidueCalls
meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueCalls
meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Idea.KeyLit
meta import VerifiedGarbage.Proof.Idea.KeyLit
import VerifiedGarbage.Proof.Idea.AArch64.Lit
meta import VerifiedGarbage.Proof.Idea.AArch64.Lit

/-!
# IDEA on AArch64: returning without secret residue

The functions leave words of the key schedule and the data in registers: each is run with them cleared
before it returns (`Impl.Scrub.AArch64.withClears`), which keeps it verified
(`Clears.Verified.withClears`), and which the residue analysis then proves leaves
nothing secret (`RTaint.noResidue_of_check`, and `RTaintCalls.noResidue_of_verified` for those
that call).
-/

@[expose] public section

namespace VG.Proof.Idea.AArch64.Residue

open VG.AArch64

/-- `expandKey`, then what it leaves cleared. -/
abbrev expandKeyCleared : Prog isa := Impl.Idea.AArch64.Fn.expandKey

theorem expandKeyCleared_verified : Verified AArch64.target expandKeyCleared (Spec.Idea.expandKeyContract AArch64.abi) :=
  Clears.Verified.withClears (Proof.Idea.AArch64.expandKey_verified) (by decide)

theorem expandKeyCleared_noResidue (k : Contract isa) : NoResidue expandKeyCleared k 0 :=
  RTaint.noResidue_of_check ⟨_, by taint_decide⟩ k

/-- `invertKey`, then what it leaves cleared. -/
abbrev invertKeyCleared : Prog isa := Impl.Idea.AArch64.Fn.invertKey.body

theorem invertKeyCleared_verified : Verified AArch64.target invertKeyCleared (Spec.Idea.invertKeyContract AArch64.abi) :=
  Clears.Verified.withClears (Proof.Idea.AArch64.invertKey_verified) (by decide)

theorem invertKeyCleared_noResidue : NoResidue invertKeyCleared (Spec.Idea.invertKeyContract AArch64.abi) 0 :=
  RTaintCalls.noResidue_of_verified invertKeyCleared_verified ⟨_, by taint_decide_ct⟩

/-- `ecb`, then what it leaves cleared. -/
abbrev ecbCleared : Prog isa := Impl.Idea.AArch64.Fn.ecb.body

theorem ecbCleared_verified : Verified AArch64.target ecbCleared (Spec.Idea.ecbContract AArch64.abi 0) :=
  Clears.Verified.withClears (Proof.Idea.AArch64.ecb_verified) (by decide)

theorem ecbCleared_noResidue : NoResidue ecbCleared (Spec.Idea.ecbContract AArch64.abi 0) 0 :=
  RTaintCalls.noResidue_of_verified ecbCleared_verified ⟨_, by taint_decide_ct⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Idea.AArch64.Residue.expandKeyCleared_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Idea.AArch64.Fn.expandKey
      (Spec.Idea.expandKeyContract AArch64.abi) 0 :=
  ⟨Proof.Idea.AArch64.Residue.expandKeyCleared_verified,
    Proof.Idea.AArch64.Residue.expandKeyCleared_noResidue _, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue, before it is put in its frame. -/
theorem _root_.VG.Proof.Idea.AArch64.Residue.invertKeyCleared_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Idea.AArch64.Fn.invertKey.body
      (Spec.Idea.invertKeyContract AArch64.abi) 0 :=
  ⟨Proof.Idea.AArch64.Residue.invertKeyCleared_verified,
    Proof.Idea.AArch64.Residue.invertKeyCleared_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue, before it is put in its frame. -/
theorem _root_.VG.Proof.Idea.AArch64.Residue.ecbCleared_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Idea.AArch64.Fn.ecb.body
      (Spec.Idea.ecbContract AArch64.abi) 0 :=
  ⟨Proof.Idea.AArch64.Residue.ecbCleared_verified,
    Proof.Idea.AArch64.Residue.ecbCleared_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `invertKeyCleared_scrubbed.body`, in its frame. -/
theorem _root_.VG.Proof.Idea.AArch64.Residue.invertKeyCleared_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Idea.AArch64.Fn.invertKey
      (Spec.Idea.invertKeyContract AArch64.abi (0 + 16 * 1 + 16)) 0 :=
  AArch64.framed_recorded (d := 1) .abi .abi (Proof.Modes.ideaInvertKey_local _) Residue.invertKeyCleared_scrubbed.body
    (by lit_decide) (by decide) (AArch64.sat_regsOf [0] (by decide) (by decide) (by decide +kernel) trivial)

/-- `ecbCleared_scrubbed.body`, in its frame. -/
theorem _root_.VG.Proof.Idea.AArch64.Residue.ecbCleared_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Idea.AArch64.Fn.ecb
      (Spec.Idea.ecbContract AArch64.abi (0 + 16 * 1 + 16)) 0 :=
  AArch64.framed_recorded (d := 1) .abi .abi (Proof.Modes.ideaEcb_local _) Residue.ecbCleared_scrubbed.body
    (by lit_decide) (by decide) (AArch64.sat_regsOf [0] (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Idea.AArch64.Residue
