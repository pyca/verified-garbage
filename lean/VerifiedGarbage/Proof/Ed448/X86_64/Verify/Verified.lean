module

import VerifiedGarbage.Proof.Ed448.X86_64.Verify.CT
public import VerifiedGarbage.Proof.Ed448.X86_64.Verify.Calls
import VerifiedGarbage.Proof.Ed448.X86_64.ScalarLit
import VerifiedGarbage.Proof.Ed448.X86_64.VariantLit
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyLit

/-!
# Ed448 verification on x86-64: `Verified`

`verify` is verified against `verifyContract X86_64.abi 280`: correctness
including the ABI (`verify_wp`), constant time (`verify_ct`), and a state
satisfying the precondition, for any proof of `vg_ed448_verify_equation`
(`EqOk`, `EqCT`): the registration file passes its own, so that only it
imports that proof and the group theory it imports.
-/

@[expose] public section

namespace VG.Proof.Ed448.X86_64.Verify

variable {v : VG.Impl.Ed448.X86_64.FieldVariant}

open VG VG.X86_64 VG.Impl.Ed448.X86_64.Verify

/-- A state satisfying the precondition. -/
def verifySat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x3000 | .rcx => 0x3100 | .r9 => 0x3200 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x8000A then 0x01 else 0
  rd := [⟨0x1000, 57⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, 114⟩, ⟨0x80008, 8⟩]
  wr := [⟨0x10000, 8192⟩]

theorem verify_sat : ∃ s, (Spec.Ed448.verifyContract X86_64.abi 280).pre s := by
  sig_implies_sat [Spec.Ed448.verifyContract, Spec.Ed448.verifySig, Spec.Ed448.scratchWords, X86_64.abi,
    X86_64.argRegs, List.range, List.range.loop] [verifySat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using verifySat

/-- `verify_sat` with the 312 bytes of stack of the function as emitted,
inside its frame record. -/
theorem verify_sat312 : ∃ s, (Spec.Ed448.verifyContract X86_64.abi 312).pre s := by
  sig_implies_sat [Spec.Ed448.verifyContract, Spec.Ed448.verifySig, Spec.Ed448.scratchWords, X86_64.abi,
    X86_64.argRegs, List.range, List.range.loop] [verifySat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using verifySat

theorem verify_verified (hv : EqOk v) (hct : EqCT v) :
    Verified X86_64.target (verifyFor v) (Spec.Ed448.verifyContract X86_64.abi 280) :=
  ⟨fun _ h => let ⟨t, s', he, ha, hq⟩ := verify_wp hv h; ⟨t, s', he, ha, hq⟩, verify_ct hv hct, verify_sat⟩

end VG.Proof.Ed448.X86_64.Verify
