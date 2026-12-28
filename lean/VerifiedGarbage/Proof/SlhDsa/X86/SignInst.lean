module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignTop
public import VerifiedGarbage.Proof.SlhDsa.X86.Instances
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.SlhDsa.X86.SignTop
meta import VerifiedGarbage.Proof.SlhDsa.X86.Instances
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.SigEval

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `sign`, `Verified`, over any `thash4`

For SLH-DSA-SHAKE-128s, -128f and -256s: the checks the kernel evaluates
of `sign`'s blocks (`checks`: the taint analysis's and that no block writes
`esp`), a state the precondition holds in (`sign_sat`), and `sign` over the
internal functions of an implementation `T` of `thash4` (`Inst.fnsOf`),
which meets `signContract` with 128 bytes of stack (`sign_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Proof.MlKem.X86 (satState)

/-! ## The blocks, for each parameter set -/

theorem checks {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) : TT p ∧ TH p ∧ NB p := by
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
      ⟨_, by taint_decide⟩⟩, ⟨by taint_decide, by taint_decide, by taint_decide, by taint_decide, by taint_decide,
      by taint_decide, by taint_decide, by taint_decide, by taint_decide⟩, ⟨nospL (by kernel_rfl),
      nospL (by kernel_rfl), nospL (by kernel_rfl), nospL (by kernel_rfl), nospL (by kernel_rfl), fpL (by kernel_rfl),
      fpL (by kernel_rfl), fpL (by kernel_rfl), fpL (by kernel_rfl), fpL (by kernel_rfl)⟩⟩
  · exact ⟨⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
      ⟨_, by taint_decide⟩⟩, ⟨by taint_decide, by taint_decide, by taint_decide, by taint_decide, by taint_decide,
      by taint_decide, by taint_decide, by taint_decide, by taint_decide⟩, ⟨nospL (by kernel_rfl),
      nospL (by kernel_rfl), nospL (by kernel_rfl), nospL (by kernel_rfl), nospL (by kernel_rfl), fpL (by kernel_rfl),
      fpL (by kernel_rfl), fpL (by kernel_rfl), fpL (by kernel_rfl), fpL (by kernel_rfl)⟩⟩
  · exact ⟨⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
      ⟨_, by taint_decide⟩⟩, ⟨by taint_decide, by taint_decide, by taint_decide, by taint_decide, by taint_decide,
      by taint_decide, by taint_decide, by taint_decide, by taint_decide⟩, ⟨nospL (by kernel_rfl),
      nospL (by kernel_rfl), nospL (by kernel_rfl), nospL (by kernel_rfl), nospL (by kernel_rfl), fpL (by kernel_rfl),
      fpL (by kernel_rfl), fpL (by kernel_rfl), fpL (by kernel_rfl), fpL (by kernel_rfl)⟩⟩

/-! ## A state the precondition holds in -/

/-- The arguments `0x6000`, `0x6200`, `0`, `0x6200`, `0`, `0x6100`,
`0x10000` and `0x20000` at `0x5004`. -/
def signSatMem : Mem := fun a =>
  if a = 0x5005 then 0x60 else if a = 0x5009 then 0x62 else if a = 0x5011 then 0x62 else
  if a = 0x5019 then 0x61 else if a = 0x501e then 1 else if a = 0x5022 then 2 else 0

def signSat (p : Params) : State :=
  satState signSatMem [⟨0x6000, p.skLen⟩, ⟨0x6200, 0⟩, ⟨0x6200, 0⟩, ⟨0x6100, p.n⟩]
    [⟨0x10000, p.sigLen⟩, ⟨0x20000, scratchWords * 8⟩, ⟨0x5004, 32⟩]

theorem sign_sat {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) :
    ∃ s, (signContract p X86.abi 128).pre s := by
  refine ⟨signSat p, ?_⟩
  rcases hp with rfl | rfl | rfl <;>
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, signSat, satState,
      signSatMem]

/-! ## Over any `thash4` -/

theorem hyp_of {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set : String) :
    Hyp p (Inst.fnsOf p T set) (T.stack + 72) (T.stack + 72) :=
  ⟨PF.of hp, by rcases hp with rfl | rfl | rfl <;> rfl, (checks hp).1, (checks hp).2.1, (checks hp).2.2, Inst.fors_verified hp T set, Inst.fors_nosp hp T set,
    Inst.fors_stackUse T set, Inst.xmss_verified hp T set, Inst.xmss_nosp hp T set, Inst.xmss_stackUse T set,
    Inst.fors_fp hp T set, Inst.xmss_fp hp T set⟩

/-- `sign` over any implementation `T` of `thash4` meets `signContract`
with 128 bytes of stack. -/
theorem sign_verified {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set : String) :
    Verified X86.target (Impl.SlhDsa.X86.Shake.sign p (Inst.fnsOf p T set)) (signContract p X86.abi 128) := by
  have := Inst.stack_le hp T
  exact sign_verified_of (hyp_of hp T set) (by omega_arith) (by omega_arith) (by decide) (by decide) (sign_sat hp)

end VG.Proof.SlhDsa.X86.Sign
