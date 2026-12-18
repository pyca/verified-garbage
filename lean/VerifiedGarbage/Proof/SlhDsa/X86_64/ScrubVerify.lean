module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyTopVerified
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGen
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifyLit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifyLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA on x86-64: what verification's cleanup needs

Verification never writes `rsp` but in its frame (`verify_spSafe`), and its
contract's postcondition does not read the memory on return (`verifyOut`).
The entry that calls it as shared code
(`Proof/SlhDsa/X86_64/SharedVerify.lean`) uses these.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.VerifyTop

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Proof.SlhDsa.X86_64.KeyGen (fnsOf spSafe_of_nosp)

/-- The names of `verify`'s own functions, for the parameter set named `set` and `T`. -/
abbrev vfnsOf {φ : Spec.SlhDsa.Family} {n : Nat} (T : Thash4Impl φ n) (set : String) : Impl.SlhDsa.X86_64.Verify.VFns :=
  Impl.SlhDsa.X86_64.Verify.VFns.ofVariant set T.sfx

theorem S6.of_shake {p : Params} (hp : KeyGen.Shake6 p) : S6 p := hp

/-- `verify` never writes `rsp` but in its frame's push and pop. -/
theorem verify_spSafe {p : Params} (hS : S6 p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.X86_64.Shake.Fns}
    (ht : f.t4 = T.code) (gv : Impl.SlhDsa.X86_64.Verify.VFns) :
    (Impl.SlhDsa.X86_64.Verify.verify p f gv).all (fun i => !isa.writesSp i) = true :=
  verify_codeAll _ (by rw [ht]; exact spSafe_of_nosp T.nosp) (verify_own_wsp hS)

theorem verifyOut (p : Params) (stack : Nat) :
    PostOut (verifyContract p X86_64.abi stack) ((verifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end VG.Proof.SlhDsa.X86_64.VerifyTop
